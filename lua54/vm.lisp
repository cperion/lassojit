; Lua 5.4 bytecode, interpreted (lua54/translate.lua writes the programs that build it and include this).
; When the bytecode is known to PE (built by the program, as here), lassojit compiles it; otherwise
; promoting pc and the words read at it specializes this loop on each instruction as it runs.
;
; Values: numbers are lassojit's. Every other value is an array whose word 0 is its kind:
;   0 nil  1 false  2 true    singletons, in the state L: equality is identity
;   3 string  [3, id]         interned by the translator: identity again
;   4 table   [4, array part, its size, hash keys, hash values, hash count]
;   5 closure [5, proto, cell ...]
; A proto is [code, constants, protos, params, maxstack, upvalue descriptors (instack, idx)..., count];
; code is 5 words an instruction: op, a, b, c, k (load.lua). A cell is [holder, index]: an open
; upvalue's holder is its frame's registers, a closed one's a box of its own.
; L: [nil, false, true, globals].

(extern ((c-floor floor) f64 -> f64) ((c-pow pow) f64 f64 -> f64) ((c-int lround) f64 -> i64))

(define (lua-state)
  (let ((L (array 4)) (none (array 1)) (no (array 1)) (yes (array 1)))
    (aset! none 0 0) (aset! no 0 1) (aset! yes 0 2)
    (aset! L 0 none) (aset! L 1 no) (aset! L 2 yes)
    (aset! L 3 (table-new L))
    L))
(define (lua-string id) (let ((s (array 2))) (aset! s 0 3) (aset! s 1 id) s))
(define (truthy L v) (and (!= v (aref L 0)) (!= v (aref L 1))))
(define (fill L a from to) (for (i from to) (aset! a i (aref L 0))) a)

;; Tables
(define (table-new L)
  (let ((t (array 6)))
    (aset! t 0 4) (aset! t 1 (fill L (array 4) 0 4)) (aset! t 2 4)
    (aset! t 3 (array 4)) (aset! t 4 (array 4)) (aset! t 5 0)
    t))
(define (hash-find t key)                        ; its index in the hash part, or -1
  (let ((keys (aref t 3)) (n (aref t 5)) (i 0) (found -1))
    (while (< i n)
      (if (= (aref keys i) key) (begin (set! found i) (set! i n)) (set! i (+ i 1))))
    found))
(define (table-get L t key)
  (if (and (int? key) (>= key 0) (< key (aref t 2)))
      (aref (aref t 1) key)
      (let ((i (hash-find t key))) (if (< i 0) (aref L 0) (aref (aref t 4) i)))))
(define (grow L t)                               ; the array part, doubled, with the hash keys it now covers
  (let ((cap (aref t 2)) (old (aref t 1)) (ncap (* 2 cap)) (new (array ncap)) (keys (aref t 3)))
    (for (i 0 cap) (aset! new i (aref old i)))
    (fill L new cap ncap)
    (for (i 0 (aref t 5))
      (let ((k (aref keys i)))
        (when (and (int? k) (>= k cap) (< k ncap)) (aset! new k (aref (aref t 4) i)))))
    (aset! t 1 new) (aset! t 2 ncap)))
(define (copy-into a b n) (for (i 0 n) (aset! b i (aref a i))) b)
(define (table-set L t key v)
  (let ((cap (aref t 2)))
    (cond ((and (int? key) (>= key 0) (< key cap)) (aset! (aref t 1) key v))
          ((and (int? key) (= key cap)) (grow L t) (aset! (aref t 1) key v))
          (else
            (let ((i (hash-find t key)) (n (aref t 5)))
              (if (>= i 0) (aset! (aref t 4) i v)
                (begin
                  (when (= n (len (aref t 3)))
                    (aset! t 3 (copy-into (aref t 3) (array (* 2 n)) n))
                    (aset! t 4 (copy-into (aref t 4) (array (* 2 n)) n)))
                  (aset! (aref t 3) n key) (aset! (aref t 4) n v) (aset! t 5 (+ n 1)))))))
    0))
(define (table-len L t)                          ; a border: t[n] ~= nil and t[n+1] == nil
  (let ((n 0))
    (while (!= (table-get L t (+ n 1)) (aref L 0)) (set! n (+ n 1)))
    n))

;; Numbers
(define (lua-mod a b)
  (if (and (int? a) (int? b)) (mod a b) (- a (* (c-floor (/ a b)) b))))
(define (lua-idiv a b)
  (if (and (int? a) (int? b)) (c-int (c-floor (/ a b))) (c-floor (/ a b))))

;; Closures
(define (cell-get c) (aref (aref c 0) (aref c 1)))
(define (cell-set! c v) (aset! (aref c 0) (aref c 1) v))
(define (open-cell open regs r)                  ; the one cell of register r while it is open
  (when (= (aref open r) 0)
    (let ((c (array 2))) (aset! c 0 regs) (aset! c 1 r) (aset! open r c)))
  (aref open r))
(define (close-cells open regs from)
  (for (r from (len open))
    (let ((c (aref open r)))
      (when (!= c 0)
        (let ((box (array 1))) (aset! box 0 (aref regs r)) (aset! c 0 box) (aset! c 1 0))
        (aset! open r 0)))))
(define (closure cl open regs q)
  (let ((up (aref q 5)) (nup (aref q 6)) (f (array (+ 2 nup))))
    (aset! f 0 5) (aset! f 1 q)
    (for (i 0 nup)
      (let ((idx (aref up (+ (* 2 i) 1))))
        (aset! f (+ 2 i) (if (= (aref up (* 2 i)) 1) (open-cell open regs idx) (aref cl (+ 2 idx))))))
    f))
; A frame for closure f, its arguments the nargs registers after regs[a].
(define (frame L f regs a nargs)
  (let ((q (aref f 1)) (params (aref q 3)) (callee (fill L (array (+ (aref q 4) 16)) 0 (+ (aref q 4) 16))))
    (for (i 0 (if (< nargs params) nargs params)) (aset! callee i (aref regs (+ a 1 i))))
    callee))

;; The interpreter: each group of instructions is a function of its own, which returns how many
;; instructions to skip after it; exec keeps control: pc, calls, returns.
(define (rk K regs c k) (if (= k 1) (aref K c) (aref regs c)))

(define (moves L cl regs K op a b c k)            ; 0 .. 10
  (cond
    ((= op 0) (aset! regs a (aref regs b)))                                   ; MOVE
    ((= op 1) (aset! regs a b))                                               ; LOADI
    ((= op 2) (aset! regs a (* b 1.0)))                                       ; LOADF
    ((= op 3) (aset! regs a (aref K b)))                                      ; LOADK
    ((= op 5) (aset! regs a (aref L 1)))                                      ; LOADFALSE
    ((= op 6) (aset! regs a (aref L 1)))                                      ; LFALSESKIP
    ((= op 7) (aset! regs a (aref L 2)))                                      ; LOADTRUE
    ((= op 8) (for (r a (+ a b 1)) (aset! regs r (aref L 0))))                ; LOADNIL
    ((= op 9) (aset! regs a (cell-get (aref cl (+ 2 b)))))                    ; GETUPVAL
    ((= op 10) (cell-set! (aref cl (+ 2 b)) (aref regs a)))                   ; SETUPVAL
    (else (error (+ 1000 op))))
  (if (= op 6) 1 0))

(define (tables L cl regs K op a b c k)           ; 11 .. 20
  (cond
    ((= op 11) (aset! regs a (table-get L (cell-get (aref cl (+ 2 b))) (aref K c))))   ; GETTABUP
    ((= op 12) (aset! regs a (table-get L (aref regs b) (aref regs c))))      ; GETTABLE
    ((= op 13) (aset! regs a (table-get L (aref regs b) c)))                  ; GETI
    ((= op 14) (aset! regs a (table-get L (aref regs b) (aref K c))))         ; GETFIELD
    ((= op 15) (table-set L (cell-get (aref cl (+ 2 a))) (aref K b) (rk K regs c k)))  ; SETTABUP
    ((= op 16) (table-set L (aref regs a) (aref regs b) (rk K regs c k)))     ; SETTABLE
    ((= op 17) (table-set L (aref regs a) b (rk K regs c k)))                 ; SETI
    ((= op 18) (table-set L (aref regs a) (aref K b) (rk K regs c k)))        ; SETFIELD
    ((= op 19) (aset! regs a (table-new L)))                                  ; NEWTABLE
    (else (let ((t (aref regs b)))                                            ; SELF
            (aset! regs (+ a 1) t)
            (aset! regs a (table-get L t (rk K regs c k))))))
  (if (= op 19) 1 0))                             ; NEWTABLE's EXTRAARG

; On numbers, arithmetic skips the MMBIN that follows; on anything else lassojit halts.
(define (arith L regs K op a b c)                 ; 21 .. 40: x op y
  (let ((x (aref regs b)) (y (cond ((= op 21) c) ((< op 34) (aref K c)) (else (aref regs c))))
        (o (if (< op 34) (- op 21) (- op 33))))   ; ADDI .. IDIVK: 1 .. 7; ADD .. IDIV: 1 .. 7
    (aset! regs a (cond ((= o 0) (+ x y)) ((= o 1) (+ x y)) ((= o 2) (- x y)) ((= o 3) (* x y))
                        ((= o 4) (lua-mod x y)) ((= o 5) (c-pow x y)) ((= o 6) (/ x y))
                        (else (lua-idiv x y))))
    1))

(define (unary L regs op a b)                     ; 49 .. 52
  (cond
    ((= op 49) (aset! regs a (- (aref regs b))))                              ; UNM
    ((= op 51) (aset! regs a (if (truthy L (aref regs b)) (aref L 1) (aref L 2))))    ; NOT
    ((= op 52) (aset! regs a (table-len L (aref regs b))))                    ; LEN
    (else (error (+ 1000 op))))
  0)

; A test skips the jump that follows when its outcome is not k.
(define (test L regs K op a b k)                  ; 57 .. 67
  (let ((x (aref regs a))
        (outcome (cond ((= op 57) (= x (aref regs b)))      ; EQ
                       ((= op 58) (< x (aref regs b)))      ; LT
                       ((= op 59) (<= x (aref regs b)))     ; LE
                       ((= op 60) (= x (aref K b)))         ; EQK
                       ((= op 61) (= x b))                  ; EQI
                       ((= op 62) (< x b))                  ; LTI
                       ((= op 63) (<= x b))                 ; LEI
                       ((= op 64) (> x b))                  ; GTI
                       ((= op 65) (>= x b))                 ; GEI
                       ((= op 66) (truthy L x))             ; TEST
                       (else (truthy L (aref regs b))))))   ; TESTSET
    (if (!= outcome k) 1
      (begin (when (= op 67) (aset! regs a (aref regs b))) 0))))

; A call of the closure in regs[a]: its results to regs[a ..], c - 1 of them (all when c is 0). The
; number it got.
(define (call L regs a b c top)
  (let ((f (aref regs a)) (callee (frame L f regs a (if (= b 0) (- top a 1) (- b 1))))
        (got (exec L f callee)) (want (if (= c 0) got (- c 1))))
    (for (r 0 want) (aset! regs (+ a r) (if (< r got) (aref callee r) (aref L 0))))
    got))

; Runs closure cl in frame regs; its results are regs[0 .. n-1], and it returns n. A tail call runs
; the callee in a frame of its own, in the same loop: results always go to the first frame, out.
(define (exec L cl regs)
  (let ((out regs) (q (aref cl 1)) (code (aref q 0)) (K (aref q 1)) (open (array (len regs)))
        (pc 0) (top 0) (n -1))
    (while (< n 0)
      (promote! pc)
      (let ((i (* 5 pc)) (op (aref code i)) (a (aref code (+ i 1))) (b (aref code (+ i 2)))
            (c (aref code (+ i 3))) (k (aref code (+ i 4))))
        (promote! op) (promote! a) (promote! b) (promote! c) (promote! k)
        (set! pc (+ pc 1))
        (cond
          ((<= op 10) (set! pc (+ pc (moves L cl regs K op a b c k))))
          ((<= op 20) (set! pc (+ pc (tables L cl regs K op a b c k))))
          ((<= op 40) (set! pc (+ pc (arith L regs K op a b c))))
          ((and (>= op 49) (<= op 52)) (set! pc (+ pc (unary L regs op a b))))
          ((and (>= op 57) (<= op 67)) (set! pc (+ pc (test L regs K op a b k))))
          ((= op 56) (set! pc (+ pc b)))                                            ; JMP
          ((= op 68) (set! top (+ a (call L regs a b c top))))                      ; CALL
          ((= op 69) (let ((f (aref regs a)))                                       ; TAILCALL
                       (set! regs (frame L f regs a (if (= b 0) (- top a 1) (- b 1))))
                       (set! cl f) (set! q (aref f 1)) (set! code (aref q 0)) (set! K (aref q 1))
                       (set! open (array (len regs))) (set! pc 0)))
          ((= op 70) (let ((m (if (= b 0) (- top a) (- b 1))))                      ; RETURN
                       (when (= k 1) (close-cells open regs 0))   ; before results overwrite them
                       (for (r 0 m) (aset! out r (aref regs (+ a r))))
                       (set! n m)))
          ((= op 71) (set! n 0))                                                    ; RETURN0
          ((= op 72) (aset! out 0 (aref regs a)) (set! n 1))                        ; RETURN1
          ((= op 73) (let ((step (aref regs (+ a 2))) (x (+ (aref regs a) step)))   ; FORLOOP
                       (when (if (> step 0) (<= x (aref regs (+ a 1))) (>= x (aref regs (+ a 1))))
                         (aset! regs a x) (aset! regs (+ a 3) x) (set! pc (- pc b)))))
          ((= op 74) (let ((x (aref regs a)) (step (aref regs (+ a 2))))            ; FORPREP
                       (if (if (> step 0) (> x (aref regs (+ a 1))) (< x (aref regs (+ a 1))))
                           (set! pc (+ pc b 1))
                           (aset! regs (+ a 3) x))))
          ((= op 78) (let ((m (if (= b 0) (- top a 1) b)) (last c) (t (aref regs a)))   ; SETLIST
                       (when (= k 1) (set! last (+ last (* 256 (aref code (+ i 7))))) (set! pc (+ pc 1)))
                       (for (r 1 (+ m 1)) (table-set L t (+ last r) (aref regs (+ a r))))))
          ((= op 79) (aset! regs a (closure cl open regs (aref (aref q 2) b))))     ; CLOSURE
          ((= op 54) (close-cells open regs a))                                     ; CLOSE
          ((= op 4) (aset! regs a (aref K (aref code (+ i 7)))) (set! pc (+ pc 1))) ; LOADKX
          ((= op 81) 0)                                                             ; VARARGPREP
          (else (error (+ 1000 op))))))                 ; not implemented: halts with 1000 + op
    n))

; Run the chunk: its main function returns a function, called on n; its first result.
(define (lua-run L main n)
  (let ((env (array 1)) (cell (array 2)) (f (array 3)) (regs (fill L (array (+ (aref main 4) 16)) 0 (+ (aref main 4) 16))))
    (aset! env 0 (aref L 3)) (aset! cell 0 env) (aset! cell 1 0)
    (aset! f 0 5) (aset! f 1 main) (aset! f 2 cell)
    (exec L f regs)
    (let ((g (aref regs 0)) (args (array 2)))
      (aset! args 1 n)
      (let ((callee (frame L g args 0 1)))
        (exec L g callee)
        (aref callee 0)))))
