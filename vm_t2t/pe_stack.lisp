; Online Partial Evaluator (`pe-stack`) & Executor (`exec-sir`) for a minimal Stack-VM IR (S-IR),
; written in LassoLisp and projected into a native compiler by LassoJIT (2nd Futamura Projection!).
;
; S-IR Opcodes (2 words/insn: op, arg):
;   0  PUSH k     ( -- k )
;   1  ARG  i     ( -- arg[i] )
;   2  DUP        ( a -- a a )
;   3  DROP       ( a -- )
;   4  SWAP       ( a b -- b a )
;   5  OVER       ( a b -- a b a )
;   6  ADD        ( a b -- a+b )
;   7  SUB        ( a b -- a-b )
;   8  MUL        ( a b -- a*b )
;   9  DIV        ( a b -- floor(a/b) )
;  10  MOD        ( a b -- a%b )
;  11  LT         ( a b -- a<b )
;  12  EQ         ( a b -- a==b )
;  13  JZ   pc    ( c -- )   if c == 0: pc = target
;  14  JMP  pc    ( -- )     pc = target
;  15  CALL pc    ( -- )     push return pc; pc = target
;  16  RET        ( -- )     pop return pc
;  17  HALT       ( v -- )   return v
;
; Abstract stack in `pe-stack`:
;   Every slot holds (tag, val): tag=0 -> Static constant `val`, tag=1 -> Dynamic value on residual stack.
;   Static ops fold completely (0 emitted insns); algebraic identities (+0, *1, *0) simplify away;
;   static JZ/JMP/CALL/RET unroll & inline completely into straight-line residual S-IR!

(define (pe-stack arg-tag arg-val out-buf scratch)
  (let ((st-tag (grow 'i32))
        (st-val (grow 'i32))
        (cstk   (grow 'i32))
        (dsp 0)
        (csp 0)
        (pc  0)
        (opos 0)
        (done 0))
    (for (i 0 32) (push! st-tag 0) (push! st-val 0) (push! cstk 0))
    (while (= done 0)
      (promote! pc)
      (let ((op  (kget ast (* pc 2)))
            (arg (kget ast (+ (* pc 2) 1))))
        (set! pc (+ pc 1))
        (cond
          ; 0: PUSH k -> Static(k), emits NOTHING!
          ((= op 0)
           (aset! st-tag dsp 0)
           (aset! st-val dsp arg)
           (set! dsp (+ dsp 1)))

          ; 1: ARG i -> Static(arg-val[i]) if static, else emit (ARG i) & push Dynamic
          ((= op 1)
           (if (= (aref arg-tag arg) 0)
             (begin
               (aset! st-tag dsp 0)
               (aset! st-val dsp (aref arg-val arg))
               (set! dsp (+ dsp 1)))
             (begin
               (aset! out-buf opos 1) (aset! out-buf (+ opos 1) arg)
               (set! opos (+ opos 2))
               (aset! st-tag dsp 1)
               (aset! st-val dsp 0)
               (set! dsp (+ dsp 1)))))

          ; 2: DUP
          ((= op 2)
           (let ((t (aref st-tag (- dsp 1)))
                 (v (aref st-val (- dsp 1))))
             (when (= t 1)
               (aset! out-buf opos 2) (aset! out-buf (+ opos 1) 0)
               (set! opos (+ opos 2)))
             (aset! st-tag dsp t)
             (aset! st-val dsp v)
             (set! dsp (+ dsp 1))))

          ; 3: DROP
          ((= op 3)
           (set! dsp (- dsp 1))
           (when (= (aref st-tag dsp) 1)
             (aset! out-buf opos 3) (aset! out-buf (+ opos 1) 0)
             (set! opos (+ opos 2))))

          ; 4: SWAP
          ((= op 4)
           (let ((t1 (aref st-tag (- dsp 2))) (v1 (aref st-val (- dsp 2)))
                 (t2 (aref st-tag (- dsp 1))) (v2 (aref st-val (- dsp 1))))
             (when (and (= t1 1) (= t2 1))
               (aset! out-buf opos 4) (aset! out-buf (+ opos 1) 0)
               (set! opos (+ opos 2)))
             (aset! st-tag (- dsp 2) t2) (aset! st-val (- dsp 2) v2)
             (aset! st-tag (- dsp 1) t1) (aset! st-val (- dsp 1) v1)))

          ; 5: OVER ( a b -- a b a )
          ((= op 5)
           (let ((t1 (aref st-tag (- dsp 2))) (v1 (aref st-val (- dsp 2)))
                 (t2 (aref st-tag (- dsp 1))))
             (when (= t1 1)
               (if (= t2 1)
                 (begin (aset! out-buf opos 5) (aset! out-buf (+ opos 1) 0) (set! opos (+ opos 2)))
                 (begin (aset! out-buf opos 2) (aset! out-buf (+ opos 1) 0) (set! opos (+ opos 2)))))
             (aset! st-tag dsp t1)
             (aset! st-val dsp v1)
             (set! dsp (+ dsp 1))))

          ; 6..12: Binary ALU (ADD SUB MUL DIV MOD LT EQ)
          ((and (>= op 6) (<= op 12))
           (let ((ta (aref st-tag (- dsp 2))) (va (aref st-val (- dsp 2)))
                 (tb (aref st-tag (- dsp 1))) (vb (aref st-val (- dsp 1))))
             (set! dsp (- dsp 1))
             (cond
               ; Static + Static -> fold at PE time! Emits NOTHING!
               ((and (= ta 0) (= tb 0))
                (let ((r (cond ((= op 6)  (+ va vb))
                               ((= op 7)  (- va vb))
                               ((= op 8)  (* va vb))
                               ((= op 9)  (begin (cput! i32 scratch 0 (floor (/ va vb))) (cget i32 scratch 0)))
                               ((= op 10) (mod va vb))
                               ((= op 11) (if (< va vb) 1 0))
                               (else      (if (= va vb) 1 0)))))
                  (aset! st-tag (- dsp 1) 0)
                  (aset! st-val (- dsp 1) r)))

               ; Algebraic identities: x + 0 = x, x - 0 = x, x * 1 = x, x / 1 = x
               ((and (= ta 1) (= tb 0)
                     (or (and (= op 6) (= vb 0)) (and (= op 7) (= vb 0))
                         (and (= op 8) (= vb 1)) (and (= op 9) (= vb 1))))
                (aset! st-tag (- dsp 1) 1))

               ; Algebraic identities: 0 + x = x, 1 * x = x
               ((and (= ta 0) (= tb 1)
                     (or (and (= op 6) (= va 0)) (and (= op 8) (= va 1))))
                (aset! st-tag (- dsp 1) 1))

               ; Algebraic identities: x * 0 = 0, 0 * x = 0
               ((and (= op 8) (or (and (= ta 1) (= tb 0) (= vb 0))
                                  (and (= ta 0) (= tb 1) (= va 0))))
                (aset! out-buf opos 3) (aset! out-buf (+ opos 1) 0) ; DROP dynamic
                (set! opos (+ opos 2))
                (aset! st-tag (- dsp 1) 0)
                (aset! st-val (- dsp 1) 0))

               ; Dynamic + Static -> emit PUSH vb, then op
               ((and (= ta 1) (= tb 0))
                (aset! out-buf opos 0)  (aset! out-buf (+ opos 1) vb)
                (aset! out-buf (+ opos 2) op) (aset! out-buf (+ opos 3) 0)
                (set! opos (+ opos 4))
                (aset! st-tag (- dsp 1) 1))

               ; Static + Dynamic -> emit PUSH va, (SWAP if non-commutative), then op
               ((and (= ta 0) (= tb 1))
                (aset! out-buf opos 0) (aset! out-buf (+ opos 1) va)
                (set! opos (+ opos 2))
                (when (and (!= op 6) (!= op 8) (!= op 12))
                  (aset! out-buf opos 4) (aset! out-buf (+ opos 1) 0) ; SWAP
                  (set! opos (+ opos 2)))
                (aset! out-buf opos op) (aset! out-buf (+ opos 1) 0)
                (set! opos (+ opos 2))
                (aset! st-tag (- dsp 1) 1))

               ; Dynamic + Dynamic -> emit op
               (else
                (aset! out-buf opos op) (aset! out-buf (+ opos 1) 0)
                (set! opos (+ opos 2))
                (aset! st-tag (- dsp 1) 1)))))

          ; 13: JZ target -> folds completely when condition is Static!
          ((= op 13)
           (set! dsp (- dsp 1))
           (if (= (aref st-tag dsp) 0)
             (when (= (aref st-val dsp) 0) (set! pc arg))
             (begin
               (aset! out-buf opos 13) (aset! out-buf (+ opos 1) arg)
               (set! opos (+ opos 2)))))

          ; 14: JMP target -> followed statically!
          ((= op 14) (set! pc arg))

          ; 15: CALL target -> inlined statically!
          ((= op 15)
           (aset! cstk csp pc)
           (set! csp (+ csp 1))
           (set! pc arg))

          ; 16: RET -> return from inlined call!
          ((= op 16)
           (set! csp (- csp 1))
           (set! pc (aref cstk csp)))

          ; 17: HALT -> materialize static result if needed, emit HALT
          (else
           (when (and (> dsp 0) (= (aref st-tag (- dsp 1)) 0))
             (aset! out-buf opos 0) (aset! out-buf (+ opos 1) (aref st-val (- dsp 1)))
             (set! opos (+ opos 2)))
           (aset! out-buf opos 17) (aset! out-buf (+ opos 1) 0)
           (set! opos (+ opos 2))
           (set! done 1)))))
    opos))

; Execute any S-IR bytecode buffer `code` (packed i32 grow) on runtime `args`.
(define (exec-sir code args scratch)
  (let ((ds   (grow 'i32))
        (cstk (grow 'i32))
        (dsp 0) (csp 0) (pc 0) (done 0) (res 0))
    (for (i 0 32) (push! ds 0) (push! cstk 0))
    (while (= done 0)
      (let ((op  (aref code (* pc 2)))
            (arg (aref code (+ (* pc 2) 1))))
        (set! pc (+ pc 1))
        (cond
          ((= op 0)  (aset! ds dsp arg) (set! dsp (+ dsp 1)))
          ((= op 1)  (aset! ds dsp (aref args arg)) (set! dsp (+ dsp 1)))
          ((= op 2)  (aset! ds dsp (aref ds (- dsp 1))) (set! dsp (+ dsp 1)))
          ((= op 3)  (set! dsp (- dsp 1)))
          ((= op 4)  (let ((a (aref ds (- dsp 2))) (b (aref ds (- dsp 1))))
                       (aset! ds (- dsp 2) b) (aset! ds (- dsp 1) a)))
          ((= op 5)  (aset! ds dsp (aref ds (- dsp 2))) (set! dsp (+ dsp 1)))
          ((= op 6)  (set! dsp (- dsp 1)) (aset! ds (- dsp 1) (+ (aref ds (- dsp 1)) (aref ds dsp))))
          ((= op 7)  (set! dsp (- dsp 1)) (aset! ds (- dsp 1) (- (aref ds (- dsp 1)) (aref ds dsp))))
          ((= op 8)  (set! dsp (- dsp 1)) (aset! ds (- dsp 1) (* (aref ds (- dsp 1)) (aref ds dsp))))
          ((= op 9)  (set! dsp (- dsp 1))
                     (cput! i32 scratch 0 (floor (/ (aref ds (- dsp 1)) (aref ds dsp))))
                     (aset! ds (- dsp 1) (cget i32 scratch 0)))
          ((= op 10) (set! dsp (- dsp 1)) (aset! ds (- dsp 1) (mod (aref ds (- dsp 1)) (aref ds dsp))))
          ((= op 11) (set! dsp (- dsp 1)) (aset! ds (- dsp 1) (if (< (aref ds (- dsp 1)) (aref ds dsp)) 1 0)))
          ((= op 12) (set! dsp (- dsp 1)) (aset! ds (- dsp 1) (if (= (aref ds (- dsp 1)) (aref ds dsp)) 1 0)))
          ((= op 13) (set! dsp (- dsp 1)) (when (= (aref ds dsp) 0) (set! pc arg)))
          ((= op 14) (set! pc arg))
          ((= op 15) (aset! cstk csp pc) (set! csp (+ csp 1)) (set! pc arg))
          ((= op 16) (set! csp (- csp 1)) (set! pc (aref cstk csp)))
          (else      (set! res (aref ds (- dsp 1))) (set! done 1)))))
    res))
