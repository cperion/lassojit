; A Lua interpreter, loop-shaped as lassojit's own INTERP: one loop, its pc green, the program the
; constant table `ast` (hir.SHAPES), which lua.lua writes and (kget ast i) reads. At a green pc every
; operand and every successor is a word of the table: PE folds them, and erases the interpreter
; (docs/JIT.md § Generalization). Values live in the running function's frame, an array whose slots
; the instructions name by constant numbers: PE follows it, its slots registers.
;
; Instructions, their words:
;   1 K d k          d = k                       2 MOV d a          d = a
;   3 BIN d p a b    d = a p b                   4 NOT d a          d = not a
;   5 LIT d which    d = nil, false, true (0 1 2) 6 JMP t
;   7 JF a t         to t if a is false or nil    8 JT a t           to t if a is neither
;   9 CALL f b n     call function f on the n slots from b; the next instruction is a RESULT
;  10 RET a          return slot a (-1: nil)      11 NEG d a         d = -a
;  12 RESULT d       d = what the call returned
;   a function: 30 parameters slots entry       (its frame has `slots` slots, parameters first)
; p: 1 + 2 - 3 * 4 / 5 % 6 < 7 <= 8 == 9 ~=     (a > b is b < a)
; nil, false and true are three objects of their own, compared by identity. The loop calls no helper:
; while a callee ran, the frame would be only a caller's, and escape (context.leave); it calls itself
; for a guest call, where the caller's frame waits anyway.

(extern ((luai-floor floor) f64 -> f64))

(define (luai-state)
  (let ((L (array 3)))
    (aset! L 0 (array 1)) (aset! L 1 (array 1)) (aset! L 2 (array 1))
    L))

;; The body of function f in its frame env, to its return: its value. A call of another function is a
;; call of this one, as INTERP's calls are the VM's: while the callee runs, the caller's frame is the
;; caller's alone, and after it returns, pc is promoted again at the head of the loop.
(define (luai-exec f env L)
  (let ((nil (aref L 0)) (no (aref L 1)) (yes (aref L 2)) (pc (kget ast (+ f 3))) (value 0) (running 1))
    (while running
      (promote! pc)
      (let ((op (kget ast pc)) (a (kget ast (+ pc 1))) (b (kget ast (+ pc 2))))
        (cond
          ((= op 1) (aset! env a b) (set! pc (+ pc 3)))
          ((= op 2) (aset! env a (aref env b)) (set! pc (+ pc 3)))
          ((= op 3)
           (let ((x (aref env (kget ast (+ pc 3)))) (y (aref env (kget ast (+ pc 4)))))
             (aset! env a
               (cond ((= b 1) (+ x y)) ((= b 2) (- x y)) ((= b 3) (* x y)) ((= b 4) (/ x y))
                     ((= b 5) (if (and (int? x) (int? y)) (mod x y) (- x (* (luai-floor (/ x y)) y))))
                     ((= b 6) (if (< x y) yes no)) ((= b 7) (if (<= x y) yes no))
                     ((= b 8) (if (= x y) yes no)) (else (if (!= x y) yes no)))))
           (set! pc (+ pc 5)))
          ((= op 4) (aset! env a (let ((v (aref env b))) (if (or (= v nil) (= v no)) yes no))) (set! pc (+ pc 3)))
          ((= op 5) (aset! env a (aref L b)) (set! pc (+ pc 3)))
          ((= op 6) (set! pc a))
          ((= op 7) (let ((v (aref env a))) (if (or (= v nil) (= v no)) (set! pc b) (set! pc (+ pc 3)))))
          ((= op 8) (let ((v (aref env a))) (if (or (= v nil) (= v no)) (set! pc (+ pc 3)) (set! pc b))))
          ((= op 9)                                ; a call: the callee's frame, its arguments first
           (let ((n (kget ast (+ pc 3))) (callee (array (kget ast (+ a 2)))))
             (when (> n 0) (aset! callee 0 (aref env b)))
             (when (> n 1) (aset! callee 1 (aref env (+ b 1))))
             (when (> n 2) (aset! callee 2 (aref env (+ b 2))))
             (when (> n 3) (aset! callee 3 (aref env (+ b 3))))
             (set! value (luai-exec a callee L))
             (set! pc (+ pc 4))))
          ((= op 10) (set! value (if (< a 0) nil (aref env a))) (set! running 0))
          ((= op 11) (aset! env a (* -1 (aref env b))) (set! pc (+ pc 3)))
          (else (aset! env a value) (set! pc (+ pc 2))))))
    value))

; Run function f on one argument: its result.
(define (luai-run f x)
  (let ((L (luai-state)) (env (array (kget ast (+ f 2)))))
    (aset! env 0 x)
    (luai-exec f env L)))
