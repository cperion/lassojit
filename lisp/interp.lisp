; A bytecode interpreter written in lassolisp, running a program that sums i*i for i below n.
; Instructions are pairs (op, arg) in an array; the machine has an accumulator and 4 registers.
;   0 load r    acc = reg[r]          1 store r   reg[r] = acc        2 const k   acc = k
;   3 add r     acc = acc + reg[r]    4 mul r     acc = acc * reg[r]  5 lt r      acc = acc < reg[r]
;   6 jz pc     if acc = 0 jump       7 jmp pc    jump                8 halt      the result is acc
(define (emit code at op arg)
  (aset! code (* 2 at) op)
  (aset! code (+ (* 2 at) 1) arg)
  (+ at 1))

(define (program n)
  (let ((code (array 64)) (at 0))
    (set! at (emit code at 2 n)) (set! at (emit code at 1 3))   ; r3 = n
    (set! at (emit code at 2 0)) (set! at (emit code at 1 0))   ; r0 = i = 0
    (set! at (emit code at 2 0)) (set! at (emit code at 1 1))   ; r1 = sum = 0
    (set! at (emit code at 2 1)) (set! at (emit code at 1 2))   ; r2 = 1
    (set! at (emit code at 0 0)) (set! at (emit code at 5 3))   ; 8: acc = i < n
    (set! at (emit code at 6 19))                               ; 10: done when not
    (set! at (emit code at 0 0)) (set! at (emit code at 4 0))   ; acc = i * i
    (set! at (emit code at 3 1)) (set! at (emit code at 1 1))   ; sum = sum + acc
    (set! at (emit code at 0 0)) (set! at (emit code at 3 2))   ; i = i + 1
    (set! at (emit code at 1 0)) (set! at (emit code at 7 8))   ; 18: back to 8
    (set! at (emit code at 0 1)) (set! at (emit code at 8 0))   ; 19: halt with sum
    code))

(define (run code)
  (let ((reg (array 4)) (pc 0) (acc 0) (result -1))
    (while (< result 0)
      (promote! pc)                               ; the guest's pc: specialize the interpreter on it
      (let ((op (aref code (* 2 pc))) (arg (aref code (+ (* 2 pc) 1))))
        (set! pc (+ pc 1))
        (cond ((= op 0) (set! acc (aref reg arg)))
              ((= op 1) (aset! reg arg acc))
              ((= op 2) (set! acc arg))
              ((= op 3) (set! acc (+ acc (aref reg arg))))
              ((= op 4) (set! acc (* acc (aref reg arg))))
              ((= op 5) (set! acc (< acc (aref reg arg))))
              ((= op 6) (when (= acc 0) (set! pc arg)))
              ((= op 7) (set! pc arg))
              (else (set! result acc)))))
    result))

(define (main n) (if (int? n) (run (program n)) -1))
