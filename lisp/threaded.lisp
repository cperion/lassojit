; A threaded interpreter: every instruction is a function that does its work and tail-calls the
; handler of the next one. No loop, no dispatch switch: the guest's control flow is a chain of tail
; calls through a table of handlers. Same machine and guest program as interp.lisp (sum of i*i, i < n):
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

; Go to instruction pc: its handler, tail-called. pc is green (promote!): versions are specialized on
; it, never generalized over it, as interp.lisp's. The guest program is built in the same run, so PE
; knows its words, and each tail call is a call edge LBBV follows with its own pc. With bytecode PE
; cannot know, the words read at pc have to be promoted too.
(define (next code ops reg pc acc)
  (promote! pc)
  (funcall (aref ops (aref code (* 2 pc))) code ops reg pc acc))

(define (arg code pc) (aref code (+ (* 2 pc) 1)))

(define (op-load code ops reg pc acc)  (next code ops reg (+ pc 1) (aref reg (arg code pc))))
(define (op-store code ops reg pc acc) (aset! reg (arg code pc) acc) (next code ops reg (+ pc 1) acc))
(define (op-const code ops reg pc acc) (next code ops reg (+ pc 1) (arg code pc)))
(define (op-add code ops reg pc acc)   (next code ops reg (+ pc 1) (+ acc (aref reg (arg code pc)))))
(define (op-mul code ops reg pc acc)   (next code ops reg (+ pc 1) (* acc (aref reg (arg code pc)))))
(define (op-lt code ops reg pc acc)    (next code ops reg (+ pc 1) (< acc (aref reg (arg code pc)))))
(define (op-jz code ops reg pc acc)
  (if (= acc 0) (next code ops reg (arg code pc) acc) (next code ops reg (+ pc 1) acc)))
(define (op-jmp code ops reg pc acc)   (next code ops reg (arg code pc) acc))
(define (op-halt code ops reg pc acc)  acc)

(define (handlers)
  (let ((ops (grow 'val)))
    (push! ops (fn op-load)) (push! ops (fn op-store)) (push! ops (fn op-const))
    (push! ops (fn op-add))  (push! ops (fn op-mul))   (push! ops (fn op-lt))
    (push! ops (fn op-jz))   (push! ops (fn op-jmp))   (push! ops (fn op-halt))
    ops))

(define (main n) (if (int? n) (next (program n) (handlers) (array 4) 0 0) -1))
