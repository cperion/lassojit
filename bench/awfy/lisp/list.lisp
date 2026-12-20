; AWFY List: tail-recursive tak on linked lists (verifies length+sum = 65, tak_count = 2809), `n` inner iterations.
(define (make-elem v nxt)
  (let ((e (table)))
    (put! e 'val v)
    (put! e 'next nxt)
    e))

(define (elem-sum e)
  (if (= (get e 'next) 0) (get e 'val) (+ (get e 'val) (elem-sum (get e 'next)))))

(define (elem-len e)
  (if (= (get e 'next) 0) 1 (+ 1 (elem-len (get e 'next)))))

(define (make-list len)
  (if (= len 0) 0 (make-elem len (make-list (- len 1)))))

(define (is-shorter x y)
  (let ((xt x) (yt y) (res 0) (done 0))
    (while (and (not (= yt 0)) (= done 0))
      (if (= xt 0)
          (begin (set! res 1) (set! done 1))
          (begin (set! xt (get xt 'next))
                 (set! yt (get yt 'next)))))
    res))

(define (tak state x y z)
  (put! state 'count (+ (get state 'count) 1))
  (if (= (is-shorter y x) 1)
      (tak state
           (tak state (get x 'next) y z)
           (tak state (get y 'next) z x)
           (tak state (get z 'next) x y))
      z))

(define (run-one size)
  (let ((state (table)))
    (put! state 'count 0)
    (let ((r (tak state (make-list size) (make-list (- size 5)) (make-list (- size 9)))))
      (if (and (= (+ (elem-len r) (elem-sum r)) 65)
               (= (get state 'count) 2809))
          1 0))))

(define (main n size)
  (let ((ok 1))
    (for (i 0 n)
      (when (= (run-one size) 0) (set! ok 0)))
    ok))
