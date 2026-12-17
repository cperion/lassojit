; The n-th Fibonacci number, by the doubly recursive definition: calls and returns, nothing else.
(define (fib n) (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))
(define (main n) (fib n))
