; n pseudo-random numbers, sorted by insertion, then a checksum of the sorted array.
; The numbers stay within an INT (32 bits): the generator is the ZX81's, the checksum Adler's modulus.
(define (random seed) (mod (+ (* seed 75) 74) 65537))

(define (checksum a n)
  (let ((s 0))
    (for (i 0 n) (set! s (mod (+ (* s 31) (aref a i)) 65521)))
    s))

(define (main n)
  (let ((a (array n)) (seed 42))
    (for (i 0 n)
      (set! seed (random seed))
      (aset! a i (mod seed 1000)))
    (for (i 1 n)
      (let ((x (aref a i)) (j (- i 1)))
        (while (and (>= j 0) (> (aref a j) x))
          (aset! a (+ j 1) (aref a j))
          (set! j (- j 1)))
        (aset! a (+ j 1) x)))
    (checksum a n)))
