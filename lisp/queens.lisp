; The number of ways to place n queens on an n by n board, none attacking another.
(define (safe cols row col)
  (let ((good 1) (r 0))
    (while (and good (< r row))
      (let ((c (aref cols r)))
        (when (or (= c col) (= (- c col) (- row r)) (= (- col c) (- row r)))
          (set! good 0)))
      (set! r (+ r 1)))
    good))

(define (place cols row n)
  (if (= row n)
      1
      (let ((total 0))
        (for (col 0 n)
          (when (safe cols row col)
            (aset! cols row col)
            (set! total (+ total (place cols (+ row 1) n)))))
        total)))

(define (main n) (place (array n) 0 n))
