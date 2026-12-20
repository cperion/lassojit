; Output (lib/io.lisp): a table of squares and halves.   luajit lassojit.lua lisp lisp/hello.lisp 5 --run
(include "lib/io.lisp")

(define (main n)
  (print-str "squares and halves up to ") (println n)
  (for (i 0 n)
    (print i) (space) (print (* i i)) (space) (println (/ i 2.0)))
  n)
