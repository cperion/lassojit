; Output, over C's stdio. (include "lib/io.lisp") from any program.
;
;   (print x)        x, an int or a float          (print-int n)  (print-float x)
;   (print-str "s")  a string literal (a C string)  (newline)  (space)  (flush)
;   (println x)      x, then a newline
;
; Each returns 0. Output goes through C's stdout, buffered: run with --run, it is flushed at the end.
(extern ((printf-int printf) cstr i64 -> i32)
        ((printf-float printf) cstr f64 -> i32)
        ((printf-str printf) cstr cstr -> i32)
        (putchar i32 -> i32)
        (fflush ptr -> i32))

(define (print-int n) (printf-int "%ld" n) 0)
(define (print-float x) (printf-float "%.14g" x) 0)
(define (print-str s) (printf-str "%s" s) 0)
(define (newline) (putchar 10) 0)
(define (space) (putchar 32) 0)
(define (flush) (fflush 0) 0)
(define (print x) (if (int? x) (print-int x) (print-float x)))
(define (println x) (print x) (newline))
