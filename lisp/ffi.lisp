; C from lassolisp: libm and libc functions, a struct in malloc'd memory, C strings, a variadic call.
(extern "libm.so.6" (hypot f64 f64 -> f64) (ldexp f64 i32 -> f64))
(extern (malloc u64 -> ptr) (free ptr -> void) (strlen cstr -> u64)
        (snprintf ptr u64 cstr i64 f64 -> i32))             ; variadic, declared for its call

(defstruct vec2 (x f64) (y f64))
(defstruct body (tag u8) (pos vec2) (mass f32) (hist i16 4))

; the n bodies at p, moved and weighed; the sum of what is read back
(define (work p n)
  (let ((s 0.0))
    (for (i 0 n)
      (let ((b (+ p (* i (sizeof body)))))
        (cput! body.tag b (mod (+ i 250) 256))                ; u8 wraps
        (cput! vec2.x (cget body.pos b) (* i 0.5))
        (cput! vec2.y (cget body.pos b) (ldexp 1.0 (mod i 5)))
        (cput! body.mass b 1.25)
        (for (k 0 4) (cput! body.hist b k (- (* k 1000) 40000)))  ; i16 wraps
        (set! s (+ s (hypot (cget vec2.x (cget body.pos b)) (cget vec2.y (cget body.pos b)))
                     (cget body.tag b) (cget body.mass b) (cget body.hist b 3)))))
    s))

(define (main n)
  (let ((p (malloc (* n (sizeof body)))) (buf (malloc 64)))
    (let ((s (work p n))
          (len (snprintf buf 64 "%ld:%.2f" n 2.5)))
      (free p)
      (let ((r (+ s len (strlen buf) (cget u8 buf 0) (offsetof body mass))))
        (free buf)
        r))))
