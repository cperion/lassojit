; The Lua runtime of lua.lua's programs: tables, and what lassojit's primitives leave to a library.
;
; L is [nil, false, true]: lua.lua makes the three values, objects of their own (tags 5, 6, 7).
; A Lua table is a lassojit table. A string key is one of its fields; the other keys are in
;   @a            the array part: an array whose word k holds key k, from 0
;   @hk @hv @hn   the hash part: its keys, its values and their count, searched in order
; A float key with an integer's value is that integer.

(extern ((lua-c-floor floor) f64 -> f64) ((lua-c-pow pow) f64 f64 -> f64) ((lua-c-int lround) f64 -> i64))

(define (lua-key k)                              ; k, an integer if it is one
  (if (and (float? k) (= k (lua-c-floor k)) (< k 9.0e15) (> k -9.0e15)) (lua-c-int k) k))

;; Tables
(define (lua-get L t k)                          ; t[k]
  (let ((a (get t '@a)))
    (if (and (int? k) (!= a 0) (>= k 0) (< k (len a)))
        (aref a k)
        (if (float? k)
            (let ((j (lua-key k))) (if (int? j) (lua-get L t j) (lua-hget L t k)))
            (lua-hget L t k)))))
(define (lua-hfind t k)                          ; k's index in the hash part, or -1
  (let ((keys (get t '@hk)) (n (get t '@hn)) (i 0) (found -1))
    (while (< i n)
      (if (= (aref keys i) k) (begin (set! found i) (set! i n)) (set! i (+ i 1))))
    found))
(define (lua-hget L t k)
  (let ((i (lua-hfind t k))) (if (< i 0) (get L 'nil) (aref (get t '@hv) i))))

(define (lua-set L t k v)                        ; t[k] = v
  (when (= k (get L 'nil)) (error -1))           ; a nil key
  (let ((a (get t '@a)) (cap (if (= a 0) 0 (len a))))
    (cond ((and (int? k) (>= k 0) (< k cap)) (aset! a k v))
          ((and (int? k) (>= k 0) (< k (+ 4 (* 2 cap)))) (aset! (lua-grow L t a cap k) k v))
          ((float? k) (let ((j (lua-key k))) (if (int? j) (lua-set L t j v) (lua-hset L t k v))))
          (else (lua-hset L t k v)))
    0))
; The array part grown to hold key k, with the keys of the hash part it now covers: the new array.
(define (lua-grow L t a cap k)
  (let ((n (if (< cap 2) 4 (* 2 cap))))
    (while (<= n k) (set! n (* 2 n)))
    (let ((new (array n)) (nil (get L 'nil)) (keys (get t '@hk)))
      (for (i 0 cap) (aset! new i (aref a i)))
      (for (i cap n) (aset! new i nil))
      (for (i 0 (get t '@hn))
        (let ((key (aref keys i)))
          (when (and (int? key) (>= key cap) (< key n)) (aset! new key (aref (get t '@hv) i)))))
      (put! t '@a new)
      new)))
(define (lua-copy a b n) (for (i 0 n) (aset! b i (aref a i))) b)
(define (lua-hset L t k v)
  (let ((i (lua-hfind t k)))
    (if (>= i 0) (aset! (get t '@hv) i v)
      (let ((n (get t '@hn)) (keys (get t '@hk)))
        (when (= n (if (= keys 0) 0 (len keys)))  ; full: twice the room
          (let ((m (if (= n 0) 4 (* 2 n))))
            (put! t '@hk (lua-copy keys (array m) n))
            (put! t '@hv (lua-copy (get t '@hv) (array m) n))))
        (aset! (get t '@hk) n k) (aset! (get t '@hv) n v) (put! t '@hn (+ n 1))))
    0))

; #t: a border, n with t[n] ~= nil (or n = 0) and t[n+1] == nil. When the array part ends with nil
; there is one in it, found by bisection; otherwise past it.
(define (lua-len L t)
  (let ((nil (get L 'nil)) (a (get t '@a)) (cap (if (= a 0) 0 (len a))))
    (if (and (> cap 1) (= (aref a (- cap 1)) nil))
        (let ((lo 0) (hi (- cap 1)))             ; a[hi] is nil; lo is 0 or a[lo] is not
          (while (> (- hi lo) 1)
            (let ((m (lua-c-int (lua-c-floor (/ (+ lo hi) 2)))))
              (if (= (aref a m) nil) (set! hi m) (set! lo m))))
          lo)
        (let ((n (if (> cap 1) (- cap 1) 0)))
          (while (!= (lua-get L t (+ n 1)) nil) (set! n (+ n 1)))
          n))))

;; Numbers
(define (lua-mod a b) (- a (* (lua-c-floor (/ a b)) b)))   ; a % b, not both integers
(define (lua-idiv a b)                                    ; a // b
  (if (and (int? a) (int? b))
      (if (= b 0) (error -3) (lua-c-int (lua-c-floor (/ a b))))
      (lua-c-floor (/ a b))))
(define (lua-pow a b) (lua-c-pow a b))                    ; a ^ b
