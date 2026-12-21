; The Lua runtime of lua.lua's programs: tables, metatables, inline math, and strings.
;
; L is [nil, false, true, _G]: lua.lua makes the three sentinels (tags 6, 7, 8) and global table _G.
; A Lua table is a lassojit inline-8 record: string keys are promoted fields; integer keys live in
;   @a0 or @a1    the array part: a typed grow (stays packed i32/f64 when filled with numbers!).
;                 @a0 is 0-based (t[0] -> aref a 0), @a1 is 1-based (t[1] -> aref a 0).
;                 Encoding the base in the field name lets PE fold `idx = k` (0-based) or `k - 1` (1-based)
;                 from the table shape with zero runtime base load.
;   @hk @hv @hn   the hash part: its keys, values and count
; A float key with an integer's value is normalized to that integer.

(extern ((lua-c-pow pow) f64 f64 -> f64) ((lua-c-int lround) f64 -> i64))

(define (lua-key k)                              ; k, an integer if it is one
  (if (and (float? k) (= k (floor k)) (< k 9.0e15) (> k -9.0e15)) (lua-c-int k) k))

;; Builtins (called via Lua closure convention: (L self args...))
(define (lua-setmetatable L self t mt)
  (setmeta! t (if (= mt (get L 'nil)) 0 mt))
  t)
(define (lua-getmetatable L self t)
  (let ((m (meta t))) (if (= m 0) (get L 'nil) m)))
(define (lua-math-sqrt L self x) (sqrt x))
(define (lua-math-abs L self x) (if (int? x) (if (< x 0) (- 0 x) x) (abs x)))
(define (lua-math-floor L self x) (if (int? x) x (lua-c-int (floor x))))
(define (lua-math-ceil L self x) (if (int? x) x (lua-c-int (ceil x))))

;; Strings
(define (lua-concat a b)
  (let ((na (len a)) (nb (len b)) (out (grow 'u8)))
    (for (i 0 na) (push! out (aref a i)))
    (for (i 0 nb) (push! out (aref b i)))
    out))

;; Tables
(define (lua-get L t k)                          ; t[k]
  (if (int? k)
      (let ((a0 (get t '@a0)))
        (if (!= a0 0)
            (if (and (>= k 0) (< k (len a0))) (aref a0 k) (lua-hget L t k))
            (let ((a1 (get t '@a1)))
              (if (and (!= a1 0) (>= k 1) (< (- k 1) (len a1)))
                  (aref a1 (- k 1))
                  (lua-hget L t k)))))
      (if (float? k)
          (let ((j (lua-key k))) (if (int? j) (lua-get L t j) (lua-hget L t k)))
          (lua-hget L t k))))

(define (lua-hfind t k)                          ; k's index in the hash part, or -1
  (let ((keys (get t '@hk)) (n (get t '@hn)) (i 0) (found -1))
    (while (< i n)
      (if (= (aref keys i) k) (begin (set! found i) (set! i n)) (set! i (+ i 1))))
    found))
(define (lua-hget L t k)
  (let ((i (lua-hfind t k))) (if (< i 0) (get L 'nil) (aref (get t '@hv) i))))

(define (lua-aset L t a idx k v)
  (let ((an (len a)))
    (cond
      ((and (>= idx 0) (< idx an)) (aset! a idx v))
      ((= idx an) (push! a v))
      ((and (>= idx 0) (< idx (+ 4 (* 2 an))))
       (let ((nil (get L 'nil)))
         (while (< (len a) idx) (push! a nil))
         (push! a v)))
      (else (lua-hset L t k v)))))

(define (lua-set L t k v)                        ; t[k] = v
  (cond
    ((int? k)
     (let ((a0 (get t '@a0)))
       (if (!= a0 0)
           (lua-aset L t a0 k k v)
           (let ((a1 (get t '@a1)))
             (if (!= a1 0)
                 (lua-aset L t a1 (- k 1) k v)
                 (if (= k 0)
                     (let ((g (grow))) (push! g v) (put! t '@a0 g))
                     (if (= k 1)
                         (let ((g (grow))) (push! g v) (put! t '@a1 g))
                         (lua-hset L t k v))))))))
    ((float? k)
     (let ((j (lua-key k))) (if (int? j) (lua-set L t j v) (lua-hset L t k v))))
    (else
     (when (= k (get L 'nil)) (error -1))
     (lua-hset L t k v)))
  0)

(define (lua-copy a b n) (for (i 0 n) (aset! b i (aref a i))) b)
(define (lua-hset L t k v)
  (let ((i (lua-hfind t k)))
    (if (>= i 0) (aset! (get t '@hv) i v)
      (let ((n (get t '@hn)) (keys (get t '@hk)))
        (when (= n (if (= keys 0) 0 (len keys)))
          (let ((m (if (= n 0) 4 (* 2 n))))
            (put! t '@hk (lua-copy keys (array m) n))
            (put! t '@hv (lua-copy (get t '@hv) (array m) n))))
        (aset! (get t '@hk) n k) (aset! (get t '@hv) n v) (put! t '@hn (+ n 1))))
    0))

; #t: string length for grows, or border n with t[n] ~= nil and t[n+1] == nil for tables.
(define (lua-len-arr L t a base)
  (let ((nil (get L 'nil)) (an (len a)))
    (if (> an 0)
        (let ((top (+ base (- an 1))))
          (if (and (>= top 1) (= (aref a (- an 1)) nil))
              (let ((lo 0) (hi top))
                (while (> (- hi lo) 1)
                  (let ((m (lua-c-int (floor (/ (+ lo hi) 2)))))
                    (if (= (lua-get L t m) nil) (set! hi m) (set! lo m))))
                lo)
              (let ((n (if (>= top 1) top 0)))
                (while (!= (lua-get L t (+ n 1)) nil) (set! n (+ n 1)))
                n)))
        0)))

(define (lua-len L t)
  (if (grow? t)
      (len t)
      (let ((a0 (get t '@a0)))
        (if (!= a0 0)
            (lua-len-arr L t a0 0)
            (let ((a1 (get t '@a1)))
              (if (!= a1 0)
                  (lua-len-arr L t a1 1)
                  (let ((nil (get L 'nil)) (n 0))
                    (while (!= (lua-get L t (+ n 1)) nil) (set! n (+ n 1)))
                    n)))))))

;; Numbers
(define (lua-mod a b) (- a (* (floor (/ a b)) b)))
(define (lua-idiv a b)
  (if (and (int? a) (int? b))
      (if (= b 0) (error -3) (lua-c-int (floor (/ a b))))
      (floor (/ a b))))
(define (lua-pow a b) (lua-c-pow a b))
