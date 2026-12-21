; Minimal, orthogonal, complete Text-to-Text (Encode / Decode / Parse / Transcode) VM in LassoLisp.
;
; Designed for LassoJIT's First Futamura Projection:
;   - Instructions live in the constant `ast` ROM (4 words per instruction: op, a, b, c).
;   - `pc` is green (`promote!`): PE folds every opcode, register index, immediate, and subop away.
;   - `in-buf` and `out-buf` are packed `(grow 'u8)` -> single `u8ld1` / `u8st1` stencils.
;   - `lut-buf` and `stk` are packed `(grow 'i32)` -> single `i32ld4` / `i32st4` stencils.
;   - Guest registers `r0..r3`, `ipos`, `opos` stay in hardware registers (zero `get-r` calls).

(define (t2t-run in-buf ilen lut-buf out-buf stk scratch)
  (let ((sp 0)
        (pc 0)
        (ipos 0)
        (opos 0)
        (r0 0) (r1 0) (r2 0) (r3 0)
        (done 0)
        (res -1))
    (while (= done 0)
      (promote! pc)
      (let ((base (* pc 4)))
        (let ((op (kget ast base))
              (a  (kget ast (+ base 1)))
              (b  (kget ast (+ base 2)))
              (c  (kget ast (+ base 3))))
          (set! pc (+ pc 1))
          (cond
            ; 0: READ r
            ((= op 0)
             (if (< ipos ilen)
               (let ((ch (aref in-buf ipos)))
                 (set! ipos (+ ipos 1))
                 (cond ((= a 0) (set! r0 ch))
                       ((= a 1) (set! r1 ch))
                       ((= a 2) (set! r2 ch))
                       (else    (set! r3 ch))))
               (let ((found 0))
                 (while (and (= found 0) (> sp 0))
                   (set! sp (- sp 4))
                   (when (= (aref stk sp) 0)
                     (set! pc   (aref stk (+ sp 1)))
                     (set! ipos (aref stk (+ sp 2)))
                     (set! opos (aref stk (+ sp 3)))
                     (set! found 1)))
                 (when (= found 0) (set! done 1) (set! res -1)))))

            ; 1: MATCH lo hi
            ((= op 1)
             (if (< ipos ilen)
               (let ((ch (aref in-buf ipos)))
                 (if (and (>= ch a) (<= ch b))
                   (set! ipos (+ ipos 1))
                   (let ((found 0))
                     (while (and (= found 0) (> sp 0))
                       (set! sp (- sp 4))
                       (when (= (aref stk sp) 0)
                         (set! pc   (aref stk (+ sp 1)))
                         (set! ipos (aref stk (+ sp 2)))
                         (set! opos (aref stk (+ sp 3)))
                         (set! found 1)))
                     (when (= found 0) (set! done 1) (set! res -1)))))
               (let ((found 0))
                 (while (and (= found 0) (> sp 0))
                   (set! sp (- sp 4))
                   (when (= (aref stk sp) 0)
                     (set! pc   (aref stk (+ sp 1)))
                     (set! ipos (aref stk (+ sp 2)))
                     (set! opos (aref stk (+ sp 3)))
                     (set! found 1)))
                 (when (= found 0) (set! done 1) (set! res -1)))))

            ; 2: EMIT r
            ((= op 2)
             (let ((v (cond ((= a 0) r0) ((= a 1) r1) ((= a 2) r2) (else r3))))
               (aset! out-buf opos (mod v 256))
               (set! opos (+ opos 1))))

            ; 3: EMITK byte
            ((= op 3)
             (aset! out-buf opos a)
             (set! opos (+ opos 1)))

            ; 4: POS r
            ((= op 4)
             (cond ((= a 0) (set! r0 ipos))
                   ((= a 1) (set! r1 ipos))
                   ((= a 2) (set! r2 ipos))
                   (else    (set! r3 ipos))))

            ; 5: COPY r  (copy in[reg[r] .. ipos) -> out[opos..])
            ((= op 5)
             (let ((k (cond ((= a 0) r0) ((= a 1) r1) ((= a 2) r2) (else r3))))
               (while (< k ipos)
                 (aset! out-buf opos (aref in-buf k))
                 (set! opos (+ opos 1))
                 (set! k (+ k 1)))))

            ; 6: JMP target
            ((= op 6) (set! pc a))

            ; 7: CHOICE target
            ((= op 7)
             (aset! stk sp 0)
             (aset! stk (+ sp 1) a)
             (aset! stk (+ sp 2) ipos)
             (aset! stk (+ sp 3) opos)
             (set! sp (+ sp 4)))

            ; 8: COMMIT target
            ((= op 8)
             (set! sp (- sp 4))
             (set! pc a))

            ; 9: FAIL
            ((= op 9)
             (let ((found 0))
               (while (and (= found 0) (> sp 0))
                 (set! sp (- sp 4))
                 (when (= (aref stk sp) 0)
                   (set! pc   (aref stk (+ sp 1)))
                   (set! ipos (aref stk (+ sp 2)))
                   (set! opos (aref stk (+ sp 3)))
                   (set! found 1)))
               (when (= found 0) (set! done 1) (set! res -1))))

            ; 10: CALL target
            ((= op 10)
             (aset! stk sp 1)
             (aset! stk (+ sp 1) pc)
             (set! sp (+ sp 4))
             (set! pc a))

            ; 11: RET
            ((= op 11)
             (set! sp (- sp 4))
             (set! pc (aref stk (+ sp 1))))

            ; 12: IMM r k
            ((= op 12)
             (cond ((= a 0) (set! r0 b))
                   ((= a 1) (set! r1 b))
                   ((= a 2) (set! r2 b))
                   (else    (set! r3 b))))

            ; 13: ALU op_d src1 src2/imm
            ((= op 13)
             (let ((sub (floor (/ a 8)))
                   (dst (mod a 8))
                   (va  (cond ((= b 0) r0) ((= b 1) r1) ((= b 2) r2) (else r3))))
               (let ((val (cond ((= sub 0) (+ va (cond ((= c 0) r0) ((= c 1) r1) ((= c 2) r2) (else r3))))
                                ((= sub 1) (- va (cond ((= c 0) r0) ((= c 1) r1) ((= c 2) r2) (else r3))))
                                ((= sub 2) (* va (cond ((= c 0) r0) ((= c 1) r1) ((= c 2) r2) (else r3))))
                                ((= sub 3) (begin (cput! i32 scratch 0 (floor (/ va (cond ((= c 0) r0) ((= c 1) r1) ((= c 2) r2) (else r3))))) (cget i32 scratch 0)))
                                ((= sub 4) (mod va (cond ((= c 0) r0) ((= c 1) r1) ((= c 2) r2) (else r3))))
                                ((= sub 5) va)
                                ((= sub 6) (+ va c))
                                ((= sub 7) (* va c))
                                ((= sub 8) (begin (cput! i32 scratch 0 (floor (/ va c))) (cget i32 scratch 0)))
                                (else      (mod va c)))))
                 (cond ((= dst 0) (set! r0 val))
                       ((= dst 1) (set! r1 val))
                       ((= dst 2) (set! r2 val))
                       (else      (set! r3 val))))))

            ; 14: BR cmp_a b target
            ((= op 14)
             (let ((cmp (floor (/ a 8)))
                   (ra  (mod a 8)))
               (let ((va (cond ((= ra 0) r0) ((= ra 1) r1) ((= ra 2) r2) (else r3))))
                 (let ((ok (cond ((= cmp 0) (= va (cond ((= b 0) r0) ((= b 1) r1) ((= b 2) r2) (else r3))))
                                 ((= cmp 1) (!= va (cond ((= b 0) r0) ((= b 1) r1) ((= b 2) r2) (else r3))))
                                 ((= cmp 2) (< va (cond ((= b 0) r0) ((= b 1) r1) ((= b 2) r2) (else r3))))
                                 ((= cmp 3) (= va b))
                                 ((= cmp 4) (!= va b))
                                 ((= cmp 5) (< va b))
                                 (else      (> va b)))))
                   (when ok (set! pc c))))))

            ; 15: LUT dst base idx_r  (packed i32 grow lookup)
            ((= op 15)
             (let ((idx (cond ((= c 0) r0) ((= c 1) r1) ((= c 2) r2) (else r3))))
               (let ((val (aref lut-buf (+ b idx))))
                 (cond ((= a 0) (set! r0 val))
                       ((= a 1) (set! r1 val))
                       ((= a 2) (set! r2 val))
                       (else    (set! r3 val))))))

            ; 16: HALT
            (else
             (set! done 1)
             (set! res opos))))))
    res))
