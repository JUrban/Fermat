(* ========================================================================= *)
(* Lemmas on power sums and norms over the subsets of a finite index set in  *)
(* a ring that the proofs of this repository use beside                      *)
(* Library/symmetric_sums.ml.                                                *)
(* ========================================================================= *)

needs "Library/symmetric_sums.ml";;

let RING_ORBIT_POWER_SUM = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (y:K->A) n.
        FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier r /\ y i IN ring_carrier r)
        ==> ring_sum r {t | t SUBSET s}
              (\t. ring_pow r
                    (ring_mul r (ring_product r t y)
                                (ring_product r (s DIFF t) x)) n) =
            ring_product r s
              (\i. ring_add r (ring_pow r (x i) n) (ring_pow r (y i) n))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_product r s
      (\i:K. ring_add r (ring_pow r (y i) n) (ring_pow r (x i) n)):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i. ring_pow r ((y:K->A) i) n:A`;
                 `\i. ring_pow r ((x:K->A) i) n:A`; `s:K->bool`]
        RING_PRODUCT_ADD_POWERSET) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(t:K->bool) /\ FINITE(s DIFF t) /\
    (!i. i IN t ==> (y:K->A) i IN ring_carrier r) /\
    (!i. i IN s DIFF t ==> (x:K->A) i IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
    ASM_MESON_TAC[FINITE_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_POW; RING_MUL_POW; RING_PRODUCT]);;

let RING_ORBIT_POWER_SUM_LMUL = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (y:K->A) c n.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r /\ y i IN ring_carrier r)
        ==> ring_sum r {t | t SUBSET s}
              (\t. ring_pow r
                    (ring_mul r c
                      (ring_mul r (ring_product r t y)
                                  (ring_product r (s DIFF t) x))) n) =
            ring_mul r (ring_pow r c n)
             (ring_product r s
               (\i. ring_add r (ring_pow r (x i) n) (ring_pow r (y i) n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`; `y:K->A`; `n:num`]
        RING_ORBIT_POWER_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET; RING_POW; RING_MUL; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_POW THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]);;

let RING_ORBIT_NORM_NEWTON = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (y:K->A) c (e:num->A).
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r /\ y i IN ring_carrier r) /\
        e 0 = ring_1 r /\
        (!n. 1 <= n /\ n <= 2 EXP (CARD s)
             ==> e n IN ring_carrier r /\
                 ring_regular r (ring_of_num r n) /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e(n - i))
                           (ring_mul r (ring_pow r c i)
                             (ring_product r s
                               (\v. ring_add r (ring_pow r (x v) i)
                                               (ring_pow r (y v) i)))))))
        ==> ring_product r {t | t SUBSET s}
              (\t. ring_sub r (ring_1 r)
                     (ring_mul r c
                       (ring_mul r (ring_product r t y)
                                   (ring_product r (s DIFF t) x)))) =
            ring_sum r (0..2 EXP (CARD s))
              (\n. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) n) (e n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `{t:K->bool | t SUBSET s}`;
    `\t:K->bool. ring_mul r c
        (ring_mul r (ring_product r t (y:K->A))
                    (ring_product r (s DIFF t) (x:K->A))):A`]
   RING_PRODUCT_ONE_SUB_ESYMM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET; RING_MUL; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CARD_POWERSET] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  UNDISCH_TAC `n <= 2 EXP CARD(s:K->bool)` THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC RING_ESYMM_NEWTON_UNIQUE THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_PRODUCT];
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_ORBIT_POWER_SUM_LMUL THEN ASM_REWRITE_TAC[]);;
