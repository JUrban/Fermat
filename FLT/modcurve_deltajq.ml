(* ========================================================================= *)
(* Delta and the j-invariant over Laurent series. Over an algebraically      *)
(* closed field k of characteristic q, a prime with 5 <= q, with L =         *)
(* laurent_field k, J = modular_jq k and Delta = laurent_ofint k (X *        *)
(* modular_etaunit) the discriminant of the Tate curve over L: Delta^(q-1)   *)
(* times the product over the supersingular j-invariants a of (J - a)^(12    *)
(* DIV ec_jwidth k a) is 1.                                                  *)
(* Route: the curve W = (L,1,0,0,-36 t,-t) with t (J - 1728) = 1 has         *)
(* j-invariant J, so the Hasse invariants of W and of the Tate curve give    *)
(* hasse(W)^12 Delta^(q-1) = disc(W)^(q-1); the factorization of hasse(W)    *)
(* from the j-family and a product split with a generic width w give the     *)
(* identity.                                                                 *)
(* ========================================================================= *)

needs "FLT/modcurve_tateorigin.ml";;
needs "FLT/modcurve_jfamfactor.ml";;
needs "FLT/eclegendrevr.ml";;
needs "FLT/modcurve_ssjcount.ml";;
needs "FLT/modcurve_ssjbridge.ml";;
needs "FLT/modcurve_ssjhasse.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_tatej.ml";;
needs "FLT/ecautstab.ml";;

(* ------------------------------------------------------------------------- *)
(* The main identity, first for a generic width w, then at w = ec_jwidth k.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_JQ_PRODUCT =
  let gcdj_w_disc_c4 = prove
   (`!(f:A ring) (t:A).
       t IN ring_carrier f
       ==> ec_disc(f,ring_1 f,ring_0 f,ring_0 f,
                   ring_mul f (ring_neg f (ring_of_num f 36)) t,ring_neg f t) =
           ring_mul f t (ring_pow f (ring_add f (ring_1 f)
                                      (ring_mul f (ring_of_num f 1728) t)) 2) /\
           ec_c4(f,ring_1 f,ring_0 f,ring_0 f,
                 ring_mul f (ring_neg f (ring_of_num f 36)) t,ring_neg f t) =
           ring_add f (ring_1 f) (ring_mul f (ring_of_num f 1728) t)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_TAC) in
  let gcdj_w_jinv = prove
   (`!(f:A ring) (j:A) (t:A).
       field f /\ j IN ring_carrier f /\ ~(j = ring_0 f) /\ t IN ring_carrier
           f /\
       ring_mul f t (ring_sub f j (ring_of_num f 1728)) = ring_1 f
       ==> ec_jinv(f,ring_1 f,ring_0 f,ring_0 f,
                   ring_mul f (ring_neg f (ring_of_num f 36)) t,ring_neg f t)
                       = j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(t:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul f (ring_0 f) (ring_sub f j (ring_of_num f 1728)) =
                   ring_1 f:A` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; RING_OF_NUM] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add f (ring_1 f) (ring_mul f (ring_of_num f 1728) t) =
                  ring_mul f t (j:A)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM
         th]) THEN
      RING_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`f:A ring`; `t:A`] gcdj_w_disc_c4) THEN
    ASM_REWRITE_TAC[ec_jinv; ring_div] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `ring_pow f (ring_mul f t j) 3 =
                  ring_mul f j (ring_mul f t (ring_pow f (ring_mul f t j) 2)):A`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ABBREV_TAC `d = ring_mul f t (ring_pow f (ring_mul f t j) 2):A` THEN
    SUBGOAL_THEN `ring_unit f (d:A)` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; RING_POW; FIELD_MUL_EQ_0;
          FIELD_POW_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_INV; RING_MUL_RID;
                 RING_UNIT_IN_CARRIER]) in
  let gcdj_jq_sub_const_nonzero = prove
   (`!(k:A ring) a.
       field k /\ a IN ring_carrier k
       ==> ~(ring_sub (laurent_field k) (modular_jq k) (laurent_const k a) =
             ring_0 (laurent_field k))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
    ASM_REWRITE_TAC[transcendental_over] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `modular_jq k = laurent_const k (a:A)` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC
     `~algebraic_over (k,laurent_field k) (laurent_const k) (laurent_const k
         (a:A))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE_GEN THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10]) in
  let gcdj_w_hasse = prove
   (`!q (k:A ring) t m e4 e6.
       prime q /\ 5 <= q /\ 12 * m + 4 * e4 + 6 * e6 = q - 1 /\
       e4 <= 2 /\ e6 <= 1 /\
       algebraically_closed_field k /\ ring_char k = q /\
       t IN ring_carrier(laurent_field k)
       ==> ec_hasse_invariant q
            (laurent_field k,ring_1 (laurent_field k),ring_0 (laurent_field k),
             ring_0 (laurent_field k),
             ring_mul (laurent_field k)
              (ring_neg (laurent_field k) (ring_of_num (laurent_field k) 36)) t,
             ring_neg (laurent_field k) t) =
           ring_mul (laurent_field k)
            (ring_pow (laurent_field k)
              (ring_add (laurent_field k) (ring_1 (laurent_field k))
                (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 1728)
                   t))
              (2 * m + e4 + e6))
            (ring_product (laurent_field k)
              (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
              (\a. ring_add (laurent_field k) (ring_1 (laurent_field k))
                    (ring_mul (laurent_field k)
                      (laurent_const k (ring_sub k (ring_of_num k 1728) a))
                          t)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `h = poly_extend (k:A ring,laurent_field k) (laurent_const k) (\v:1. t)`
         THEN
    SUBGOAL_THEN `ring_homomorphism(poly_ring (k:A ring) (:1),laurent_field k)
        (h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
        `(h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)(poly_var (k:A
            ring) one) = t` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC POLY_EXTEND_VAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier k
          ==> (h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)(poly_const
              (k:A ring) c) = laurent_const k c`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "h" THEN
      MATCH_MP_TAC POLY_EXTEND_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(ec_ssjset q k DIFF {ring_0 k, ring_of_num (k:A ring) 1728})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_DIFF THEN MATCH_MP_TAC FINITE_EC_SSJSET THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`q:num`; `poly_ring (k:A ring) (:1)`; `laurent_field (k:A ring)`;
      `h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool`;
      `ring_1 (poly_ring (k:A ring) (:1))`; `ring_0 (poly_ring (k:A ring)
          (:1))`;
      `ring_0 (poly_ring (k:A ring) (:1))`;
      `ring_mul (poly_ring k (:1))
        (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
        (poly_var (k:A ring) one)`;
      `ring_neg (poly_ring k (:1)) (poly_var (k:A ring) one)`]
     EC_HASSE_INVARIANT_MAP) THEN
    ASM_REWRITE_TAC[RING_1; RING_0; RING_MUL; RING_NEG] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `m:num`; `e4:num`; `e6:num`]
      EC_HASSE_INVARIANT_JFAMILY_FACTORS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `laurent_field (k:A ring)`;
      `h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool`]
      RING_HOMOMORPHISM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ec_ssjset q k ==> a IN ring_carrier k` ASSUME_TAC
    THENL [REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:A. a IN ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}
            ==> (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
         (ring_mul (poly_ring k (:1))
           (poly_const k (ring_sub k (ring_of_num k 1728) a)) (poly_var k
               one))) IN ring_carrier(poly_ring k (:1)) /\
                (h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)(ring_add
                    (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
         (ring_mul (poly_ring k (:1))
           (poly_const k (ring_sub k (ring_of_num k 1728) a)) (poly_var k
               one))) = ring_add (laurent_field k) (ring_1 (laurent_field k))
         (ring_mul (laurent_field k)
           (laurent_const k (ring_sub k (ring_of_num k 1728) a)) t)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN X_GEN_TAC `a:A` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ring_sub k (ring_of_num k 1728) (a:A) IN ring_carrier k`
      ASSUME_TAC THENL [ASM_SMT_TAC[RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
      ASM_SIMP_TAC((map (fun th -> MATCH_MP th (ASSUME
          `ring_homomorphism(poly_ring (k:A ring) (:1),laurent_field k)
             (h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)`))
       [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
        RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_NEG;
        RING_HOMOMORPHISM_RING_OF_NUM]) @ [RING_ADD; RING_MUL; RING_1;
            POLY_CONST]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)(ring_product
         (poly_ring k (:1)) (ec_ssjset q (k:A ring) DIFF {ring_0 k,
             ring_of_num k 1728}) (\a:A. ring_add (poly_ring k (:1)) (ring_1
                 (poly_ring k (:1)))
         (ring_mul (poly_ring k (:1))
           (poly_const k (ring_sub k (ring_of_num k 1728) a)) (poly_var k
               one)))) =
      ring_product (laurent_field k) (ec_ssjset q (k:A ring) DIFF {ring_0 k,
          ring_of_num k 1728}) (\a:A. ring_add (laurent_field k) (ring_1
              (laurent_field k))
         (ring_mul (laurent_field k)
           (laurent_const k (ring_sub k (ring_of_num k 1728) a)) t))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(\a:A. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k
         (:1)))
         (ring_mul (poly_ring k (:1))
           (poly_const k (ring_sub k (ring_of_num k 1728) a)) (poly_var k
               one)))`; `(ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k
                   1728})`]
        (MATCH_MP RING_HOMOMORPHISM_PRODUCT (ASSUME
            `ring_homomorphism(poly_ring (k:A ring) (:1),laurent_field k)
             (h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)`))) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
       (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 1728)
         (poly_var (k:A ring) one)) IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC((map (fun th -> MATCH_MP th (ASSUME
        `ring_homomorphism(poly_ring (k:A ring) (:1),laurent_field k)
             (h:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)`))
       [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
        RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_NEG;
        RING_HOMOMORPHISM_RING_OF_NUM]) @ [RING_POW; RING_PRODUCT; RING_1;
            RING_0; RING_NEG;
                         RING_OF_NUM; RING_MUL])) in
  let gcdj_tj_id = prove
   (`!(r:A ring) t j.
       t IN ring_carrier r /\ j IN ring_carrier r /\
       ring_mul r t (ring_sub r j (ring_of_num r 1728)) = ring_1 r
       ==> ring_add r (ring_1 r) (ring_mul r (ring_of_num r 1728) t) =
           ring_mul r t j /\
           (!c. c IN ring_carrier r
                ==> ring_add r (ring_1 r)
                      (ring_mul r (ring_sub r (ring_of_num r 1728) c) t) =
                    ring_mul r t (ring_sub r j c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN RING_TAC) in
  let gcdj_w_hasse_jq = prove
   (`!q (k:A ring) t m e4 e6.
       prime q /\ 5 <= q /\ 12 * m + 4 * e4 + 6 * e6 = q - 1 /\
       e4 <= 2 /\ e6 <= 1 /\ algebraically_closed_field k /\ ring_char k = q /\
       t IN ring_carrier (laurent_field k) /\
       ring_mul (laurent_field k) t (ring_sub (laurent_field k) (modular_jq k)
           (ring_of_num (laurent_field k) 1728)) = ring_1 (laurent_field k)
       ==> ec_hasse_invariant q
            ((laurent_field k),ring_1 (laurent_field k),ring_0 (laurent_field
                k),ring_0 (laurent_field k),
             ring_mul (laurent_field k) (ring_neg (laurent_field k)
                 (ring_of_num (laurent_field k) 36)) t,
             ring_neg (laurent_field k) t) =
           ring_mul (laurent_field k) (ring_pow (laurent_field k) (ring_mul
               (laurent_field k) t (modular_jq k)) (2 * m + e4 + e6))
            (ring_mul (laurent_field k) (ring_pow (laurent_field k) t (CARD
                (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})))
              (ring_product (laurent_field k) (ec_ssjset q k DIFF {ring_0 k,
                  ring_of_num k 1728})
                (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const
                    k a))))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[gcdj_w_hasse] THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(modular_jq k) IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULAR_JQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (laurent_field (k:A ring)) (ring_1 (laurent_field k))
        (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 1728) t) =
      ring_mul (laurent_field k) t (modular_jq k)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
         `t:((1->num)->A)#((1->num)->A)->bool`;
                      `modular_jq (k:A ring)`] gcdj_tj_id) THEN
                          ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field (k:A ring)) (ec_ssjset q k DIFF {ring_0 k,
         ring_of_num k 1728})
       (\a. ring_add (laurent_field k) (ring_1 (laurent_field k))
              (ring_mul (laurent_field k) (laurent_const k (ring_sub k
                  (ring_of_num k 1728) a))
                t)) =
      ring_product (laurent_field k) (ec_ssjset q k DIFF {ring_0 k,
          ring_of_num k 1728}) (\a. ring_mul (laurent_field k) t (ring_sub
              (laurent_field k) (modular_jq k) (laurent_const k a)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN
      REWRITE_TAC[IN_DIFF; ec_ssjset; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_OF_NUM;
       MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
            ring))`);
       MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
            ring))`)]
      THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`;
          `t:((1->num)->A)#((1->num)->A)->bool`;
                      `modular_jq (k:A ring)`] gcdj_tj_id) THEN
                          ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k
        1728})` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_DIFF; FINITE_EC_SSJSET]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`laurent_field (k:A ring)`; `\a:A. (t:((1->num)->A)#((1->num)->A)->bool)`;
      `\a:A. ring_sub (laurent_field k) (modular_jq k) (laurent_const (k:A
          ring) a)`;
      `ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k 1728}`]
     RING_PRODUCT_MUL)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_DIFF; ec_ssjset; IN_ELIM_THM] THEN REPEAT STRIP_TAC
         THEN
      MATCH_MP_TAC RING_SUB THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_CONST]) in
  let gcdj_s1_pow = prove
   (`!q (k:A ring) (w:A->num).
       algebraically_closed_field k /\ prime q /\ ring_char k = q /\
       (!a. ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728) ==> w a = 1)
       ==> ring_product (laurent_field k)
            (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
            (\a. ring_pow (laurent_field k)
                  (ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                      a))
                  (12 DIV w a)) =
           ring_pow (laurent_field k)
            (ring_product (laurent_field k)
              (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
              (\a. ring_sub (laurent_field k) (modular_jq k)
                    (laurent_const k a))) 12`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `\a:A. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a)`;
      `ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k 1728}`; `12`]
     RING_PRODUCT_POW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIFF; FINITE_EC_SSJSET] THEN
      REWRITE_TAC[IN_DIFF; ec_ssjset; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_SUB THEN
      ASM_SMT_TAC[MODULAR_JQ; LAURENT_CONST;
                    ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC NUM_REDUCE_CONV) in
  let gcdj_ac3 = prove
   (`!(r:A ring) a b c.
       a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
       ==> ring_mul r a (ring_mul r b c) = ring_mul r c (ring_mul r a b)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gcdj_alg = prove
   (`!(r:A ring) t s j p m e4 e6.
       t IN ring_carrier r /\ s IN ring_carrier r /\ j IN ring_carrier r /\
       p IN ring_carrier r /\ ring_mul r t s = ring_1 r
       ==> ring_mul r (ring_pow r p 12)
            (ring_mul r (ring_pow r j (4 * e4))
              (ring_mul r (ring_pow r s (6 * e6))
                (ring_pow r (ring_mul r t (ring_pow r (ring_mul r t j) 2))
                   (12 * m + 4 * e4 + 6 * e6)))) =
           ring_pow r
            (ring_mul r (ring_pow r (ring_mul r t j) (2 * m + e4 + e6))
              (ring_mul r (ring_pow r t m) p)) 12`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r t e6) (ring_pow r s e6) = ring_1 (r:A ring)`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_2; RING_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_MUL_POW; RING_MUL; RING_POW]
        THEN
    RING_TAC) in
  let gcdj_arith = prove
   (`!q. prime q /\ 5 <= q
         ==> 12 * (q DIV 12) + 4 * (if q MOD 3 = 2 then 1 else 0) +
             6 * (if q MOD 4 = 3 then 1 else 0) = q - 1 /\
             (if q MOD 3 = 2 then 1 else 0) <= 2 /\
             (if q MOD 4 = 3 then 1 else 0) <= 1`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q MOD 2 = 0) /\ ~(q MOD 3 = 0)` MP_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN `2 divides (q:num)` MP_TAC THENL
         [ASM_SIMP_TAC[DIVIDES_MOD; ARITH_EQ]; ALL_TAC];
        SUBGOAL_THEN `3 divides (q:num)` MP_TAC THENL
         [ASM_SIMP_TAC[DIVIDES_MOD; ARITH_EQ]; ALL_TAC]] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th o CONJUNCT2 o
        GEN_REWRITE_RULE I [prime])) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `q MOD 2 = (q MOD 12) MOD 2 /\ q MOD 3 = (q MOD 12) MOD 3 /\
                  q MOD 4 = (q MOD 12) MOD 4` (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THENL
       [MP_TAC(SPECL [`q:num`; `2:num`; `6:num`] MOD_MOD);
        MP_TAC(SPECL [`q:num`; `3:num`; `4:num`] MOD_MOD);
        MP_TAC(SPECL [`q:num`; `4:num`; `3:num`] MOD_MOD)] THEN
      CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `12:num`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
    SPEC_TAC(`q DIV 12`,`d:num`) THEN SPEC_TAC(`q MOD 12`,`r:num`) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    SPEC_TAC(`r:num`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN ARITH_TAC) in
  let gcdj_cancel = prove
   (`!(r:A ring) x u d.
       field r /\ x IN ring_carrier r /\ u IN ring_carrier r /\
       d IN ring_carrier r /\ ~(u = ring_0 r) /\
       ring_mul r (ring_mul r x u) d = u
       ==> ring_mul r d x = ring_1 r`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `r:A ring`
        INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    EXISTS_TAC `u:A` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_1] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])
        THEN
    RING_TAC) in
  let gcdj_ac4 = prove
   (`!(r:A ring) a b c u d.
       a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
       u IN ring_carrier r /\ d IN ring_carrier r
       ==> ring_mul r (ring_mul r (ring_mul r a (ring_mul r b c)) u) d =
           ring_mul r (ring_mul r a (ring_mul r b (ring_mul r c u))) d`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gcdj_1728_nonzero = prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ field k /\ ring_char k = q
       ==> ~(ring_of_num k 1728 = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    SUBGOAL_THEN `1728 = 2 EXP 6 * 3 EXP 3` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC) in
  let gcdj_ssjset_diff_card = prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q
       ==> FINITE (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}) /\
           CARD (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}) = q DIV 12`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE (ec_ssjset q (k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(q = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_MESON_TAC[EC_SSJSET_EQ_SS_JSET_HASSE; SS_JSET_HASSE_FINITE];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k 1728 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC gcdj_1728_nonzero THEN EXISTS_TAC `q:num` THEN
      ASM_SMT_TAC[algebraically_closed_field];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN
    REWRITE_TAC[SET_RULE `(s:A->bool) DIFF {a,b} = (s DELETE a) DELETE b`] THEN
    ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE; IN_DELETE; EC_SSJSET_ZERO;
                 EC_SSJSET_1728; EC_SSJSET_CARD] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) in
  let gcdj_ssj_prod_split = prove
   (`!q (k:A ring) (w:A->num).
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
       w (ring_0 k) = 3 /\ w (ring_of_num k 1728) = 2 /\
       (!a. ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728) ==> w a = 1)
       ==> ring_product (laurent_field k) (ec_ssjset q k)
            (\a. ring_pow (laurent_field k)
                  (ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                      a))
                  (12 DIV w a)) =
           ring_mul (laurent_field k)
            (ring_pow (laurent_field k)
              (ring_product (laurent_field k)
                (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
                (\a. ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const k a))) 12)
            (ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (modular_jq k)
                 (4 * (if q MOD 3 = 2 then 1 else 0)))
              (ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k)
                    (ring_of_num (laurent_field k) 1728))
                 (6 * (if q MOD 4 = 3 then 1 else 0))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `modular_jq k IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_MESON_TAC[MODULAR_JQ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k 1728 = ring_0 (k:A ring)) /\
                  ~(ring_0 k = ring_of_num (k:A ring) 1728)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[gcdj_1728_nonzero]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ec_ssjset q (k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_EC_SSJSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `k:A ring`] EC_SSJSET_ZERO) THEN
    MP_TAC(SPECL [`q:num`; `k:A ring`] EC_SSJSET_1728) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `k:A ring`; `w:A->num`] gcdj_s1_pow) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ABBREV_TAC `S1 = ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k
        1728}` THEN
    SUBGOAL_THEN `FINITE(S1:A->bool) /\ ~(ring_0 k IN S1) /\
                  ~(ring_of_num (k:A ring) 1728 IN S1)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "S1" THEN ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF; IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_ssjset q (k:A ring) =
      (if q MOD 3 = 2 then ring_0 k INSERT
         (if q MOD 4 = 3 then ring_of_num k 1728 INSERT S1 else S1)
       else if q MOD 4 = 3 then ring_of_num k 1728 INSERT S1 else S1)`
    SUBST1_TAC THENL
     [EXPAND_TAC "S1" THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:A. a IN ring_carrier k
            ==> ring_sub (laurent_field k) (modular_jq k) (laurent_const k a) IN
                ring_carrier (laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_INSERT; IN_INSERT; RING_POW;
      RING_0; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
           ring))`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
           ring))`);
      RING_SUB_RZERO] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID; RING_MUL_RID; RING_POW; RING_SUB;
        RING_1;
                 RING_OF_NUM; RING_PRODUCT] THEN
    TRY(MATCH_MP_TAC gcdj_ac3) THEN TRY(MATCH_MP_TAC RING_MUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_PRODUCT; RING_OF_NUM]) in
  let gcdj_delta_jq_gen = prove
   (`!q (k:A ring) (w:A->num).
       algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q /\
       w (ring_0 k) = 3 /\ w (ring_of_num k 1728) = 2 /\
       (!a. ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728) ==> w a = 1)
       ==> ring_mul (laurent_field k)
            (ring_pow (laurent_field k)
              (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                 (poly_var integer_ring 0) modular_etaunit))
              (q - 1))
            (ring_product (laurent_field k) (ec_ssjset q k)
              (\a. ring_pow (laurent_field k)
                    (ring_sub (laurent_field k) (modular_jq k) (laurent_const
                        k a))
                    (12 DIV w a))) =
           ring_1 (laurent_field k)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[gcdj_ssj_prod_split] THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `field (laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM MODULAR_TATELAURENT_DISC] THEN
        REWRITE_TAC[modular_tatelaurent] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ_NONZERO) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `modular_tatea4`] LAURENT_OFINT_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `modular_tatea6`] LAURENT_OFINT_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~((ring_sub (laurent_field (k:A ring)) (modular_jq k)
        (ring_of_num (laurent_field k) 1728)) = ring_0 (laurent_field (k:A
            ring)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) 1728`]
        gcdj_jq_sub_const_nonzero) THEN
      ASM_SIMP_TAC[RING_OF_NUM; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
            ring))`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `?t. t IN ring_carrier (laurent_field (k:A ring)) /\
                      ring_mul (laurent_field k) t (ring_sub (laurent_field
                          (k:A ring)) (modular_jq k) (ring_of_num
                              (laurent_field k) 1728)) = ring_1 (laurent_field
                                  k)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_inv (laurent_field (k:A ring)) (ring_sub (laurent_field
         (k:A ring)) (modular_jq k) (ring_of_num (laurent_field k) 1728))` THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT; RING_SUB; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0 (laurent_field (k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul (laurent_field (k:A ring)) t (ring_sub
          (laurent_field (k:A ring)) (modular_jq k) (ring_of_num
              (laurent_field k) 1728)) = ring_1 (laurent_field k)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; RING_OF_NUM] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(SPEC `q:num` gcdj_arith) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] gcdj_ssjset_diff_card) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `t:((1->num)->A)#((1->num)->A)->bool`; `modular_jq (k:A ring)`]
      gcdj_tj_id) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o
          CONJUNCT1) THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `t:((1->num)->A)#((1->num)->A)->bool`;
        `q DIV 12`; `(if q MOD 3 = 2 then 1 else 0):num`; `(if q MOD 4 = 3
            then 1 else 0):num`]
      gcdj_w_hasse_jq) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `t:((1->num)->A)#((1->num)->A)->bool`] gcdj_w_disc_c4) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `modular_jq (k:A ring)`;
        `t:((1->num)->A)#((1->num)->A)->bool`]
      gcdj_w_jinv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
    REWRITE_TAC[modular_tatelaurent] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
        STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_JINV) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] EC_HASSE_INVARIANT_TATEPOWSER_MAP) THEN
    REWRITE_TAC[modular_tatelaurent] THEN
    ASM_SIMP_TAC[ARITH_RULE `5 <= (q:num) ==> ~(q = 2)`] THEN REPEAT DISCH_TAC
        THEN
    SUBGOAL_THEN `ring_product (laurent_field (k:A ring)) (ec_ssjset q k DIFF
        {ring_0 k, ring_of_num k 1728})
       (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a)) IN
     ring_carrier (laurent_field k)` ASSUME_TAC THENL
     [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `laurent_field (k:A ring)`;
      `ring_1 (laurent_field (k:A ring))`; `ring_0 (laurent_field (k:A ring))`;
      `ring_0 (laurent_field (k:A ring))`;
      `ring_mul (laurent_field (k:A ring))
         (ring_neg (laurent_field k) (ring_of_num (laurent_field k) 36)) t`;
      `ring_neg (laurent_field (k:A ring)) t`;
      `ring_1 (laurent_field (k:A ring))`; `ring_0 (laurent_field (k:A ring))`;
      `ring_0 (laurent_field (k:A ring))`;
      `laurent_ofint (k:A ring) modular_tatea4`;
      `laurent_ofint (k:A ring) modular_tatea6`] EC_HASSE_INVARIANT_JINV_EQ)
          THEN
    ASM_SIMP_TAC[RING_CHAR_LAURENT_FIELD; RING_1; RING_0; RING_MUL; RING_NEG;
        RING_OF_NUM;
      RING_POW; RING_POW_ONE; RING_MUL_LID; INTEGRAL_DOMAIN_MUL_EQ_0;
      INTEGRAL_DOMAIN_POW_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `t:((1->num)->A)#((1->num)->A)->bool`; `(ring_sub (laurent_field (k:A
            ring)) (modular_jq k) (ring_of_num (laurent_field k) 1728))`;
      `modular_jq (k:A ring)`;
      `ring_product (laurent_field (k:A ring)) (ec_ssjset q k DIFF {ring_0 k,
          ring_of_num k 1728})
         (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a))`;
      `q DIV 12`; `(if q MOD 3 = 2 then 1 else 0):num`; `(if q MOD 4 = 3 then
          1 else 0):num`] gcdj_alg) THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM] THEN DISCH_TAC THEN
    MATCH_MP_TAC gcdj_cancel THEN
    EXISTS_TAC `ring_pow (laurent_field (k:A ring))
      (ring_mul (laurent_field k) t
        (ring_pow (laurent_field k) (ring_mul (laurent_field k) t (modular_jq
            k)) 2))
      (q - 1)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_OF_NUM;
        INTEGRAL_DOMAIN_MUL_EQ_0;
      INTEGRAL_DOMAIN_POW_EQ_0; gcdj_ac4] THEN
    SUBGOAL_THEN `ring_mul (laurent_field (k:A ring)) t (modular_jq k) IN
                  ring_carrier (laurent_field k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field (k:A ring)) t
       (ring_pow (laurent_field k) (ring_mul (laurent_field k) t (modular_jq
           k)) 2) IN
       ring_carrier (laurent_field k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub (laurent_field (k:A ring)) (modular_jq k)
       (ring_of_num (laurent_field k) 1728) IN ring_carrier (laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
      INTEGRAL_DOMAIN_POW_EQ_0; gcdj_ac4] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW]) in
  prove
   (`!q (k:A ring).
       algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q
       ==> ring_mul (laurent_field k)
            (ring_pow (laurent_field k)
              (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                 (poly_var integer_ring 0) modular_etaunit))
              (q - 1))
            (ring_product (laurent_field k) (ec_ssjset q k)
              (\a. ring_pow (laurent_field k)
                    (ring_sub (laurent_field k) (modular_jq k) (laurent_const
                        k a))
                    (12 DIV ec_jwidth k a))) =
           ring_1 (laurent_field k)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC gcdj_delta_jq_gen THEN
    SUBGOAL_THEN `~(ring_of_num (k:A ring) 1728 = ring_0 k)` ASSUME_TAC THENL
     [MATCH_MP_TAC gcdj_1728_nonzero THEN EXISTS_TAC `q:num` THEN
      ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ec_jwidth]);;
