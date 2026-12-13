(* ========================================================================= *)
(* Supersingular j-invariants and the Legendre family: over an algebraically *)
(* closed field k of odd prime characteristic q, the set ss_jset_hasse q k   *)
(* of FLT/modcurve_ssjhasse.ml (the j such that every curve over k with      *)
(* nonzero discriminant and j-invariant j has Hasse invariant 0) is the      *)
(* image under legendre_j k (FLT/modcurve_legendrej.ml) of the roots in k    *)
(* of the Deuring polynomial hasse_poly k (Elliptic/supersing.ml), so it is  *)
(* finite, with q DIV 12 + [q MOD 3 = 2] + [q MOD 4 = 3] elements for q >=   *)
(* 5, and the sum of the inverse widths of its elements (the width is 3 at j *)
(* = 0, 2 at j = 1728, else 1) is (q - 1) / 12: the theorems                 *)
(* SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J, SS_JSET_HASSE_FINITE,                  *)
(* SS_JSET_HASSE_CARD, SS_JSET_HASSE_SUM_INV_JWIDTH and                      *)
(* HASSE_POLY_ROOTS_SUM_INV_JWIDTH.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

needs "Elliptic/supersing.ml";;
needs "FLT/modcurve_ssjhasse.ml";;
needs "FLT/eclegendrevr.ml";;
needs "FLT/modcurve_legendrej.ml";;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J: over an algebraically closed field k   *)
(* of odd prime characteristic q, ss_jset_hasse q k is the image under       *)
(* legendre_j k of the roots of hasse_poly k. Proof: the local ssjl_iff (for *)
(* t <> 0, 1, legendre_j k t is in the set iff t is a root) is               *)
(* SS_JSET_HASSE_JINV_EQ on the Legendre curve (EC_LEGENDRE_NONSINGULAR,     *)
(* EC_LEGENDRE_CURVE_JINV, EC_HASSE_INVARIANT_LEGENDRE, SSC_HASSE_EVAL_SUM;  *)
(* the factor (-4)^((q-1)/2) is nonzero); every j is legendre_j k t with t   *)
(* <> 0, 1 (EXISTS_LEGENDRE_J_EQ), and the roots are not 0 or 1              *)
(* (HASSE_POLY_ROOTS).                                                       *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J =
  let ssjl_iff = prove
   (`!(k:A ring) t.
       field k /\ prime(ring_char k) /\ ~(ring_char k = 2) /\
       t IN ring_carrier k /\ ~(t = ring_0 k) /\ ~(t = ring_1 k)
       ==> (legendre_j k t IN ss_jset_hasse (ring_char k) k <=>
            poly_eval k (hasse_poly k) t = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ODD(ring_char(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k 4:A = ring_0 k)` ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`ring_char(k:A ring)`; `2`; `2`] PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[ARITH] THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_char(k:A ring)`; `k:A ring`; `ring_0 k:A`;
      `ring_neg k (ring_add k (ring_1 k) t):A`; `ring_0 k:A`; `t:A`;
      `ring_0 k:A`; `legendre_j k (t:A)`] SS_JSET_HASSE_JINV_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_NONSINGULAR) THEN
        ASM_REWRITE_TAC[ec_legendre];
        MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_CURVE_JINV) THEN
        ASM_REWRITE_TAC[ec_legendre; legendre_j]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_char(k:A ring)`; `k:A ring`; `t:A`]
      EC_HASSE_INVARIANT_LEGENDRE) THEN
    ASM_REWRITE_TAC[ec_legendre] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SSC_HASSE_EVAL_SUM] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
      INTEGRAL_DOMAIN_POW_EQ_0; RING_NEG_EQ_0; RING_POW; RING_NEG;
      RING_OF_NUM; RING_SUM]) in
  prove
   (`!q (k:A ring).
       algebraically_closed_field k /\ prime q /\ ~(q = 2) /\ ring_char k = q
       ==> ss_jset_hasse q k =
           IMAGE (legendre_j k)
             {t | t IN ring_carrier k /\
                  poly_eval k (hasse_poly k) t = ring_0 k}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_THEN `ring_char(k:A ring) = q` (SUBST_ALL_TAC o SYM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPEC `k:A ring` HASSE_POLY_ROOTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `j:A` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(j:A) IN ring_carrier k` ASSUME_TAC THENL
       [UNDISCH_TAC `(j:A) IN ss_jset_hasse (ring_char k) k` THEN
        SIMP_TAC[ss_jset_hasse; IN_ELIM_THM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `j:A`] EXISTS_LEGENDRE_J_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
        ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_THEN `legendre_j k (t:A) = j` (SUBST_ALL_TAC o SYM) THEN
      ASM_SMT_TAC[ssjl_iff];
      DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(t:A = ring_0 k) /\ ~(t = ring_1 k)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[ssjl_iff]]);;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_FINITE: under the same hypotheses ss_jset_hasse q k is      *)
(* finite. Proof:                                                            *)
(* SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J, FINITE_IMAGE and the finiteness of the *)
(* roots of hasse_poly k (HASSE_POLY_ROOTS).                                 *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_FINITE = prove
 (`!q (k:A ring).
     algebraically_closed_field k /\ prime q /\ ~(q = 2) /\ ring_char k = q
     ==> FINITE(ss_jset_hasse q k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J] THEN
  MATCH_MP_TAC FINITE_IMAGE THEN
  MP_TAC(ISPEC `k:A ring` HASSE_POLY_ROOTS) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_CARD: for a prime q >= 5, ss_jset_hasse q k has q DIV 12 +  *)
(* [q MOD 3 = 2] + [q MOD 4 = 3] elements. Proof: SSE_COUNT_ABSTRACT on the  *)
(* fibres of legendre_j over the set: ssjc_nsum (the fibres of the nonzero,  *)
(* non-1 parameters sum to the (q-1)/2 roots of hasse_poly k, by             *)
(* SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J, NSUM_IMAGE_GEN and HASSE_POLY_ROOTS),  *)
(* ssjc_fib (fibre times automorphisms is 12, EC_LEGENDRE_FIBER_AUT and      *)
(* EC_AUT_CARD, via ssjc_iso: Legendre curves are isomorphic iff their       *)
(* j-invariants agree, EC_JINV_ISOMORPHIC) and ssjc_mod12 (the MOD 12        *)
(* count); ssjl_iff is a copy of the local of                                *)
(* SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J.                                        *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_CARD =
  let ssjl_iff = prove
   (`!(k:A ring) t.
       field k /\ prime(ring_char k) /\ ~(ring_char k = 2) /\
       t IN ring_carrier k /\ ~(t = ring_0 k) /\ ~(t = ring_1 k)
       ==> (legendre_j k t IN ss_jset_hasse (ring_char k) k <=>
            poly_eval k (hasse_poly k) t = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ODD(ring_char(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k 4:A = ring_0 k)` ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`ring_char(k:A ring)`; `2`; `2`] PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[ARITH] THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_char(k:A ring)`; `k:A ring`; `ring_0 k:A`;
      `ring_neg k (ring_add k (ring_1 k) t):A`; `ring_0 k:A`; `t:A`;
      `ring_0 k:A`; `legendre_j k (t:A)`] SS_JSET_HASSE_JINV_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_NONSINGULAR) THEN
        ASM_REWRITE_TAC[ec_legendre];
        MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_CURVE_JINV) THEN
        ASM_REWRITE_TAC[ec_legendre; legendre_j]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_char(k:A ring)`; `k:A ring`; `t:A`]
      EC_HASSE_INVARIANT_LEGENDRE) THEN
    ASM_REWRITE_TAC[ec_legendre] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SSC_HASSE_EVAL_SUM] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
      INTEGRAL_DOMAIN_POW_EQ_0; RING_NEG_EQ_0; RING_POW; RING_NEG;
      RING_OF_NUM; RING_SUM]) in
  let ssjc_mod12 = prove
   (`!q. ~(2 divides q) /\ ~(3 divides q)
         ==> (if q MOD 12 = 1 then 0 else if q MOD 12 = 11 then 2 else 1) =
             (if q MOD 3 = 2 then 1 else 0) + (if q MOD 4 = 3 then 1 else 0)`,
    GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN `q MOD 2 = (q MOD 12) MOD 2 /\ q MOD 3 = (q MOD 12) MOD 3 /\
                  q MOD 4 = (q MOD 12) MOD 4` (fun th -> ONCE_REWRITE_TAC[th])
    THENL
     [MP_TAC(SPECL [`q:num`; `2`; `6`] MOD_MOD) THEN
      MP_TAC(SPECL [`q:num`; `3`; `4`] MOD_MOD) THEN
      MP_TAC(SPECL [`q:num`; `4`; `3`] MOD_MOD) THEN
      CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `q MOD 12 < 12` MP_TAC THENL
     [SIMP_TAC[MOD_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
    SPEC_TAC(`q MOD 12`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let ssjc_iso = prove
   (`!(k:A ring) t lam.
       algebraically_closed_field k /\ ~(ring_char k = 2) /\
       t IN ring_carrier k /\ ~(t = ring_0 k) /\ ~(t = ring_1 k) /\
       lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k)
       ==> (ec_isomorphic (ec_legendre k lam) (ec_legendre k t) <=>
            legendre_j k lam = legendre_j k t)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_NONSINGULAR) THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_NONSINGULAR) THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_CURVE_JINV) THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_CURVE_JINV) THEN
    ASM_REWRITE_TAC[ec_legendre; GSYM legendre_j] THEN
    REPEAT DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) EC_JINV_ISOMORPHIC o lhand o snd) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD]) in
  let ssjc_nsum = prove
   (`!q (k:A ring).
       algebraically_closed_field k /\ prime q /\ ~(q = 2) /\ ring_char k = q
       ==> nsum (ss_jset_hasse q k)
            (\j. CARD {t | t IN ring_carrier k /\ ~(t = ring_0 k) /\
                           ~(t = ring_1 k) /\ legendre_j k t = j}) =
           (q - 1) DIV 2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_THEN `ring_char(k:A ring) = q` (SUBST_ALL_TAC o SYM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`ring_char(k:A ring)`; `k:A ring`]
      SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J) THEN
    MP_TAC(ISPEC `k:A ring` HASSE_POLY_ROOTS) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `R = {t:A | t IN ring_carrier k /\
                           poly_eval k (hasse_poly k) t = ring_0 k}` THEN
    STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_THEN `CARD(R:A->bool) = (ring_char(k:A ring) - 1) DIV 2`
      (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`legendre_j (k:A ring)`; `(\x:A. 1)`; `R:A->bool`]
      NSUM_IMAGE_GEN) THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN BETA_TAC THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A` THEN
    UNDISCH_TAC `(s:A) IN R` THEN EXPAND_TAC "R" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(s:A = ring_0 k) /\ ~(s = ring_1 k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `t:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `t:A = ring_1 k` THEN ASM_REWRITE_TAC[] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ssjl_iff]) in
  let ssjc_fib = prove
   (`!(k:A ring) t.
       algebraically_closed_field k /\ ~(ring_char k = 2) /\
         ~(ring_char k = 3) /\
       t IN ring_carrier k /\ ~(t = ring_0 k) /\ ~(t = ring_1 k)
       ==> CARD {lam | lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
                       ~(lam = ring_1 k) /\ legendre_j k lam = legendre_j k t} *
           CARD(ec_aut(ec_legendre k t)) = 12 /\
           CARD(ec_aut(ec_legendre k t)) =
           (if ~(legendre_j k t = ring_0 k) /\
               ~(legendre_j k t = ring_of_num k 1728) then 2
            else if legendre_j k t = ring_0 k then 6 else 4)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `{lam | lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
             legendre_j k lam = legendre_j k t} =
      {lam | lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
             ec_isomorphic (ec_legendre k lam) (ec_legendre k (t:A))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[ssjc_iso];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_NONSINGULAR) THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] EC_LEGENDRE_CURVE_JINV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM legendre_j] THEN
    REWRITE_TAC[ec_legendre] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`;
        `ring_neg k (ring_add k (ring_1 k) t):A`; `ring_0 k:A`; `t:A`;
        `ring_0 k:A`] EC_LEGENDRE_FIBER_AUT);
      MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`;
        `ring_neg k (ring_add k (ring_1 k) t):A`; `ring_0 k:A`; `t:A`;
        `ring_0 k:A`] EC_AUT_CARD)] THEN
    ASM_SIMP_TAC[ec_legendre; RING_0; RING_1; RING_NEG; RING_ADD]) in
  prove
   (`!q (k:A ring).
       algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q
       ==> CARD(ss_jset_hasse q k) =
           q DIV 12 + (if q MOD 3 = 2 then 1 else 0) +
           (if q MOD 4 = 3 then 1 else 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 2) /\ ~(q = 3) /\ ~(2 divides q) /\ ~(3 divides q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN
    MP_TAC(SPEC `q:num` ssjc_mod12) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `ring_char(k:A ring) = q` (SUBST_ALL_TAC o SYM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `?lsel. !j. j IN ss_jset_hasse (ring_char k) k
                ==> (lsel j:A) IN ring_carrier k /\ ~(lsel j = ring_0 k) /\
                    ~(lsel j = ring_1 k) /\ legendre_j k (lsel j) = j`
    (X_CHOOSE_THEN `lsel:A->A` (LABEL_TAC "lsel")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `j:A` THEN REWRITE_TAC[ss_jset_hasse; IN_ELIM_THM] THEN
      STRIP_TAC THEN MATCH_MP_TAC EXISTS_LEGENDRE_J_EQ THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`ss_jset_hasse (ring_char k) (k:A ring)`; `ring_char(k:A ring)`;
      `\j. CARD {t | t IN ring_carrier k /\ ~(t = ring_0 k) /\
                     ~(t = ring_1 k) /\ legendre_j k t = (j:A)}`;
      `\j. CARD(ec_aut(ec_legendre k ((lsel:A->A) j)))`;
      `ring_0 k:A`; `ring_of_num k 1728:A`] SSE_COUNT_ABSTRACT) THEN
    ASM_SIMP_TAC[SS_JSET_HASSE_FINITE; ssjc_nsum] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      USE_THEN "lsel" (fun th -> MP_TAC(MP (SPEC `j:A` th)
        (ASSUME `(j:A) IN ss_jset_hasse (ring_char k) k`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`k:A ring`; `(lsel:A->A) j`] ssjc_fib) THEN
      ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 6 * 3 EXP 3`)] THEN
      ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP; DIVIDES_PRIME_PRIME; PRIME_2;
                    PRIME_3]]);;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_SUM_INV_JWIDTH: for a prime q >= 5, the sum over            *)
(* ss_jset_hasse q k of the inverse widths (3 at j = 0, 2 at j = 1728, else  *)
(* 1; the conditional is &(ec_jwidth k j) by the definition ec_jwidth of     *)
(* FLT/ecautstab.ml, stated inline) is (q - 1) / 12. Proof: the inverse      *)
(* width is 1 plus two delta terms at 0 and 1728 (distinct as q does not     *)
(* divide 1728); SUM_ADD, SUM_CONST, SUM_DELTA with SS_JSET_HASSE_FINITE,    *)
(* SS_JSET_HASSE_CARD, SS_JSET_HASSE_0 and SS_JSET_HASSE_1728, and the       *)
(* local ssjw_arith (the q MOD 12 arithmetic).                               *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_SUM_INV_JWIDTH =
  let ssjw_arith = prove
   (`!q. ~(2 divides q) /\ ~(3 divides q)
         ==> &(q DIV 12 + (if q MOD 3 = 2 then 1 else 0) +
               (if q MOD 4 = 3 then 1 else 0)) +
             (if q MOD 3 = 2 then inv(&3) - &1 else &0) +
             (if q MOD 4 = 3 then inv(&2) - &1 else &0) = (&q - &1) /
               (&12:real)`,
    GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN `q MOD 2 = (q MOD 12) MOD 2 /\ q MOD 3 = (q MOD 12) MOD 3 /\
                  q MOD 4 = (q MOD 12) MOD 4` (fun th -> ONCE_REWRITE_TAC[th])
    THENL
     [MP_TAC(SPECL [`q:num`; `2`; `6`] MOD_MOD) THEN
      MP_TAC(SPECL [`q:num`; `3`; `4`] MOD_MOD) THEN
      MP_TAC(SPECL [`q:num`; `4`; `3`] MOD_MOD) THEN
      CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `12`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
    SPEC_TAC(`q MOD 12`,`r:num`) THEN SPEC_TAC(`q DIV 12`,`a:num`) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    SPEC_TAC(`r:num`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT CONJ_TAC THEN REAL_ARITH_TAC) in
  prove
   (`!q (k:A ring).
       algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q
       ==> sum (ss_jset_hasse q k)
               (\j. inv(if j = ring_0 k then &3
                        else if j = ring_of_num k 1728 then &2 else &1)) =
           (&q - &1) / (&12:real)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 2) /\ ~(q = 3) /\ ~(2 divides q) /\ ~(3 divides q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `~(ring_0 k:A = ring_of_num k 1728)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 6 * 3 EXP 3`)] THEN
      ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP; DIVIDES_PRIME_PRIME; PRIME_2;
                    PRIME_3];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j:A. inv(if j = ring_0 k then (&3:real)
                else if j = ring_of_num k 1728 then &2 else &1) =
            &1 + (if j = ring_0 k then inv(&3) - &1 else &0) +
            (if j = ring_of_num k 1728 then inv(&2) - &1 else &0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(CONV_TAC REAL_RAT_REDUCE_CONV) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ss_jset_hasse q (k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SS_JSET_HASSE_FINITE]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_DELTA; SS_JSET_HASSE_CARD;
                 SS_JSET_HASSE_0; SS_JSET_HASSE_1728] THEN
    MP_TAC(SPEC `q:num` ssjw_arith) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC);;
