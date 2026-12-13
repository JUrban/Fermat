(* ========================================================================= *)
(* Coefficients of the Tate-curve Weierstrass data at the cusp points. First *)
(* c6 of the Tate power series is minus the weight-6 Eisenstein series.      *)
(* Then, for the cusp point modular_cusppoint k p z v of a field k (a pair   *)
(* of Laurent series over k), the constant coefficient of 2 y + x, the       *)
(* constant coefficient of (x + 1/12)^2, and for 1 <= n the n-th coefficient *)
(* of 2 y + x as a sum over the divisors d of n. Route: the Laurent series   *)
(* of the cusp point are slot substitutions of the universal Tate series     *)
(* (FLT/ectatemodeval.ml); their constant terms come from the toric part,    *)
(* and the n-th coefficient splits into the toric sum and a reindexed double *)
(* divisor sum.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "FLT/localfield_topology.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/padics_state.ml";;
needs "Elliptic/ecgroup.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ecdivdeg.ml";;
needs "FLT/modcurve_tateslots.ml";;
needs "FLT/modcurve_tateorigin.ml";;
needs "FLT/modcurve_eisen4.ml";;

let MODULAR_TATEPOWSER_C6 =
  let k2_c6_arith = prove
   (`!s. FINITE s
         ==> --(-- &504 * isum s (\d. &d pow 5)) =
             (&72 * --(&5 * isum s (\d. &d pow 3)) + -- &0) +
             --(&864 * --isum s modular_tateb)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `&12 * isum s modular_tateb =
      &5 * isum s (\d. &d pow 3) + &7 * isum s (\d. &d pow 5)`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM ISUM_LMUL; GSYM ISUM_ADD; MODULAR_TATEB_TWELVE];
      INT_ARITH_TAC]) in
  let k2_c6_eisen6 = prove
   (`ring_neg (powser_ring integer_ring {0:num}) modular_eisen6 =
     ring_sub (powser_ring integer_ring {0:num})
      (ring_sub (powser_ring integer_ring {0:num})
        (ring_mul (powser_ring integer_ring {0:num})
          (ring_of_num (powser_ring integer_ring {0:num}) 72) modular_tatea4)
        (ring_1 (powser_ring integer_ring {0:num})))
      (ring_mul (powser_ring integer_ring {0:num})
        (ring_of_num (powser_ring integer_ring {0:num}) 864) modular_tatea6)`,
    SUBGOAL_THEN
     `ring_powerseries integer_ring (modular_tatea4:(num->num)->int) /\
      ring_powerseries integer_ring (modular_tatea6:(num->num)->int)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; modular_tatea4;
                  modular_tatea6] THEN
      CONJ_TAC THEN X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN REWRITE_TAC[INFINITE] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{0:num}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; monomial_vars; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING; RING_OF_NUM_POWSER_RING; ring_sub] THEN
    ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM; INTEGER_RING; IN_UNIV] THEN
    REWRITE_TAC[poly_add; poly_neg; poly_1; poly_const; INTEGER_RING;
                INTEGER_RING_OF_NUM; FUN_EQ_THM] THEN
    X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[modular_eisen6; modular_tatea4; modular_tatea6; monomial_1] THEN
    ASM_CASES_TAC `!i:num. ~(i = 0) ==> (m:num->num) i = 0` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(!x:num. (m:num->num) x = 0) <=> m 0 = 0` SUBST1_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(m:num->num) 0 = 0` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; ISUM_CLAUSES] THENL
       [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      REWRITE_TAC[ISUM_LMUL; ISUM_NEG; ETA_AX] THEN
      MATCH_MP_TAC k2_c6_arith THEN ASM_SIMP_TAC[FINITE_DIVISORS];
      SUBGOAL_THEN `~(!x:num. (m:num->num) x = 0)` (fun th -> REWRITE_TAC[th])
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV]) in
   prove
   (`ec_c6 modular_tatepowser =
     ring_neg (powser_ring integer_ring {0:num}) modular_eisen6`,
    REWRITE_TAC[k2_c6_eisen6; modular_tatepowser; ec_c6; ec_b2; ec_b4; ec_b6]
        THEN
    SUBGOAL_THEN
     `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0:num}) /\
      modular_tatea6 IN ring_carrier(powser_ring integer_ring {0:num})`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[modular_tatea4; modular_tatea6] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`modular_tatea6`,`a6:(num->num)->int`) THEN
    SPEC_TAC(`modular_tatea4`,`a4:(num->num)->int`) THEN
    SPEC_TAC(`powser_ring integer_ring {0:num}`,`r:((num->num)->int)ring`) THEN
    RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Helper MODULAR_SLOTSUBST_IN_POWSER_CARRIER (used by 2+ top-level theorems
    below) *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLOTSUBST_IN_POWSER_CARRIER = prove
 (`!(k:A ring) p (c:A) j f.
     modular_slotsubst k p c j f IN ring_carrier(powser_ring k (:1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_POWSER_RING_1_CARRIER; modular_slotsubst] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[powser_subst; POWSER_RING; poly_0; poly_const; RING_0] THEN
  BETA_TAC THEN REWRITE_TAC[RING_SUM; COND_ID; RING_0]);;
