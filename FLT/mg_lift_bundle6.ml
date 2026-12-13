(* ========================================================================= *)
(* Lifting torsion line bundles on a two-chart model, part 6: the datum of   *)
(* the chart algebras of X_1(M) over a discrete valuation ring.              *)
(*                                                                           *)
(* k a field of characteristic 0 with h from the rationals, w a valuation    *)
(* subring of k with subring_generated k w a DVR whose nonunits are the      *)
(* multiples of the image of q (the nonunits written as in                   *)
(* FLT/modcurve_gaussx1.ml), with pi-adic limits: the                        *)
(* chart algebras of x1_function_field_bar k h M at j = modular_jq k and     *)
(* at 1/j are a lift_datum (TWO_CHART_LIFT_DATUM_X1), and the base is local  *)
(* with maximal ideal (q) in the form that LIFT_GOOD_IDEAL asks for. The     *)
(* base facts are X1_CHART_ALG_BASE_HYPOTHESES of                            *)
(* FLT/modcurve_xonecentre.ml and                                            *)
(* COEFFEMB_JQ_IN_LAURENT_BASE_CHANGE_X1 of FLT/modcurve_fieldgen.ml.        *)
(* ========================================================================= *)

let mg_lift_bundle6_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The files that this file needs, in the order of a fresh load:             *)
(* FLT/modcurve_fieldgen.ml is read by a fresh load of its own under         *)
(* this order of the numeral priorities.                                     *)
needs "FLT/mg_lift_bundle4.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_fieldgen.ml";;

let mg_lift_bundle6_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A local subring of a field whose nonunits are the multiples of u          *)
(* has the maximal ideal (u).                                                *)
(* ------------------------------------------------------------------------- *)

let VALUATION_UNIFORMIZER_MAXIMAL_IDEAL = prove
 (`!(k:A ring) w u.
        field k /\ w subring_of k /\ local_ring (subring_generated k w) /\
        u IN w /\
        {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} =
        {ring_mul k u x | x IN w}
        ==> maximal_ideal (subring_generated k w)
                          (ideal_generated (subring_generated k w) {u}) /\
            (!c. c IN ring_carrier (subring_generated k w)
                 ==> ring_unit (subring_generated k w) c \/
                     ?d. d IN ring_carrier (subring_generated k w) /\
                         c = ring_mul (subring_generated k w) u d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "nu") THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated k (w:A->bool)) = w /\
    ring_mul (subring_generated k w) = ring_mul k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN w
          ==> (ring_unit (subring_generated k w) x <=>
               ~(x = ring_0 k) /\ ring_inv k x IN w)`
  (LABEL_TAC "un") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_SUBRING_OF_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    MP_TAC(ISPECL [`subring_generated k (w:A->bool)`; `u:A`]
      IDEAL_GENERATED_SING_ALT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
    REMOVE_THEN "nu" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_CASES_TAC `(z:A) IN w` THEN ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `ring_unit (subring_generated k w) (c:A)` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "nu" (MP_TAC o SPEC `c:A`) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The datum of the chart algebras of X_1(M) over a DVR with uniformizer q,  *)
(* and the base is local with maximal ideal (q).                             *)
(* ------------------------------------------------------------------------- *)

let TWO_CHART_LIFT_DATUM_X1 = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) q M.
        field k /\ ring_char k = 0 /\
        ring_homomorphism (rational_field,k) h /\
        valuation_subring k w /\ DVR (subring_generated k w) /\
        {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} =
        {ring_mul k (ring_of_num k q) x | x IN w} /\
        ring_adic_limits (subring_generated k w)
                         (ring_of_num (subring_generated k w) q) /\
        ~(M = 0)
        ==> lift_datum (subring_generated k w,x1_function_field_bar k h M)
             (laurent_const k) (ring_of_num (subring_generated k w) q)
             (modular_jq k,
              ring_inv (x1_function_field_bar k h M) (modular_jq k))
             (ring_carrier
               (two_chart_chart_alg
                 (subring_generated k w,x1_function_field_bar k h M)
                 (laurent_const k) {modular_jq k}),
              ring_carrier
               (two_chart_chart_alg
                 (subring_generated k w,x1_function_field_bar k h M)
                 (laurent_const k)
                 {ring_inv (x1_function_field_bar k h M) (modular_jq k)}),
              ring_carrier
               (two_chart_chart_alg
                 (subring_generated k w,x1_function_field_bar k h M)
                 (laurent_const k)
                 {modular_jq k,
                  ring_inv (x1_function_field_bar k h M) (modular_jq k)})) /\
            (!c. c IN ring_carrier (subring_generated k w)
                 ==> ring_unit (subring_generated k w) c \/
                     ?d. d IN ring_carrier (subring_generated k w) /\
                         c = ring_mul (subring_generated k w)
                              (ring_of_num (subring_generated k w) q) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `local_ring (subring_generated k (w:A->bool))` ASSUME_TAC
  THENL [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k q IN (w:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (w:A->bool)`; `q:num`]
      RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_OF_NUM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) q`]
    VALUATION_UNIFORMIZER_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_SUBRING_GENERATED]) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `M:num`;
    `x1_function_field_bar (k:A ring) h M`; `modular_jq (k:A ring)`]
   X1_CHART_ALG_BASE_HYPOTHESES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[x1_function_field_bar] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] MODULAR_JQ_COEFFEMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC COEFFEMB_JQ_IN_LAURENT_BASE_CHANGE_X1 THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MATCH_MP_TAC TWO_CHART_LIFT_DATUM_GEN THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

the_interface := mg_lift_bundle6_saved_interface;;
type_invention_error := mg_lift_bundle6_saved_tie;;
