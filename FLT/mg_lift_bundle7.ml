(* ========================================================================= *)
(* Lifting torsion line bundles on a two-chart model, part 7: the datum of   *)
(* X_1(M) over a base gauss_q_base q (k,w) (kf,pr) of                        *)
(* FLT/mg_g6_defs.ml.                                                        *)
(*                                                                           *)
(* LIFT_DATUM_X1_GAUSS_BASE: over such a base with pi-adic limits the chart  *)
(* algebras of x1_function_field_bar k h M are a lift_datum. It is           *)
(* TWO_CHART_LIFT_DATUM_X1 with the definitions of the base unfolded; the    *)
(* hypotheses prime q, q divides M, ~(q EXP 2 divides M), 5 <= M DIV q and   *)
(* the residue map of the base are not used.                                 *)
(* LIFT_DATUM_X1_GAUSS_BASE_LOCAL: the base is local with maximal ideal      *)
(* (q), in the form of the second hypothesis of LIFT_GOOD_IDEAL.             *)
(* ========================================================================= *)

let mg_lift_bundle7_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The files that this file needs, in the order of a fresh load: the calls   *)
(* of prioritize between the needs lines give every file the order of the    *)
(* numeral priorities under which a fresh load of the first of these lines   *)
(* that reads it starts it.                                                  *)
needs "FLT/mg_g6_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "Algebra/hopf.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mg_lift_bundle6.ml";;

let mg_lift_bundle7_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let LIFT_DATUM_X1_GAUSS_BASE = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\
     ring_adic_limits (subring_generated k w)
                      (ring_of_num (subring_generated k w) q) /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         lift_datum (rr,fk) (laurent_const k) (ring_of_num rr q)
          (jf,ring_inv fk jf)
          (ring_carrier
            (two_chart_chart_alg (rr,fk) (laurent_const k) {jf}),
           ring_carrier
            (two_chart_chart_alg (rr,fk) (laurent_const k)
              {ring_inv fk jf}),
           ring_carrier
            (two_chart_chart_alg (rr,fk) (laurent_const k)
              {jf,ring_inv fk jf}))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gauss_q_base; gauss_base; valuation_nonunits] THEN
  STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `q:num`; `M:num`]
    TWO_CHART_LIFT_DATUM_X1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let LIFT_DATUM_X1_GAUSS_BASE_LOCAL = prove
 (`!(k:A ring) (w:A->bool) (kf:C ring) (pr:A->C) q.
     gauss_q_base q (k,w) (kf,pr)
     ==> !c. c IN ring_carrier (subring_generated k w)
             ==> ring_unit (subring_generated k w) c \/
                 ?d. d IN ring_carrier (subring_generated k w) /\
                     c = ring_mul (subring_generated k w)
                          (ring_of_num (subring_generated k w) q) d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gauss_q_base; gauss_base; valuation_nonunits] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) q`]
    VALUATION_UNIFORMIZER_MAXIMAL_IDEAL) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[valuation_subring; DVR]);;

the_interface := mg_lift_bundle7_saved_interface;;
type_invention_error := mg_lift_bundle7_saved_tie;;
