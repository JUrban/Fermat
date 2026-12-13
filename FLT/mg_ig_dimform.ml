(* ========================================================================= *)
(* The dimension formula for Gamma_1(M): for M >= 5 and every weight         *)
(* wt >= 3 there are d linearly independent modular forms of weight wt on    *)
(* Gamma_1(M) with                                                           *)
(*                                                                           *)
(*      (wt - 1) [SL_2(Z) : +-Gamma_1(M)] + 6 c <= 12 d,                     *)
(*                                                                           *)
(* c the number of cusps; the forms can be taken with integral q-expansions, *)
(* and then independent after reduction to any field of characteristic p     *)
(* not dividing M.                                                           *)
(*                                                                           *)
(* The proof: a form wf of weight one on Gamma_1(M) that is not zero and a   *)
(* function vf with vf theta(j) = E(wf)^2                                    *)
(* (FLT/mg_ig_w1sq.ml), half the divisor of wf as a divisor dw with          *)
(* 2 dw = div(vf) + (the weight floor divisor of weight one), and the        *)
(* theorem of Riemann-Roch for wt dw (FLT/mg_ig_dimrr.ml). The weight        *)
(* may be even or odd.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

let mg_ig_dimform_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_dimrr.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_w1div.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;
type_invention_error := false;;

let mg_ig_dimform_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("ig1c_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

let EXISTS_LINEAR_INDEPENDENT_GAMMA1_DIM_FORMULA_LE_CARD = prove
 (`!M wt.
   ~(M = 0) /\ 5 <= M /\ 3 <= wt
   ==> ?d (f:num->complex->complex).
         (!i. i < d ==> modular_form wt (congruence_subgroup_1 M) (f i)) /\
         (!a. (!z. z IN upper_halfplane
                   ==> vsum {i | i < d} (\i. a i * f i z) = Cx(&0))
              ==> !i. i < d ==> a i = Cx(&0)) /\
         (wt - 1) *
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M}) +
         6 * CARD {group_setmul modular_group
                     (right_coset modular_group (congruence_subgroup_1 M) x)
                     {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                              y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group} <=
         12 * d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `M:num` X1_COMPLEX_FUNCTION_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPEC `M:num`
    EXISTS_GAMMA1_WEIGHT_ONE_NE_ZERO_AND_MUL_THETAL_EQ_QEXP_SQ) THEN
  ASM_REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
  DISCH_THEN(X_CHOOSE_THEN `wf:complex->complex`
   (X_CHOOSE_THEN `vf:ig1c_lc` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`M:num`; `wf:complex->complex`; `vf:ig1c_lc`]
    EXISTS_DIVISOR_TWO_MUL_EQ_ORD_ADD_WEIGHT_FLOOR_ONE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
  DISCH_THEN(X_CHOOSE_THEN `dw:(ig1c_lc->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GAMMA1_DIM_FORMULA_OF_HALF_DIVISOR THEN
  MAP_EVERY EXISTS_TAC
   [`wf:complex->complex`; `vf:ig1c_lc`; `dw:(ig1c_lc->bool)frag`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* The bound of the dimension formula: from independent forms over C to      *)
(* forms with integral q-expansions that are independent in characteristic   *)
(* p.                                                                        *)
let EXISTS_LINEAR_INDEPENDENT_INT_SERIES_GAMMA1_OF_LE = prove
 (`!p (kf:C ring) M wt.
  prime p /\ field kf /\ ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\
  ~(p divides M) /\ 3 <= wt
  ==> ?d (gf:num->complex->complex) (pg:num->(1->num)->int).
        (!i. i < d
             ==> modular_form wt (congruence_subgroup_1 M) (gf i) /\
                 is_integral_qexp (gf i) (pg i)) /\
        (!a. (!i. i < d ==> a i IN ring_carrier kf) /\
             ring_sum (laurent_field kf) {i | i < d}
               (\i. ring_mul (laurent_field kf)
                      (laurent_const kf (a i))
                      (int_series_c kf (pg i))) =
             ring_0 (laurent_field kf)
             ==> !i. i < d ==> a i = ring_0 kf) /\
        (wt - 1) *
        CARD
            (group_cosets modular_group
             {x | x IN congruence_subgroup_1 M \/
              mat2_neg x IN congruence_subgroup_1 M}) +
        6 * CARD {group_setmul modular_group
                    (right_coset modular_group (congruence_subgroup_1 M) x)
                    {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                             y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                  x IN group_carrier modular_group} <=
        12 * d`,
  MP_TAC EXISTS_LINEAR_INDEPENDENT_GAMMA1_DIM_FORMULA_LE_CARD THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GAMMA1_DIM_BOUND_INT_SERIES_OF_COMPLEX THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The same at the weight 7. *)
let EXISTS_LINEAR_INDEPENDENT_INT_SERIES_GAMMA1_OF_LE_WEIGHT7 =
  prove
 (`!p (kf:C ring) M.
     prime p /\ field kf /\ ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\
     ~(p divides M)
     ==> ?d (gf:num->complex->complex) (pg:num->(1->num)->int).
           (!i. i < d
                ==> modular_form 7 (congruence_subgroup_1 M) (gf i) /\
                    is_integral_qexp (gf i) (pg i)) /\
           (!a. (!i. i < d ==> a i IN ring_carrier kf) /\
                ring_sum (laurent_field kf) {i | i < d}
                  (\i. ring_mul (laurent_field kf)
                         (laurent_const kf (a i))
                         (int_series_c kf (pg i))) =
                ring_0 (laurent_field kf)
                ==> !i. i < d ==> a i = ring_0 kf) /\
           (7 - 1) *
           CARD
               (group_cosets modular_group
                {x | x IN congruence_subgroup_1 M \/
                 mat2_neg x IN congruence_subgroup_1 M}) +
           6 * CARD {group_setmul modular_group
                       (right_coset modular_group (congruence_subgroup_1 M) x)
                       {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                                y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                     x IN group_carrier modular_group} <=
           12 * d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ th (ARITH_RULE `3 <= 7`))) THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MATCH_ACCEPT_TAC(SPECL [`p:num`; `kf:C ring`; `M:num`; `7`]
    EXISTS_LINEAR_INDEPENDENT_INT_SERIES_GAMMA1_OF_LE));;

remove_type_abbrev "ig1c_lc";;
the_interface := mg_ig_dimform_saved_interface;;
type_invention_error := mg_ig_dimform_saved_tie;;
