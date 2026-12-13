(* ========================================================================= *)
(* The bound on the orders of dj at the zeros of j on the q-expansion        *)
(* function field of Gamma_H(M) in characteristic 2 and 3,                   *)
(*                                                                           *)
(*   2 [SL2(Z) : +-Gamma_H(M)] <= sum over the zeros w of j of ord_w(dj)     *)
(*                                + n_0 + n_1728,                            *)
(*                                                                           *)
(* with the census of the zero orders of j as the only antecedent: the       *)
(* Galois model that the bound needs is the one of the two statements on a   *)
(* Galois model in characteristic 2 and 3 (on the type of an algebraic       *)
(* closure of the function field). They rest on the theorem on the natural   *)
(* embeddings of the field of Gamma_1(M).                                    *)
(* ========================================================================= *)

let mg_good_modelend_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_good_modelcards.ml";;
type_invention_error := false;;
needs "FLT/mg_good_wild.ml";;
type_invention_error := true;;

let mg_good_modelend_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let mg_good_modelend_tac bound host =
  let la = `:((1->num)->A)#((1->num)->A)->bool` in
  let hty = mk_type("prod",[la; `:num`]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [hty,`:C`] bound) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC host THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FFK_JQ_IN_QEXP_FUNCTION_FIELD_C THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; GAMMAH_SUBSET_SL2Z];;

let TWO_MUL_INDEX_LE_SUM_ORD_DIFF_D_OF_CHAR_TWO_OF_CENSUS =
 prove
 (`!M (H:num->bool) (k:A ring) s0.
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     ~(2 divides M) /\
     algebraically_closed_field k /\ ring_char k = 2 /\
     FINITE s0 /\
     (!w. w IN s0 <=>
          curve_place (k,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k)) /\
     (!w. w IN s0
          ==> curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &1 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &3 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &4 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &6 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &12) /\
     isum s0
      (\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
             (modular_jq k)) =
     &(CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))) /\
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &1} +
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &3} +
     2 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &4} +
     2 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &6} +
     4 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &12} =
     CARD {group_setmul modular_group
             (right_coset modular_group (gammaH M H) x)
             {group_zpow modular_group
              (ring_matrix_mul integer_ring sl2_s sl2_t)
              n | n IN (:int)} |
           x IN group_carrier modular_group} /\
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &1} +
     3 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &3} +
     2 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &4} +
     4 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &6} +
     6 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &12} =
     CARD {group_setmul modular_group
             (right_coset modular_group (gammaH M H) x)
             {group_zpow modular_group sl2_s n | n IN (:int)} |
           x IN group_carrier modular_group}
     ==> &2 * &(CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))) <=
         isum s0
          (\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
                (curve_kahler_coeff
                  (k,qexp_function_field_c k (gammaH M H)) (laurent_const k)
                  (curve_uniformizer
                    (qexp_function_field_c k (gammaH M H)) w)
                  (kahler_d (k,qexp_function_field_c k (gammaH M H))
                            (laurent_const k) (modular_jq k)))) +
         &(CARD {group_setmul modular_group
                   (right_coset modular_group (gammaH M H) x)
                   {group_zpow modular_group
                    (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)}
                        |
                 x IN group_carrier modular_group}) +
         &(CARD {group_setmul modular_group
                   (right_coset modular_group (gammaH M H) x)
                   {group_zpow modular_group sl2_s n | n IN (:int)} |
                 x IN group_carrier modular_group})`,
  mg_good_modelend_tac
   TWO_MUL_INDEX_LE_SUM_ORD_DIFF_D_OF_CHAR_TWO_OF_MODEL_AND_CENSUS
   EXISTS_GALOIS_ORD_DVD_TWELVE_QEXP_FIELD_GAMMAH_OF_CHAR_TWO);;

let TWO_MUL_INDEX_LE_SUM_ORD_DIFF_D_OF_CHAR_THREE_OF_CENSUS =
 prove
 (`!M (H:num->bool) (k:A ring) s0.
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     ~(3 divides M) /\
     algebraically_closed_field k /\ ring_char k = 3 /\
     FINITE s0 /\
     (!w. w IN s0 <=>
          curve_place (k,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k)) /\
     (!w. w IN s0
          ==> curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &1 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &2 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &3 \/
              curve_ord (qexp_function_field_c k (gammaH M H)) w
                (modular_jq k) = &6) /\
     isum s0
      (\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
             (modular_jq k)) =
     &(CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))) /\
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &1} +
     2 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &2} +
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &3} +
     2 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &6} =
     CARD {group_setmul modular_group
             (right_coset modular_group (gammaH M H) x)
             {group_zpow modular_group
              (ring_matrix_mul integer_ring sl2_s sl2_t)
              n | n IN (:int)} |
           x IN group_carrier modular_group} /\
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &1} +
     CARD {w | w IN s0 /\
               curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k) = &2} +
     2 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &3} +
     3 * CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &6} =
     CARD {group_setmul modular_group
             (right_coset modular_group (gammaH M H) x)
             {group_zpow modular_group sl2_s n | n IN (:int)} |
           x IN group_carrier modular_group}
     ==> &2 * &(CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))) <=
         isum s0
          (\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
                (curve_kahler_coeff
                  (k,qexp_function_field_c k (gammaH M H)) (laurent_const k)
                  (curve_uniformizer
                    (qexp_function_field_c k (gammaH M H)) w)
                  (kahler_d (k,qexp_function_field_c k (gammaH M H))
                            (laurent_const k) (modular_jq k)))) +
         &(CARD {group_setmul modular_group
                   (right_coset modular_group (gammaH M H) x)
                   {group_zpow modular_group
                    (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)}
                        |
                 x IN group_carrier modular_group}) +
         &(CARD {group_setmul modular_group
                   (right_coset modular_group (gammaH M H) x)
                   {group_zpow modular_group sl2_s n | n IN (:int)} |
                 x IN group_carrier modular_group})`,
  mg_good_modelend_tac
   TWO_MUL_INDEX_LE_SUM_ORD_DIFF_D_OF_CHAR_THREE_OF_MODEL_AND_CENSUS
   EXISTS_GALOIS_ORD_DVD_SIX_QEXP_FIELD_GAMMAH_OF_CHAR_THREE);;

the_interface := mg_good_modelend_saved_interface;;
type_invention_error := mg_good_modelend_saved_tie;;
