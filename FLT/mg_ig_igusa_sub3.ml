(* ========================================================================= *)
(* The Igusa field lies in the field of q-expansions of the level M p, for   *)
(* every prime p (the case p = 3 added to FLT/mg_ig_igusa_sub.ml).           *)
(*                                                                           *)
(* For a field kf of characteristic 3 the Hasse root 1 / pf is a ratio of    *)
(* forms of weight one of the level 3 M with integral q-expansions           *)
(* (HASSE_ROOT_IN_INT_FORM_RATIOS_CHAR_THREE): there is a form of weight one *)
(* on Gamma_1(3) whose q-expansion is 1 modulo 3, the sum of Eisenstein      *)
(* series WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT at the level 3 (constant term 1, *)
(* the other coefficients multiples of 6), and its ratio to f has the image  *)
(* 1 / pf over kf. A level N inside the level M at which the Hasse root is   *)
(* such a ratio has the Igusa field inside its field of q-expansions         *)
(* (IGUSA_FUNCTION_FIELD_SUBSET_OF_HASSE_ROOT); hence the inclusion for      *)
(* every prime p (IGUSA_FUNCTION_FIELD_SUBSET_X1_MUL_PRIME): one half of the *)
(* equality of the two fields.                                               *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig_igusa_sub3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_igusa_sub.ml";;
type_invention_error := mg_ig_igusa_sub3_saved_tie;;

let mg_ig_igusa_sub3_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The Hasse root is a ratio of forms of the level 3 M, for p = 3.           *)
let HASSE_ROOT_IN_INT_FORM_RATIOS_CHAR_THREE = prove
 (`!(kf:C ring) M f pf.
        field kf /\ ring_char kf = 3 /\ integral_weight_one_form kf M (f,pf)
        ==> hasse_root_fn kf pf IN
            int_form_ratios_c kf (congruence_subgroup_1 (M * 3))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; hasse_root_fn] THEN
  INTRO_TAC "fk ck mf qf nz" THEN
  MP_TAC(SPECL [`3`; `6`; `1`] WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC PROPER_DIVISORS_DIVIDE_SUB_TWO THEN DISJ2_TAC THEN
      CONV_TAC PRIME_CONV;
      ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f3:complex->complex`
   (X_CHOOSE_THEN `b:num->int` (fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
       ["m3",0; "qb",1; "b0",2; "bn",4]))) THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "fl" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "em" (el 2 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `int_series_c (kf:C ring) (\m:1->num. (b:num->int) (m one)) =
    ring_1(laurent_field kf)`
  (LABEL_TAC "x1") THENL
   [REWRITE_TAC[INT_SERIES_C] THEN
    SUBGOAL_THEN
     `(\m:1->num. ring_of_int (kf:C ring) ((b:num->int) (m one))) =
      ring_1(powser_ring kf (:1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1;
                  FUN_EQ_THM; FORALL_ONE_THM] THEN
      X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INT_1];
        ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN
        REMOVE_THEN "bn" (MP_TAC o SPEC `(m:1->num) one`) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(&6:int) = &3 * &2` SUBST1_TAC THENL
         [INT_ARITH_TAC; ALL_TAC] THEN
        MATCH_ACCEPT_TAC(INTEGER_RULE
         `!a q x:int. a * q divides x ==> a divides x`)];
      USE_THEN "em" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
        MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field kf) (int_series_c (kf:C ring) pf) =
    ring_div (laurent_field kf)
      (int_series_c kf (\m:1->num. (b:num->int) (m one)))
      (int_series_c kf pf)`
  SUBST1_TAC THENL
   [USE_THEN "x1" SUBST1_TAC THEN REWRITE_TAC[ring_div] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
    MATCH_MP_TAC RING_INV THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form 1 (congruence_subgroup_1 (M * 3)) f3 /\
       modular_form 1 (congruence_subgroup_1 (M * 3)) f`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!k G G' (u:complex->complex).
          modular_form k G u /\ G' SUBSET G ==> modular_form k G' u`
    ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_FORM_ALT] THEN MESON_TAC[MODULAR_FORM_MULT_SUBSET];
      ASM_MESON_TAC[GAMMA1_MUL_SUBSET]];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`1`; `f3:complex->complex`; `f:complex->complex`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP]);;

(* A level N inside the level M at which the Hasse root is a ratio of forms  *)
(* with integral q-expansions has the Igusa field inside its field of        *)
(* q-expansions.                                                             *)
let IGUSA_FUNCTION_FIELD_SUBSET_OF_HASSE_ROOT = prove
 (`!(kf:C ring) M N pf.
        field kf /\ congruence_subgroup_1 N SUBSET congruence_subgroup_1 M /\
        hasse_root_fn kf pf IN int_form_ratios_c kf (congruence_subgroup_1 N)
        ==> ring_carrier(igusa_function_field_x1c kf M pf) SUBSET
            ring_carrier(x1_function_field_c kf N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk gs hr" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  REWRITE_TAC[igusa_function_field_x1c; x1_function_field_c] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_UNION] THEN
  REWRITE_TAC[hasse_root_fn] THEN MATCH_MP_TAC RING_INV THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD]);;

(* The Igusa field lies in the field of q-expansions of the level M p, for   *)
(* every prime p.                                                            *)
let IGUSA_FUNCTION_FIELD_SUBSET_X1_MUL_PRIME = prove
 (`!p (kf:C ring) M f pf.
        prime p /\ field kf /\ ring_char kf = p /\
        ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
        integral_weight_one_form kf M (f,pf)
        ==> ring_carrier(igusa_function_field_x1c kf M pf) SUBSET
            ring_carrier(x1_function_field_c kf (M * p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp fk ck m0 m5 pm wf" THEN
  ASM_CASES_TAC `p = 3` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC IGUSA_FUNCTION_FIELD_SUBSET_OF_HASSE_ROOT THEN
    REWRITE_TAC[GAMMA1_MUL_SUBSET] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HASSE_ROOT_IN_INT_FORM_RATIOS_CHAR_THREE THEN
    EXISTS_TAC `f:complex->complex` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IGUSA_FUNCTION_FIELD_SUBSET_X1_MUL THEN
    EXISTS_TAC `f:complex->complex` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := mg_ig_igusa_sub3_saved_interface;;
type_invention_error := mg_ig_igusa_sub3_saved_tie;;
