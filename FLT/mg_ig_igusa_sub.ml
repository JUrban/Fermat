(* ========================================================================= *)
(* The Igusa field lies in the field of q-expansions of the level M p.       *)
(*                                                                           *)
(* For a field kf of characteristic p and a form f of weight one on          *)
(* Gamma_1(M) with an integral q-expansion pf that is not 0 over kf, the     *)
(* Igusa field igusa_function_field_x1c kf M pf is generated over the field  *)
(* of q-expansions x1_function_field_c kf M of the level M by the Hasse root *)
(* hasse_root_fn kf pf = 1 / pf. This file proves that the Hasse root is a   *)
(* ratio of forms of the level M p with integral q-expansions, for p >= 5    *)
(* (HASSE_ROOT_IN_INT_FORM_RATIOS_X1_MUL) and for p = 2                      *)
(* (HASSE_ROOT_IN_INT_FORM_RATIOS_CHAR_TWO, at the level M itself), and      *)
(* hence that the Igusa field lies in x1_function_field_c kf (M * p) for     *)
(* every prime p other than 3 (IGUSA_FUNCTION_FIELD_SUBSET_X1_MUL): one      *)
(* half of the equality of the two fields.                                   *)
(*                                                                           *)
(* The proof. For p >= 5 there are forms gf, hf on Gamma_1(p) of weights     *)
(* wt + 1 and wt with integral q-expansions that agree modulo p, the one of  *)
(* hf not 0 modulo p (EXISTS_GAMMA1_WEIGHT_ADD_ONE_MAP_ZMOD_EQ); then        *)
(* gf / (hf f) is a ratio of forms of weight wt + 1 on Gamma_1(M * p) whose  *)
(* image over kf is 1 / pf. For p = 2 there is a form of weight one on       *)
(* Gamma_1(M) whose q-expansion is 1 modulo 2                                *)
(* (EXISTS_GAMMA1_WEIGHT_ONE_QCOEFF_INT_TWO_DVD), and its ratio to f has the *)
(* image 1 / pf.                                                             *)
(*                                                                           *)
(* The two statements on the forms are theorems of FLT/mg_ig_w1form.ml.      *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig_igusa_sub_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_w1form.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
type_invention_error := mg_ig_igusa_sub_saved_tie;;

let mg_ig_igusa_sub_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The level M p lies in the levels M and p.                                 *)
let GAMMA1_MUL_SUBSET = prove
 (`!M p. congruence_subgroup_1 (M * p) SUBSET congruence_subgroup_1 M /\
  congruence_subgroup_1 (M * p) SUBSET congruence_subgroup_1 p`,
  REWRITE_TAC[SUBSET; FORALL_MAT2; IN_GAMMA1; GSYM INT_OF_NUM_MUL] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* A field identity: 1 / b = a / (a b).                                      *)
let FIELD_INV_EQ_DIV_MUL = prove
 (`!r a b:A.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(a = ring_0 r) /\ ~(b = ring_0 r)
        ==> ring_inv r b = ring_div r a (ring_mul r a b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul r a b = ring_0 (r:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  FIELD_TAC);;

(* The Hasse root is a ratio of forms of the level M p, for p >= 5.          *)
let HASSE_ROOT_IN_INT_FORM_RATIOS_X1_MUL =
  let isc_mul = prove
   (`!(k:A ring) (p:(1->num)->int) (q:(1->num)->int).
          field k
          ==> int_series_c k
                (ring_mul (powser_ring integer_ring (:1)) p q) =
              ring_mul (laurent_field k)
                (int_series_c k p) (int_series_c k q)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INTEGER_RING;
                  IN_UNIV; SUBSET_UNIV; INFINITE] THEN
      MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])) in
  prove
 (`!p (kf:C ring) M f pf.
        prime p /\ 5 <= p /\ field kf /\ ring_char kf = p /\
        integral_weight_one_form kf M (f,pf)
        ==> hasse_root_fn kf pf IN
            int_form_ratios_c kf (congruence_subgroup_1 (M * p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; hasse_root_fn] THEN
  INTRO_TAC "pp p5 fk ck mf qf nz" THEN
  MP_TAC(SPEC `p:num` EXISTS_GAMMA1_WEIGHT_ADD_ONE_MAP_ZMOD_EQ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:num` (X_CHOOSE_THEN `gf:complex->complex`
   (X_CHOOSE_THEN `hf:complex->complex` (X_CHOOSE_THEN `pg:(1->num)->int`
     (X_CHOOSE_THEN `ph:(1->num)->int` (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
         ["mg",0; "mh",1; "qg",2; "qh",3; "nh",4; "cg",5])))))) THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `~(int_series_c (kf:C ring) ph = ring_0(laurent_field kf)) /\
    int_series_c kf pg = int_series_c kf ph`
  (CONJUNCTS_THEN2 (LABEL_TAC "xh") (LABEL_TAC "xg")) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0] THEN
      REWRITE_TAC[NOT_FORALL_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[INT_SERIES_C] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[RING_OF_INT_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form (wt + 1) (congruence_subgroup_1 (M * p)) gf /\
    modular_form (wt + 1) (congruence_subgroup_1 (M * p)) (\z. hf z * f z) /\
    qexp1 hf /\ qexp1 f`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!k G G' (u:complex->complex).
          modular_form k G u /\ G' SUBSET G ==> modular_form k G' u`
    ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_FORM_ALT] THEN MESON_TAC[MODULAR_FORM_MULT_SUBSET];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GAMMA1_MUL_SUBSET];
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
      ASM_MESON_TAC[GAMMA1_MUL_SUBSET];
      ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW;
                    CONGRUENCE_SUBGROUP_1_TRANSLATION];
      ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW;
                    CONGRUENCE_SUBGROUP_1_TRANSLATION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (kf:C ring)`; `int_series_c (kf:C ring) ph`;
                 `int_series_c (kf:C ring) pf`] FIELD_INV_EQ_DIV_MUL) THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM isc_mul] THEN
  USE_THEN "xg" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`wt + 1`; `gf:complex->complex`;
    `\z:complex. (hf:complex->complex) z * (f:complex->complex) z`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`hf:complex->complex`; `f:complex->complex`;
                   `ph:(1->num)->int`; `pf:(1->num)->int`]
      IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SIMP_TAC[isc_mul; FIELD_MUL_EQ_0;
                 INT_SERIES_C_IN_LAURENT_FIELD]]);;

(* The Hasse root is a ratio of forms of the level M, for p = 2.             *)
let HASSE_ROOT_IN_INT_FORM_RATIOS_CHAR_TWO = prove
 (`!(kf:C ring) M f pf.
        field kf /\ ring_char kf = 2 /\ ~(M = 0) /\ 3 <= M /\
        ~(2 divides M) /\ integral_weight_one_form kf M (f,pf)
        ==> hasse_root_fn kf pf IN
            int_form_ratios_c kf (congruence_subgroup_1 M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; hasse_root_fn] THEN
  INTRO_TAC "fk ck m0 m3 m2 mf qf nz" THEN
  MP_TAC(SPEC `M:num` EXISTS_GAMMA1_WEIGHT_ONE_QCOEFF_INT_TWO_DVD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `b:num->int` (fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
       ["m1",0; "qb",1; "b0",2; "bn",3]))) THEN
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
       [ASM_REWRITE_TAC[GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN
        USE_THEN "b0" MP_TAC THEN CONV_TAC INTEGER_RULE;
        ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN
        USE_THEN "bn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT_NZ]];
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
  MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`1`; `f1:complex->complex`; `f:complex->complex`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP]);;

(* The Igusa field lies in the field of q-expansions of the level M p, for   *)
(* every prime p other than 3.                                               *)
let IGUSA_FUNCTION_FIELD_SUBSET_X1_MUL = prove
 (`!p (kf:C ring) M f pf.
        prime p /\ ~(p = 3) /\ field kf /\ ring_char kf = p /\
        ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
        integral_weight_one_form kf M (f,pf)
        ==> ring_carrier(igusa_function_field_x1c kf M pf) SUBSET
            ring_carrier(x1_function_field_c kf (M * p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p3 fk ck m0 m5 pm wf" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  REWRITE_TAC[igusa_function_field_x1c; x1_function_field_c] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    REWRITE_TAC[GAMMA1_MUL_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hasse_root_fn (kf:C ring) pf IN
       int_form_ratios_c kf (congruence_subgroup_1 (M * p))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `5 <= p` THENL
     [MATCH_MP_TAC HASSE_ROOT_IN_INT_FORM_RATIOS_X1_MUL THEN
      EXISTS_TAC `f:complex->complex` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p = 2` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
       `~(5 <= p) ==> p = 0 \/ p = 1 \/ p = 2 \/ p = 3 \/ p = 4`)) THEN
      USE_THEN "pp" MP_TAC THEN USE_THEN "p3" MP_TAC THEN
      MESON_TAC[PRIME_0; PRIME_1;
                REWRITE_RULE[] (PRIME_CONV `prime 4`)];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`kf:C ring`; `congruence_subgroup_1 M`; `congruence_subgroup_1
            (M * 2)`]
      INT_FORM_RATIOS_C_MONO) THEN
    REWRITE_TAC[GAMMA1_MUL_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HASSE_ROOT_IN_INT_FORM_RATIOS_CHAR_TWO THEN
    EXISTS_TAC `f:complex->complex` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "m5" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_UNION] THEN
  REWRITE_TAC[hasse_root_fn] THEN MATCH_MP_TAC RING_INV THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD]);;

the_interface := mg_ig_igusa_sub_saved_interface;;
type_invention_error := mg_ig_igusa_sub_saved_tie;;
