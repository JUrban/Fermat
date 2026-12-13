(* ========================================================================= *)
(* The genus of the Igusa curve against the genus of X_1(N q): the count of  *)
(* the supersingular places, the inequality of the genera, and the           *)
(* statement G6_HALF.                                                        *)
(*                                                                           *)
(* For an algebraically closed field kf of characteristic p >= 3 and a       *)
(* level M >= 5 prime to p:                                                  *)
(*  - the supersingular places of the level M number (p - 1) index / 12      *)
(*    (IGUSA_SS_PLACES_COUNT): for p >= 5 the zeros of j - s have the width  *)
(*    of s as their order, their orders add up to the degree of j, which is  *)
(*    the index, and the inverse widths of the supersingular s add up to     *)
(*    (p - 1) / 12; for p = 3 the zeros of j have the order 6;               *)
(*  - with gx the genus of X_1(M p) in characteristic 0, gi the genus of     *)
(*    the Igusa field and s the number of supersingular places:              *)
(*    gx + 1 <= 2 gi + s (IGUSA_GENUS_LE), from the genus formulas of the    *)
(*    levels M p and M, the index and the cusps of the level M p, the        *)
(*    count, and the Hurwitz bound of FLT/mg_ig7_hur.ml;                     *)
(*  - hence G6_HALF: gx + 2 gn <= gd + 2 gi, with the inequality of the      *)
(*    genera of X_1(M) and its quotient (G6_UNR of FLT/mg_ig_unr.ml).        *)
(* The index and the cusps of Gamma_1(M p) are taken from                    *)
(* FLT/mf_gamma0counts.ml; there the cusps are the double cosets of          *)
(* Gamma_1 with the group of the +-Gamma_1, here with the group of the       *)
(* +-T^n: the two double cosets of an element are the same set               *)
(* (GAMMA1_DOUBLE_COSET_TPOW).                                               *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig7_half_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig7_hur.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1ff.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_genus.ml";;
type_invention_error := false;;
needs "FLT/mg_good_modelcards.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1ends.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_milestone.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_unr.ml";;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
type_invention_error := mg_ig7_half_saved_tie;;

let mg_ig7_half_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The double coset of g for Gamma_1(N) and the group of the +-T^n is its    *)
(* double coset for Gamma_1(N) and the group of the +-Gamma_1(N); the index  *)
(* and the cusps of Gamma_1(M p) in these terms.                             *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_MUL_EQ_GAMMA1_MUL_TPOW = prove
 (`!N g k. g IN group_carrier modular_group /\ k IN congruence_subgroup_1 N
           ==> ?a n. a IN congruence_subgroup_1 N /\
                     ring_matrix_mul integer_ring g k =
                         ring_matrix_mul integer_ring
                             (ring_matrix_mul integer_ring a g)
                                 (ring_mat2 (&1) n (&0) (&1))`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; IN_GAMMA1] THEN
  MAP_EVERY X_GEN_TAC
   [`N:num`; `g1:int`; `g2:int`; `g3:int`; `g4:int`;
    `k1:int`; `k2:int`; `k3:int`; `k4:int`] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `(ring_mat2 ((g1 * k1 + g2 * k3) * g4 -
                (g1 * (k2 - k1 * k2) + g2 * (k4 - k3 * k2)) * g3)
                    ((g1 * (k2 - k1 * k2) + g2 * (k4 - k3 * k2)) * g1 -
                                                      (g1 * k1 + g2 * k3) * g2)
                                                          ((g3 * k1 + g4 * k3)
                                                              * g4 -
                              (g3 * (k2 - k1 * k2) + g4 * (k4 - k3 * k2)) * g3)
                                  ((g3 * (k2 - k1 * k2) + g4 * (k4 - k3 * k2))
                                   * g1 -
                                                      (g3 * k1 + g4 * k3) *
                                                          g2):mat2)` THEN
  EXISTS_TAC `k2:int` THEN
  REWRITE_TAC[IN_GAMMA1; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN
    UNDISCH_TAC `k1 * k4 - k2 * k3:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(&N:int) divides k3` THEN
    UNDISCH_TAC `(k1:int == &1) (mod &N)` THEN
    UNDISCH_TAC `(k4:int == &1) (mod &N)` THEN INTEGER_TAC;
    UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN
    UNDISCH_TAC `(&N:int) divides k3` THEN
    UNDISCH_TAC `(k1:int == &1) (mod &N)` THEN
    UNDISCH_TAC `(k4:int == &1) (mod &N)` THEN INTEGER_TAC;
    UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN
    UNDISCH_TAC `(&N:int) divides k3` THEN
    UNDISCH_TAC `(k1:int == &1) (mod &N)` THEN
    UNDISCH_TAC `(k4:int == &1) (mod &N)` THEN INTEGER_TAC;
    UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `g1 * g4 - g2 * g3:int = &1` THEN CONV_TAC INT_RING]);;

let GAMMA1_DOUBLE_COSET_TPOW = prove
 (`!N g. g IN group_carrier modular_group
         ==> group_setmul modular_group
             (right_coset modular_group (congruence_subgroup_1 N) g)
               {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} =
             group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 N) g)
               {x | x IN congruence_subgroup_1 N \/
                mat2_neg x IN congruence_subgroup_1 N}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` (DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[MAT2_NEG_NEG; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DOUBLE_COSET_AS_SETMUL; SL2Z_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:mat2`; `k:mat2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `!b. b IN congruence_subgroup_1 N
        ==> ?a2 n. a2 IN congruence_subgroup_1 N /\
                   ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring a g) b =
                   ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring a2 g)
                           (ring_mat2 (&1) n (&0) (&1):mat2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `g:mat2`; `b:mat2`]
      GAMMA1_MUL_EQ_GAMMA1_MUL_TPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:mat2` (X_CHOOSE_THEN `n:int`
     STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
    [`ring_matrix_mul integer_ring (a:mat2) (a0:mat2)`; `n:int`] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
             [`modular_group`; `congruence_subgroup_1 N`; `a:mat2`; `a0:mat2`]
        IN_SUBGROUP_MUL) THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SL2Z_GROUP];
      ASM_REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC]];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `k:mat2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:mat2` (X_CHOOSE_THEN `n:int`
     STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a2:mat2`; `(ring_mat2 (&1) n (&0) (&1):mat2)`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:int` THEN REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `mat2_neg k`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:mat2` (X_CHOOSE_THEN `n:int`
     STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
    [`a2:mat2`; `mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)`]
    THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `n:int` THEN REWRITE_TAC[];
      REWRITE_TAC[MAT2_NEG_MUL_RIGHT] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG]]]);;

let INDEX_AND_CUSPS_GAMMA1_MUL_PRIME = prove
 (`!M p. 5 <= M /\ prime p /\ ~(p divides M)
         ==> CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 (M * p) \/
                                                  mat2_neg x IN
                                                      congruence_subgroup_1
                                                          (M * p)}) =
             (p EXP 2 - 1) *
             CARD
                 (group_cosets modular_group
                  {x | x IN congruence_subgroup_1 M \/
                   mat2_neg x IN congruence_subgroup_1 M}) /\
             CARD {group_setmul modular_group
                     (right_coset modular_group (congruence_subgroup_1 (M * p))
                      x)
                     {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                              y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group} =
             2 * (p - 1) *
             CARD {group_setmul modular_group
                     (right_coset modular_group (congruence_subgroup_1 M) x)
                     {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                              y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group}`,
  let lemma = prove
   (`!N.
    {group_setmul modular_group
     (right_coset modular_group (congruence_subgroup_1 N) x)
            {y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
             y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)} |
          x IN group_carrier modular_group} =
         {group_setmul modular_group
          (right_coset modular_group (congruence_subgroup_1 N) x)
            {x | x IN congruence_subgroup_1 N \/
             mat2_neg x IN congruence_subgroup_1 N} |
          x IN group_carrier modular_group}`,
    GEN_TAC THEN REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GAMMA1_DOUBLE_COSET_TPOW THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    INDEX_GAMMA1_MUL_AND_CARD_DOUBLE_COSETS_GAMMA1_MUL_OF_PRIME_OF_NOT_DVD)
  THEN
  REWRITE_TAC[lemma; GAMMA1_PLUS_MINUS_GENERATED] THEN
  TRY(DISCH_THEN ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* The number of the supersingular places of the level M is                  *)
(* (p - 1) index / 12, for p >= 3.                                           *)
(* ------------------------------------------------------------------------- *)

let IGUSA_SS_PLACES_COUNT = prove
 (`!p (kf:C ring) M.
     prime p /\ 3 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M)
     ==> 12 * CARD (igusa_ss_places p kf M) =
         (p - 1) *
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M})`,
  let tw = `w:(((1->num)->C)#((1->num)->C)->bool)->bool`
  and lems = map REAL_FIELD
   [`!c i:real. &3 * c = i ==> c = i * inv(&3)`;
    `!c i:real. &2 * c = i ==> c = i * inv(&2)`;
    `!c i:real. &1 * c = i ==> c = i * inv(&1)`] in
  REPEAT GEN_TAC THEN INTRO_TAC "pp p3 ac ck m0 m5 pm" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`]
    FINRANK_ADJOIN_X1_EQ_INDEX_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `idx =
       CARD
           (group_cosets modular_group
            {x | x IN congruence_subgroup_1 M \/
             mat2_neg x IN congruence_subgroup_1 M})` THEN
  DISCH_THEN(LABEL_TAC "deg") THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`] IGUSA_SS_PLACES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!b e. b IN ring_carrier kf /\
          (!w. curve_place (kf,x1_function_field_c kf M)
                           (laurent_const kf) w /\
               &0 < curve_ord (x1_function_field_c kf M) w
                      (ring_sub (laurent_field kf) (modular_jq kf)
                                (laurent_const kf b))
               ==> curve_ord (x1_function_field_c kf M) w
                     (ring_sub (laurent_field kf) (modular_jq kf)
                               (laurent_const kf b)) = &e)
          ==> e * CARD {w | curve_place (kf:C ring,x1_function_field_c kf M)
                                        (laurent_const kf) w /\
                            &0 < curve_ord (x1_function_field_c kf M) w
                                   (ring_sub (laurent_field kf)
                                      (modular_jq kf)
                                      (laurent_const kf b))} = idx`
  (LABEL_TAC "zc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`; `b:C`;
      `e:num`] CURVE_ZEROS_CARD_OF_CONSTANT_ORD) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pp" (STRIP_ASSUME_TAC o MATCH_MP PRIME_TWO_THREE_OR_GE_FIVE)
  THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "p3" MP_TAC THEN ARITH_TAC;
    ALL_TAC;
    ALL_TAC] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ec_ssjset 3 (kf:C ring) = {ring_0 kf}` SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `~((s:C->bool) = {}) /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EC_SSJSET_NONEMPTY THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `a:C` THEN DISCH_TAC THEN
        MATCH_MP_TAC EC_SSJSET_CHAR3_EQ_0 THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_SSJSET_POW_QSQ THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[NSUM_SING] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN
     `ring_sub (laurent_field kf) (modular_jq kf)
        (laurent_const kf (ring_0 (kf:C ring))) = modular_jq kf`
    (LABEL_TAC "sub0") THENL
     [MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th)]) THEN
      MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`kf:C ring`; `M:num`] NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM)
    THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [USE_THEN "m5" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `pf:(1->num)->int` (LABEL_TAC "wf"))) THEN
    REMOVE_THEN "zc" (MP_TAC o SPECL [`ring_0 (kf:C ring)`; `6`]) THEN
    ASM_REWRITE_TAC[RING_0] THEN ANTS_TAC THENL
     [X_GEN_TAC tw THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                     `pf:(1->num)->int`; tw]
        HASSE_ROOT_SQ_ORD_AT_ZERO_CHAR_THREE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ec_ssjset p (kf:C ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN
  SUBGOAL_THEN
   `sum (ec_ssjset p (kf:C ring))
      (\b. &(CARD {w | curve_place (kf,x1_function_field_c kf M)
                                   (laurent_const kf) w /\
                       &0 < curve_ord (x1_function_field_c kf M) w
                              (ring_sub (laurent_field kf) (modular_jq kf)
                                        (laurent_const kf b))})) =
    sum (ec_ssjset p kf)
      (\b. &idx * inv(if b = ring_0 kf then &3
                     else if b = ring_of_num kf 1728 then &2 else &1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:C) IN ring_carrier kf` ASSUME_TAC THENL
     [UNDISCH_TAC `b IN ec_ssjset p (kf:C ring)` THEN
      SIMP_TAC[ec_ssjset; IN_ELIM_THM];
      ALL_TAC] THEN
    REMOVE_THEN "zc" (MP_TAC o SPECL [`b:C`; `ec_jwidth (kf:C ring) b`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC tw THEN INTRO_TAC "plw posw" THEN
      MATCH_MP_TAC ORD_SUB_CONST_EQ_JWIDTH_X1 THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
          `laurent_const (kf:C ring)`; tw; `modular_jq (kf:C ring)`; `b:C`]
         CURVE_ORD_NONNEG_OF_SUB_CONST_POS) THEN
        ASM_REWRITE_TAC[X1_FIELD_OPS];
        USE_THEN "posw" MP_TAC THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ec_jwidth; GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    FIRST(map MATCH_ACCEPT_TAC lems);
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`] EC_SSJSET_SUM_INV_JWIDTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&(p - 1):real = &p - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The inequality of the genera: gx + 1 <= 2 gi + s, from the count of the   *)
(* supersingular places (every prime p), and so for p >= 3.                  *)
(* ------------------------------------------------------------------------- *)

let IGUSA_GENUS_LE_OF_COUNT = prove
 (`!p (kf:C ring) (k:B ring) (h:real->B) M f pf.
     prime p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     (p - 1) *
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M}) <=
     12 * CARD (igusa_ss_places p kf M)
     ==> curve_genus
          (k,laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field
                (congruence_subgroup_1 (M * p))))
          (laurent_const k) + 1 <=
         2 * curve_genus (kf,igusa_function_field_x1c kf M pf)
                         (laurent_const kf) +
         CARD (igusa_ss_places p kf M)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm wf ak ah cnt" THEN
  USE_THEN "pp" (LABEL_TAC "p3" o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(M * p = 0) /\ 5 <= M * p` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
     [USE_THEN "m0" MP_TAC THEN USE_THEN "p3" MP_TAC THEN ARITH_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `M * 1` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES];
        REWRITE_TAC[LE_MULT_LCANCEL] THEN USE_THEN "p3" MP_TAC THEN
        ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC IGUSA_GENUS_LE_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`;
    `curve_genus (kf:C ring,x1_function_field_c kf M) (laurent_const kf)`;
    `CARD
        (group_cosets modular_group
         {x | x IN congruence_subgroup_1 (M * p) \/
          mat2_neg x IN congruence_subgroup_1 (M * p)})`;
    `CARD {group_setmul modular_group
             (right_coset modular_group (congruence_subgroup_1 (M * p)) x)
             {y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
              y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)} |
           x IN group_carrier modular_group}`;
    `CARD
        (group_cosets modular_group
         {x | x IN congruence_subgroup_1 M \/
          mat2_neg x IN congruence_subgroup_1 M})`;
    `CARD
        {group_setmul modular_group
         (right_coset modular_group (congruence_subgroup_1 M) x)
             {y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
              y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)} |
           x IN group_carrier modular_group}`] THEN
  MP_TAC(SPECL [`M:num`; `p:num`] INDEX_AND_CUSPS_GAMMA1_MUL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M * p`]
      TWELVE_MUL_GENUS_LBC_GAMMA1) THEN
    MP_TAC(SPECL [`M:num`; `p:num`] INDEX_AND_CUSPS_GAMMA1_MUL_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    MP_TAC(ISPECL [`p:num`; `kf:C ring`; `k:B ring`; `h:real->B`; `M:num`]
      GENUS_X1_EQ_GENUS_LBC_GAMMA1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TWELVE_MUL_GENUS_LBC_GAMMA1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IGUSA_HURWITZ_BOUND THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]]);;

let IGUSA_GENUS_LE = prove
 (`!p (kf:C ring) (k:B ring) (h:real->B) M f pf.
     prime p /\ 3 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h
     ==> curve_genus
          (k,laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field
                (congruence_subgroup_1 (M * p))))
          (laurent_const k) + 1 <=
         2 * curve_genus (kf,igusa_function_field_x1c kf M pf)
                         (laurent_const kf) +
         CARD (igusa_ss_places p kf M)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p3 ac ck m0 m5 pm wf ak ah" THEN
  MATCH_MP_TAC IGUSA_GENUS_LE_OF_COUNT THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`] IGUSA_SS_PLACES_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The statement G6_HALF: with M = N q, q prime not dividing N.              *)
(* ------------------------------------------------------------------------- *)

let G6_HALF = prove
 (`!(k:B ring) (h:real->B) (kf:C ring) M q.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     algebraically_closed_field kf /\ ring_char kf = q /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let gx = curve_genus (k,x1_function_field_bar k h M)
                              (laurent_const k)
         and gd = curve_genus
                   (k,laurent_base_change (rational_field,k) h
                        (x1x0_function_field_c rational_field (M DIV q) M))
                   (laurent_const k)
         and gi = curve_genus (kf,x1_function_field_c kf M)
                              (laurent_const kf)
         and gn = curve_genus (kf,x1_function_field_c kf (M DIV q))
                              (laurent_const kf) in
         gx + 2 * gn <= gd + 2 * gi`,
  REPEAT GEN_TAC THEN INTRO_TAC "ak ah ac ck m0 pq qm q2 n5" THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`] G6_UNR) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`; `q:num`] G6_HUR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(LABEL_TAC "hur") THEN DISCH_THEN(LABEL_TAC "unr") THEN
  MATCH_MP_TAC IGUSA_HALF_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`CARD (igusa_ss_places q (kf:C ring) (M DIV q))`; `q:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "q3") THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(SPECL [`M:num`; `q:num`] LEVEL_DIV_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = M DIV q` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`kf:C ring`; `N:num`] NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "n5" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `pf:(1->num)->int` (LABEL_TAC "wf"))) THEN
  MP_TAC(ISPECL [`q:num`; `kf:C ring`; `N:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] X1_MUL_EQ_IGUSA_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field;
              x1_function_field_c] THEN
  MATCH_MP_TAC IGUSA_GENUS_LE THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_ig7_half_saved_interface;;
type_invention_error := mg_ig7_half_saved_tie;;
