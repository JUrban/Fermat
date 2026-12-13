(* ========================================================================= *)
(* The Igusa curve over the curve of the level M in characteristic p: the    *)
(* degree p - 1, the orders of the Kummer function at the supersingular      *)
(* places, and the Hurwitz bound for the genus.                              *)
(*                                                                           *)
(* For an algebraically closed field kf of characteristic p, a level M >= 5  *)
(* prime to p and a form of weight one on gamma1 M with an integral          *)
(* q-expansion pf that is not 0 over kf, the Hasse root is a = 1 / pf in     *)
(* kf((t)) and the Igusa field is the field of the level M with a adjoined.  *)
(* This file proves:                                                         *)
(*  - a lies in the field of the level M in characteristic 2                 *)
(*    (KUMMER_GENERATOR_ONE_HASSE_ROOT_CHAR_TWO): a = g^2 / (f g) for a form *)
(*    g of weight one that is 1 modulo 2;                                    *)
(*  - a^(p-1) lies in the field of the level M for every prime p             *)
(*    (KUMMER_GENERATOR_HASSE_ROOT_X1) and the Igusa field has degree p - 1  *)
(*    over it (FINRANK_X1_IGUSA_EQ_SUB_ONE);                                 *)
(*  - the supersingular places of the level M (the places where j takes a    *)
(*    supersingular value) are the zeros of the j - s, s supersingular, and  *)
(*    are finite in number (IGUSA_SS_PLACES_ALT, IGUSA_SS_PLACES_FINITE);    *)
(*  - the order of b = a^(p-1) at a supersingular place is 1 modulo p - 1    *)
(*    (IGUSA_SS_PLACE_ORD): for p >= 5 by the relation of the orders         *)
(*    4 e4 ord j + 6 e6 ord (j - 1728) + 12 ord P = 12 ord b + (p - 1) ord T *)
(*    with the width of j - s and 12 | ord T (HASSE_ROOT_POW_ORD_AT_ZERO);   *)
(*    for p = 3 by j = b^6 T and the Galois model in which the order of j    *)
(*    at a zero divides 6, so that this order is 6                           *)
(*    (HASSE_ROOT_SQ_ORD_AT_ZERO_CHAR_THREE);                                *)
(*  - hence the lower bound for the genus gi of the Igusa field against the  *)
(*    genus gn of the level M and the number s of supersingular places:      *)
(*    (p - 1) (2 gn - 2) + s (p - 2) <= 2 gi - 2 (IGUSA_HURWITZ_BOUND), and  *)
(*    with the identification of the Igusa field with the field of the       *)
(*    level M p the statement G6_HUR.                                        *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig7_hur_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_kummer.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ig7_base.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_w1form.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssjcount.ml";;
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
type_invention_error := mg_ig7_hur_saved_tie;;

let mg_ig7_hur_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The field of the level M inside k((t)); the Igusa field as a simple       *)
(* extension.                                                                *)
(* ------------------------------------------------------------------------- *)

let X1_FIELD_LAURENT_SUBFIELD = prove
 (`!(k:A ring) M.
        field k
        ==> field (laurent_field k) /\
            field_extension (x1_function_field_c k M,laurent_field k) I /\
            (!y. y IN ring_carrier (x1_function_field_c k M)
                 ==> y IN ring_carrier (laurent_field k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                  FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

let IGUSA_FIELD_EQ_ADJOIN = prove
 (`!(kf:C ring) M pf.
        igusa_function_field_x1c kf M pf =
        subfield_generated (laurent_field kf)
         (hasse_root_fn kf pf INSERT
          ring_carrier (x1_function_field_c kf M))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[igusa_function_field_x1c] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The supersingular places of the level M: the zeros of the functions       *)
(* j - s for the supersingular j-invariants s; they are finite in number.    *)
(* ------------------------------------------------------------------------- *)

let IGUSA_SS_PLACES_ALT = prove
 (`!q (kf:C ring) M w.
     algebraically_closed_field kf /\ ~(M = 0)
     ==> (w IN igusa_ss_places q kf M <=>
          ?j0. j0 IN ec_ssjset q kf /\
               curve_place (kf,x1_function_field_c kf M)
                           (laurent_const kf) w /\
               &0 < curve_ord (x1_function_field_c kf M) w
                      (ring_sub (laurent_field kf) (modular_jq kf)
                                (laurent_const kf j0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  REWRITE_TAC[igusa_ss_places; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!b. b IN ec_ssjset q (kf:C ring)
        ==> (!w. curve_place (kf,x1_function_field_c kf M)
                             (laurent_const kf) w /\
                 modular_jq kf IN w /\
                 curve_eval (kf,x1_function_field_c kf M)
                            (laurent_const kf) w (modular_jq kf) = b <=>
                 curve_place (kf,x1_function_field_c kf M)
                             (laurent_const kf) w /\
                 &0 < curve_ord (x1_function_field_c kf M) w
                        (ring_sub (laurent_field kf) (modular_jq kf)
                                  (laurent_const kf b)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`; `b:C`]
     CURVE_FIBRE_EQ_ZEROS) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN ANTS_TAC THENL
     [UNDISCH_TAC `b IN ec_ssjset q (kf:C ring)` THEN
      SIMP_TAC[ec_ssjset; IN_ELIM_THM];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let IGUSA_SS_PLACES_FINITE = prove
 (`!q (kf:C ring) M.
     prime q /\ algebraically_closed_field kf /\ ring_char kf = q /\
     ~(M = 0)
     ==> FINITE (igusa_ss_places q kf M) /\
         CARD (igusa_ss_places q kf M) =
         nsum (ec_ssjset q kf)
          (\b. CARD {w | curve_place (kf,x1_function_field_c kf M)
                                     (laurent_const kf) w /\
                         &0 < curve_ord (x1_function_field_c kf M) w
                                (ring_sub (laurent_field kf) (modular_jq kf)
                                          (laurent_const kf b))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`;
    `ec_ssjset q (kf:C ring)`] CURVE_FIBRES_FINITE_CARD) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS; igusa_ss_places] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[];
    SIMP_TAC[SUBSET; ec_ssjset; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2: the Hasse root lies in the field of the level M.        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_GENERATOR_ONE_HASSE_ROOT_CHAR_TWO = prove
 (`!(kf:C ring) M f pf.
     field kf /\ ring_char kf = 2 /\ ~(M = 0) /\ 5 <= M /\
     ~(2 divides M) /\ integral_weight_one_form kf M (f,pf)
     ==> is_kummer_generator (laurent_field kf) 1
           (x1_function_field_c kf M) (hasse_root_fn kf pf)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; hasse_root_fn; is_kummer_generator;
              x1_function_field_c] THEN
  INTRO_TAC "fk ck m0 m5 pm mf qf nz" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INT_SERIES_C_IN_LAURENT_FIELD] THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
  MP_TAC(SPEC `M:num` EXISTS_GAMMA1_WEIGHT_ONE_QCOEFF_INT_TWO_DVD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "m5" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `p0 = (\m. (b:num->int) (m one)):(1->num)->int` THEN
  SUBGOAL_THEN `is_integral_qexp f0 (p0:(1->num)->int)` ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN ASM_REWRITE_TAC[IS_INTEGRAL_QEXP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `int_series_c (kf:C ring) p0 = ring_1 (laurent_field kf)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_SERIES_C_EQ_1 THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "p0" THEN X_GEN_TAC `m:1->num` THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&2:int) divides b 0 - &1` THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[RING_OF_INT_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `1`; `1`; `\z:complex. (f0:complex->complex) z pow 2`;
    `ring_pow (powser_ring integer_ring (:1)) (p0:(1->num)->int) 2`;
    `f0:complex->complex`; `p0:(1->num)->int`]
   INV_INT_SERIES_POW_IN_QEXP_FIELD) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M:num`; `1`; `f0:complex->complex`; `p0:(1->num)->int`;
                 `2`] INT_FORM_POW_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[INT_SERIES_C_POW; RING_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* a^(p-1) lies in the field of the level M for every prime p.               *)
(* ------------------------------------------------------------------------- *)

let KUMMER_GENERATOR_HASSE_ROOT_X1 = prove
 (`!p (kf:C ring) M f pf.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf)
     ==> is_kummer_generator (laurent_field kf) (p - 1)
           (x1_function_field_c kf M) (hasse_root_fn kf pf)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm wf" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  USE_THEN "pp" (STRIP_ASSUME_TAC o MATCH_MP PRIME_TWO_THREE_OR_GE_FIVE)
  THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC KUMMER_GENERATOR_ONE_HASSE_ROOT_CHAR_TWO THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC KUMMER_GENERATOR_TWO_HASSE_ROOT_CHAR_THREE THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC KUMMER_GENERATOR_HASSE_ROOT THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the Igusa field over the field of the level M is p - 1:     *)
(* for p >= 5 no power b^d, 0 < d < p - 1, of b = a^(p-1) is a (p-1)-th      *)
(* power in the field of the level M; for p = 3 the root a is not in that    *)
(* field; for p = 2 it is.                                                   *)
(* ------------------------------------------------------------------------- *)

let FINRANK_X1_IGUSA_EQ_SUB_ONE = prove
 (`!p (kf:C ring) M f pf.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf)
     ==> extension_degree
          (x1_function_field_c kf M,igusa_function_field_x1c kf M pf) I =
         p - 1`,
  let tI = `I:(((1->num)->C)#((1->num)->C)->bool)->
              (((1->num)->C)#((1->num)->C)->bool)`
  and tc = `c:((1->num)->C)#((1->num)->C)->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm wf" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_LAURENT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fl ext sub" THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fK" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] KUMMER_GENERATOR_HASSE_ROOT_X1) THEN
  ASM_REWRITE_TAC[is_kummer_generator] THEN INTRO_TAC "n0 aL a0 bK" THEN
  USE_THEN "pp" (STRIP_ASSUME_TAC o MATCH_MP PRIME_TWO_THREE_OR_GE_FIVE)
  THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `igusa_function_field_x1c (kf:C ring) M pf = x1_function_field_c kf M`
    SUBST1_TAC THENL
     [REWRITE_TAC[igusa_function_field_x1c] THEN
      SUBGOAL_THEN
       `ring_carrier (x1_function_field_c (kf:C ring) M) UNION
        {hasse_root_fn kf pf} =
        ring_carrier (x1_function_field_c kf M)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(a:((1->num)->C)#((1->num)->C)->bool) IN s
          ==> s UNION {a} = s`) THEN
        USE_THEN "bK" MP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_SIMP_TAC[RING_POW_1];
        REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                    SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]];
      CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC EXTENSION_DEGREE_REFL THEN
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                   `pf:(1->num)->int`] HASSE_ROOT_NOT_IN_X1_CHAR_THREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nin") THEN
    REWRITE_TAC[igusa_function_field_x1c] THEN
    MP_TAC(ISPECL
     [`x1_function_field_c (kf:C ring) M`; `laurent_field (kf:C ring)`; tI;
      `3 - 1`;
      `ring_pow (laurent_field kf) (hasse_root_fn (kf:C ring) pf) (3 - 1)`;
      `hasse_root_fn (kf:C ring) pf`] RADICAL_DEGREE_OF_NOT_POWER) THEN
    REWRITE_TAC[IMAGE_I; I_THM; X1_FIELD_OPS] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`d:num`; tc] THEN INTRO_TAC "d0 d2 cK" THEN
      SUBGOAL_THEN `d = 1` SUBST1_TAC THENL
       [USE_THEN "d0" MP_TAC THEN USE_THEN "d2" MP_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(c:((1->num)->C)#((1->num)->C)->bool) IN
        ring_carrier (laurent_field kf)`
      (LABEL_TAC "cL") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_1; RING_POW; INTEGRAL_DOMAIN_SQUARE_EQ;
                   FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
       [ASM_MESON_TAC[];
        MP_TAC(ISPECL
         [`x1_function_field_c (kf:C ring) M`;
          `ring_neg (laurent_field kf) (hasse_root_fn (kf:C ring) pf)`]
         RING_NEG) THEN
        ASM_REWRITE_TAC[X1_FIELD_OPS] THEN ASM_SIMP_TAC[RING_NEG_NEG]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN SET_TAC[]];
    REWRITE_TAC[igusa_function_field_x1c] THEN
    MP_TAC(ISPECL
     [`x1_function_field_c (kf:C ring) M`; `laurent_field (kf:C ring)`; tI;
      `p - 1`;
      `ring_pow (laurent_field kf) (hasse_root_fn (kf:C ring) pf) (p - 1)`;
      `hasse_root_fn (kf:C ring) pf`] RADICAL_DEGREE_OF_NOT_POWER) THEN
    REWRITE_TAC[IMAGE_I; I_THM; X1_FIELD_OPS] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "n0" MP_TAC THEN ARITH_TAC;
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        MP_TAC(ISPECL
         [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
          `pf:(1->num)->int`; `d:num`; tc]
         HASSE_ROOT_POW_NOT_POWER_ALGCLOSED) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The order of b = a^(p-1) at a zero of j - s, s supersingular, p >= 5, is  *)
(* 1 modulo p - 1: the relation of the orders at the place with the width    *)
(* of j - s and 12 | ord T (after the proof of HASSE_ROOT_POW_ORD of         *)
(* FLT/mg_ig_kummer.ml, which makes this computation at one place).          *)
(* ------------------------------------------------------------------------- *)

let HASSE_ROOT_POW_ORD_AT_ZERO = prove
 (`!p (kf:C ring) M f pf j0 w.
     prime p /\ 5 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     j0 IN ec_ssjset p kf /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     &0 < curve_ord (x1_function_field_c kf M) w
            (ring_sub (laurent_field kf) (modular_jq kf)
                      (laurent_const kf j0))
     ==> ?t. curve_ord (x1_function_field_c kf M) w
               (ring_pow (laurent_field kf) (hasse_root_fn kf pf) (p - 1)) =
             &1 - &(p - 1) * t`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p5 ac ck m0 m5 pm wf js pl pos" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  USE_THEN "wf" (STRIP_ASSUME_TAC o REWRITE_RULE[integral_weight_one_form])
  THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ch" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`] RING_OF_NUM_1728_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nz1728") THEN
  USE_THEN "nz1728" (LABEL_TAC "nz1728'" o GSYM) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jL" o CONJUNCT1) THEN
  SUBGOAL_THEN `(j0:C) IN ring_carrier kf` (LABEL_TAC "j0c") THENL
   [USE_THEN "js" MP_TAC THEN SIMP_TAC[ec_ssjset; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[hasse_root_fn] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `modular_jq (kf:C ring)`; `j0:C`] CURVE_ORD_NONNEG_OF_SUB_CONST_POS) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN(LABEL_TAC "nn") THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`; `j0:C`]
   ORD_SUB_CONST_EQ_JWIDTH_X1) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [USE_THEN "pos" MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jw") THEN
  USE_THEN "pos" MP_TAC THEN USE_THEN "jw" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "jwp") THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `(\m. ring_mul (powser_ring integer_ring {0:num})
            (poly_var integer_ring 0) modular_etaunit
            (\i. if i = 0 then m one else 0)):(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   TWELVE_DVD_ORD_OF_ORD_NONNEG_X1) THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT;
                  INT_SERIES_C_DELTA_OFINT] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                   `pf:(1->num)->int`] X1_FIELD_DIV_DELTA) THEN
    ASM_REWRITE_TAC[INT_SERIES_C_DELTA_OFINT];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` (LABEL_TAC "tw")) THEN
  EXISTS_TAC `t:int` THEN
  SUBGOAL_THEN
   `!b:C. b IN ring_carrier kf
          ==> curve_ord (x1_function_field_c kf M) w
                (ring_sub (laurent_field kf) (modular_jq kf)
                   (laurent_const kf b)) =
              if j0 = b then &(ec_jwidth kf j0) else &0`
  (LABEL_TAC "ob") THENL
   [X_GEN_TAC `b:C` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN USE_THEN "jw" ACCEPT_TAC;
      MP_TAC(ISPECL
       [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
        `laurent_const (kf:C ring)`;
        `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
        `modular_jq (kf:C ring)`; `j0:C`; `b:C`]
       CURVE_ORD_SUB_CONST_OTHER) THEN
      ASM_REWRITE_TAC[X1_FIELD_OPS] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c kf M) w (modular_jq (kf:C ring)) =
    (if j0 = ring_0 kf then &(ec_jwidth kf j0) else &0) /\
    curve_ord (x1_function_field_c kf M) w
      (ring_sub (laurent_field kf) (modular_jq kf)
         (ring_of_num (laurent_field kf) 1728)) =
    (if j0 = ring_of_num kf 1728 then &(ec_jwidth kf j0) else &0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ob" (fun th ->
      MP_TAC(SPEC `ring_0 (kf:C ring)` th) THEN
      MP_TAC(SPEC `ring_of_num (kf:C ring) 1728` th)) THEN
    REWRITE_TAC[RING_0; RING_OF_NUM] THEN
    USE_THEN "ch" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}) /\
    ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728} SUBSET
    ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIFF THEN MATCH_MP_TAC FINITE_EC_SSJSET THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[SUBSET; IN_DIFF; ec_ssjset; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c kf M) w
      (ring_product (laurent_field kf)
         (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728})
         (\b. ring_sub (laurent_field kf) (modular_jq kf)
                (laurent_const kf b))) =
    if j0 IN ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728}
    then &(ec_jwidth kf j0) else &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
      `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `modular_jq (kf:C ring)`; `j0:C`] CURVE_ORD_PRODUCT_SUB_CONST) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `M:num`;
      `ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}`;
      `\b. ring_sub (laurent_field kf) (modular_jq (kf:C ring))
             (laurent_const kf b)`] X1_FIELD_RING_PRODUCT) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `a:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`kf:C ring`; `M:num`; `a:C`] X1_FIELD_SUB_CONST) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   IGUSA_ORDER_RELATION_X1) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `j0:C = ring_0 kf` THENL
   [REMOVE_THEN "js" MP_TAC THEN ASM_SIMP_TAC[EC_SSJSET_ZERO] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[ec_jwidth; IN_DIFF; IN_INSERT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j0:C = ring_of_num kf 1728` THENL
   [REMOVE_THEN "js" MP_TAC THEN ASM_SIMP_TAC[EC_SSJSET_1728] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[ec_jwidth; IN_DIFF; IN_INSERT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[ec_jwidth; IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 3: at a zero v of j the order of j is 6 and the order of   *)
(* b = a^2 is odd. There j = b^6 T with T = x^12 / Delta and 12 | ord T; in  *)
(* the Galois model the order of j at a place over v divides 6 and is e      *)
(* times the order at v (after the proof of HASSE_ROOT_NOT_IN_X1_CHAR_THREE  *)
(* of FLT/mg_ig_kummer.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let HASSE_ROOT_SQ_ORD_AT_ZERO_CHAR_THREE =
  let tv = `v:(((1->num)->C)#((1->num)->C)->bool)->bool`
  and tkl = `kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring`
  and tio = `io:(((1->num)->C)#((1->num)->C)->bool)->
                (((1->num)->C)#((1->num)->C)->bool)#num`
  and tw = `w:((((1->num)->C)#((1->num)->C)->bool)#num)->bool`
  and tx = `x:((1->num)->C)#((1->num)->C)->bool` in
  prove
 (`!(kf:C ring) M f pf v.
     algebraically_closed_field kf /\ ring_char kf = 3 /\
     ~(M = 0) /\ 5 <= M /\ ~(3 divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) v /\
     &0 < curve_ord (x1_function_field_c kf M) v (modular_jq kf)
     ==> curve_ord (x1_function_field_c kf M) v (modular_jq kf) = &6 /\
         ?t. curve_ord (x1_function_field_c kf M) v
               (ring_pow (laurent_field kf) (hasse_root_fn kf pf) 2) =
             &1 - &2 * t`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ck m0 m5 pm wf pv posv" THEN
  REWRITE_TAC[hasse_root_fn] THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  USE_THEN "wf" (STRIP_ASSUME_TAC o REWRITE_RULE[integral_weight_one_form])
  THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ch" o CONJUNCT1) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jL" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`]
    KUMMER_GENERATOR_TWO_HASSE_ROOT_CHAR_THREE) THEN
  ASM_REWRITE_TAC[is_kummer_generator; hasse_root_fn] THEN
  INTRO_TAC "n0 aL a0 bK" THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] X1_FIELD_DIV_DELTA) THEN
  ASM_REWRITE_TAC[INT_SERIES_C_DELTA_OFINT] THEN
  DISCH_THEN(LABEL_TAC "tK") THEN
  ABBREV_TAC `x = int_series_c (kf:C ring) pf` THEN
  SUBGOAL_THEN
   `(x:((1->num)->C)#((1->num)->C)->bool) IN ring_carrier(laurent_field kf)`
  (LABEL_TAC "xc") THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC
   `dlt = laurent_ofint (kf:C ring)
           (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit)` THEN
  SUBGOAL_THEN
   `(dlt:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier(laurent_field kf) /\ ~(dlt = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dlt" THEN
    ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LAURENT_OFINT_DELTA_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field kf)
      (ring_inv (laurent_field kf)
         (x:((1->num)->C)#((1->num)->C)->bool)) 12 =
    ring_pow (laurent_field kf)
      (ring_pow (laurent_field kf) (ring_inv (laurent_field kf) x) 2) 6`
  (LABEL_TAC "p12") THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; tx] MODULAR_JQ_CHAR_THREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jat" o SYM) THEN
  SUBGOAL_THEN
   `?t. curve_ord (x1_function_field_c (kf:C ring) M) v
          (ring_div (laurent_field kf)
             (ring_pow (laurent_field kf) x 12) dlt) = &12 * t`
  (X_CHOOSE_THEN `t:int` (LABEL_TAC "tw")) THENL
   [REWRITE_TAC[GSYM int_divides] THEN
    MP_TAC(ISPECL
     [`3`; `kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
      `(\m. ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit
              (\i. if i = 0 then m one else 0)):(1->num)->int`;
      tv] TWELVE_DVD_ORD_OF_ORD_NONNEG_X1) THEN
    ASM_REWRITE_TAC[PRIME_3; IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT;
                    INT_SERIES_C_DELTA_OFINT] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "posv" MP_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `ob = curve_ord (x1_function_field_c (kf:C ring) M) v
           (ring_pow (laurent_field kf) (ring_inv (laurent_field kf) x) 2)`
  THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c kf M) v (modular_jq (kf:C ring)) =
    &6 * (ob + &2 * t)`
  (LABEL_TAC "oj") THENL
   [MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`; tv;
      `ring_pow (laurent_field kf)
         (ring_pow (laurent_field kf)
           (ring_inv (laurent_field kf)
              (x:((1->num)->C)#((1->num)->C)->bool)) 2) 6`;
      `ring_div (laurent_field kf)
         (ring_pow (laurent_field kf)
            (x:((1->num)->C)#((1->num)->C)->bool) 12) dlt`]
     CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`; tv;
      `ring_pow (laurent_field kf)
         (ring_inv (laurent_field kf)
            (x:((1->num)->C)#((1->num)->C)->bool)) 2`; `6`]
     CURVE_ORD_POW) THEN
    MP_TAC(ISPECL
     [`x1_function_field_c (kf:C ring) M`;
      `ring_pow (laurent_field kf)
         (ring_inv (laurent_field kf)
            (x:((1->num)->C)#((1->num)->C)->bool)) 2`; `6`] RING_POW) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[FIELD_POW_EQ_0; FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_POW;
                   RING_INV];
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < ob + &2 * t` (LABEL_TAC "pos6") THENL
   [REMOVE_THEN "posv" MP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{1}`; `kf:C ring`]
    EXISTS_GALOIS_ORD_DVD_SIX_QEXP_FIELD_GAMMAH_OF_CHAR_THREE) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL;
                  GSYM x1_function_field_c] THEN
  DISCH_THEN(X_CHOOSE_THEN tkl (X_CHOOSE_THEN tio (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["fkl",0; "ioh",1; "fin2",2; "gal",3; "six",4]))) THEN
  SUBGOAL_THEN
   `field_extension
     (x1_function_field_c (kf:C ring) M,
      kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring)
     (io:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)#num)`
  (LABEL_TAC "eio") THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (kf:C ring,kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring)
     ((io:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)#num) o laurent_const kf)`
  (LABEL_TAC "ekl") THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN
    EXISTS_TAC `x1_function_field_c (kf:C ring) M` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; `(io:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)#num) o
     laurent_const (kf:C ring)`;
    `modular_jq (kf:C ring)`; `(io:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)#num)
     (modular_jq (kf:C ring))`; tio]
   CURVE_GALOIS_EMBEDDING_FACTS) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "fio" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; tio; tv] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tw
   (CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "wv"))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (x1_function_field_c (kf:C ring) M)
        ==> ((io:(((1->num)->C)#((1->num)->C)->bool)->
                 (((1->num)->C)#((1->num)->C)->bool)#num) y IN w <=>
             y IN v)`
  (LABEL_TAC "ywv") THENL
   [USE_THEN "wv" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; tio; tv; tw]
   CURVE_RAMIFICATION_INDEX_POS) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; tio; tv; tw; `modular_jq (kf:C ring)`]
   CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated (x1_function_field_c (kf:C ring) M) v,
          subring_generated
            (kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring) w)
         (io:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->C)#((1->num)->C)->bool)#num)
         {y | y IN w /\ (y = ring_0 kl \/ ~(ring_inv kl y IN w))}` THEN
  DISCH_THEN(LABEL_TAC "ow") THEN DISCH_THEN(LABEL_TAC "epos") THEN
  REMOVE_THEN "six" (MP_TAC o SPEC tw) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
    USE_THEN "pos6" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int` MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
   `&6:int = (e * &6 * y) * z ==> e * (y * z) = &1`)) THEN
  REWRITE_TAC[INT_MUL_EQ_1] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ob + &2 * t = &1:int` ASSUME_TAC THENL
     [MP_TAC th THEN MP_TAC(SPEC `e:num` INT_POS) THEN
      USE_THEN "pos6" MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC]) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    EXISTS_TAC `t:int` THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The order of b = a^(p-1) at a supersingular place is 1 modulo p - 1, for  *)
(* every prime p (nothing to prove for p = 2).                               *)
(* ------------------------------------------------------------------------- *)

let IGUSA_SS_PLACE_ORD = prove
 (`!p (kf:C ring) M f pf w.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\
     w IN igusa_ss_places p kf M
     ==> ?t. curve_ord (x1_function_field_c kf M) w
               (ring_pow (laurent_field kf) (hasse_root_fn kf pf) (p - 1)) =
             &1 - &(p - 1) * t`,
  let tw = `w:(((1->num)->C)#((1->num)->C)->bool)->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm wf ws" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  REMOVE_THEN "ws" MP_TAC THEN ASM_SIMP_TAC[IGUSA_SS_PLACES_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:C` (CONJUNCTS_THEN2 (LABEL_TAC "js")
   (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "pos")))) THEN
  USE_THEN "pp" (STRIP_ASSUME_TAC o MATCH_MP PRIME_TWO_THREE_OR_GE_FIVE)
  THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    EXISTS_TAC
     `&1 - curve_ord (x1_function_field_c (kf:C ring) M) w
             (ring_pow (laurent_field kf) (hasse_root_fn kf pf) 1)` THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `j0 = ring_0 (kf:C ring)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC EC_SSJSET_CHAR3_EQ_0 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EC_SSJSET_POW_QSQ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                   `pf:(1->num)->int`; tw]
      HASSE_ROOT_SQ_ORD_AT_ZERO_CHAR_THREE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REMOVE_THEN "pos" MP_TAC THEN
      MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th)]) THEN
      MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      SIMP_TAC[]];
    MATCH_MP_TAC HASSE_ROOT_POW_ORD_AT_ZERO THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `j0:C`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hurwitz bound: the Igusa field is a radical extension of degree       *)
(* p - 1 of the field of the level M, and at every supersingular place the   *)
(* order of the radicand is prime to p - 1.                                  *)
(* ------------------------------------------------------------------------- *)

let IGUSA_HURWITZ_BOUND = prove
 (`!p (kf:C ring) M f pf.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf)
     ==> (p - 1) * 2 *
         curve_genus (kf,x1_function_field_c kf M) (laurent_const kf) +
         CARD (igusa_ss_places p kf M) * (p - 2) + 2 <=
         2 * curve_genus (kf,igusa_function_field_x1c kf M pf)
                         (laurent_const kf) +
         2 * (p - 1)`,
  let tw = `w:(((1->num)->C)#((1->num)->C)->bool)->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm wf" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_LAURENT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fl ext sub" THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK kext jK jtr fin" THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] KUMMER_GENERATOR_HASSE_ROOT_X1) THEN
  ASM_REWRITE_TAC[is_kummer_generator] THEN INTRO_TAC "n0 aL a0 bK" THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] FINRANK_X1_IGUSA_EQ_SUB_ONE) THEN
  ASM_REWRITE_TAC[IGUSA_FIELD_EQ_ADJOIN] THEN DISCH_THEN(LABEL_TAC "deg") THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`] IGUSA_SS_PLACES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fins" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_field (kf:C ring)`; `laurent_const (kf:C ring)`;
    `modular_jq (kf:C ring)`; `p - 1`; `hasse_root_fn (kf:C ring) pf`;
    `igusa_ss_places p (kf:C ring) M`]
   CURVE_GENUS_RADICAL_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_OF_NUM_PRED_CHAR_NONZERO THEN ASM_REWRITE_TAC[];
      X_GEN_TAC tw THEN DISCH_THEN(LABEL_TAC "ws") THEN CONJ_TAC THENL
       [USE_THEN "ws" MP_TAC THEN SIMP_TAC[igusa_ss_places; IN_ELIM_THM];
        MP_TAC(ISPECL
         [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
          `pf:(1->num)->int`; tw] IGUSA_SS_PLACE_ORD) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC) THEN
        REWRITE_TAC[INT_GCD_ONE_SUB_MUL]]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IGUSA_FIELD_EQ_ADJOIN] THEN
  MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `(2 + m) - 1 = m + 1 /\ (2 + m) - 2 = m`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The level M = N q with q not dividing N.                                  *)
(* ------------------------------------------------------------------------- *)

let LEVEL_DIV_PRIME_FACTS = prove
 (`!M q. ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M)
         ==> M = (M DIV q) * q /\ ~(M DIV q = 0) /\ ~(q divides (M DIV q))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `q = 0` THENL [ASM_REWRITE_TAC[PRIME_0]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC MULT_SYM;
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(q * 0 = 0)` THEN
    REWRITE_TAC[MULT_CLAUSES];
    DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides q * n)` THEN
    REWRITE_TAC[EXP_2] THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The Hurwitz bound for the field of the level M = N q, q prime not         *)
(* dividing N, in characteristic q, against the field of the level N.        *)
(* ------------------------------------------------------------------------- *)

let G6_HUR = prove
 (`!(kf:C ring) M q.
     algebraically_closed_field kf /\ ring_char kf = q /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let gi = curve_genus (kf,x1_function_field_c kf M)
                              (laurent_const kf)
         and gn = curve_genus (kf,x1_function_field_c kf (M DIV q))
                              (laurent_const kf)
         and s = CARD (igusa_ss_places q kf (M DIV q)) in
         (q - 1) * 2 * gn + s * (q - 2) + 2 <= 2 * gi + 2 * (q - 1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ck m0 pq qm q2 n5" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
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
  MATCH_MP_TAC IGUSA_HURWITZ_BOUND THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_ig7_hur_saved_interface;;
type_invention_error := mg_ig7_hur_saved_tie;;
