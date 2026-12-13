(* ========================================================================= *)
(* The orders of j - j0 at the places of the field of the level M over an    *)
(* algebraically closed field of characteristic p >= 5: the Hurwitz step.    *)
(*                                                                           *)
(* Let F be the field of the level M >= 5 over k, p not dividing M. If the   *)
(* order of j is divisible by 3 at every zero of j and the order of          *)
(* j - 1728 by 2 at every zero of j - 1728, then at every place w with       *)
(* ord_w (j - j0) >= 1 the order of j - j0 is the width of j0: 3 at 0, 2 at  *)
(* 1728 and 1 elsewhere (ORD_SUB_CONST_EQ_JWIDTH_X1_OF_DIVIDES). It is the   *)
(* instance of CURVE_ZERO_ORDERS_EXACT_OF_COUNTS at F and x = j: F is        *)
(* separable of degree idx = [SL2(Z) : +-Gamma_1(M)] over k(j)               *)
(* (X1_FUNCTION_FIELD_C_FUNCTION_FIELD,                                      *)
(* FINRANK_ADJOIN_X1_EQ_INDEX_OF_ALGCLOSED); idx is three times and twice    *)
(* the numbers n0 and n1 of the double cosets for the powers of ST and of S  *)
(* (SL2Z_INDEX_GAMMA1_PLUS_MINUS_DOUBLE_COSETS); the places over 0, 1728 and *)
(* infinity are at most n0, n1 and c in number                               *)
(* (CARD_FIBRES_JQ_X1_LE_CARD_DOUBLE_COSET_GAMMA1); and                      *)
(* 2 g + n0 + n1 + c = idx + 2 (TWO_MUL_GENUS_X1_CHAR_P).                    *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_ig_x1width_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_floor.ml";;
prioritize_int();; prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1ff.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1base.ml";;
type_invention_error := false;;
needs "FLT/curvehurwitz.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_exactfloor.ml";;
type_invention_error := mg_ig_x1width_saved_tie;;

let mg_ig_x1width_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* A prime p >= 5 does not divide 1728 = 2^6 3^3.                            *)
let PRIME_GE_5_NOT_DIVIDES_1728 = prove
 (`!p. prime p /\ 5 <= p ==> ~(p divides 1728)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBST1_TAC(ARITH_RULE `1728 = 2 EXP 6 * 3 EXP 3`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `2 EXP 6`; `3 EXP 3`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN (fun th ->
    MP_TAC(MATCH_MP PRIME_DIVEXP (CONJ (ASSUME `prime p`) th)))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `5 <= p` THEN ARITH_TAC);;

(* The Hurwitz step at the field of the level M.                             *)
let ORD_SUB_CONST_EQ_JWIDTH_X1_OF_DIVIDES = prove
 (`!p (kf:C ring) M w j0.
     prime p /\ 5 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     modular_jq kf IN ring_carrier(x1_function_field_c kf M) /\
     (!v. curve_place (kf,x1_function_field_c kf M) (laurent_const kf) v /\
          &0 < curve_ord (x1_function_field_c kf M) v (modular_jq kf)
          ==> &3 divides
              curve_ord (x1_function_field_c kf M) v (modular_jq kf)) /\
     (!v. curve_place (kf,x1_function_field_c kf M) (laurent_const kf) v /\
          &0 < curve_ord (x1_function_field_c kf M) v
                 (ring_sub (laurent_field kf) (modular_jq kf)
                           (laurent_const kf (ring_of_num kf 1728)))
          ==> &2 divides
              curve_ord (x1_function_field_c kf M) v
                (ring_sub (laurent_field kf) (modular_jq kf)
                          (laurent_const kf (ring_of_num kf 1728)))) /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     &0 <= curve_ord (x1_function_field_c kf M) w (modular_jq kf) /\
     j0 IN ring_carrier kf /\
     &1 <= curve_ord (x1_function_field_c kf M) w
             (ring_sub (laurent_field kf) (modular_jq kf)
                       (laurent_const kf j0))
     ==> curve_ord (x1_function_field_c kf M) w
           (ring_sub (laurent_field kf) (modular_jq kf)
                     (laurent_const kf j0)) =
         &(ec_jwidth kf j0)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pp p5 ac ch m0 m5 pm jin d0 d1 pl j0n j0c ord" THEN
  USE_THEN "ac" (ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (ISPECL [`p:num`; `kf:C ring`; `M:num`]
     X1_FUNCTION_FIELD_C_FUNCTION_FIELD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
  SUBGOAL_THEN `~(ring_0 kf = ring_of_num (kf:C ring) 1728)`
  (LABEL_TAC "ne") THENL
   [GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MATCH_MP_TAC PRIME_GE_5_NOT_DIVIDES_1728 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "c0" (MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th)) THEN
    LABEL_TAC "cn"
     (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (CONJUNCT1 th))) THEN
  MP_TAC(ISPECL [`laurent_field (kf:C ring)`; `modular_jq (kf:C ring)`]
    RING_SUB_RZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; DISCH_THEN(LABEL_TAC "sz")] THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`]
    FINRANK_ADJOIN_X1_EQ_INDEX_OF_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "deg")] THEN
  MP_TAC(SPEC `M:num` SL2Z_INDEX_GAMMA1_PLUS_MINUS_DOUBLE_COSETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i3") (LABEL_TAC "i2"))] THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`] TWO_MUL_GENUS_X1_CHAR_P) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gen")] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`;
    `ring_0 (kf:C ring)`; `ring_of_num (kf:C ring) 1728`; `3`; `2`;
    `CARD {group_setmul modular_group
             (right_coset modular_group (congruence_subgroup_1 M) x)
             {group_zpow modular_group
              (ring_matrix_mul integer_ring sl2_s sl2_t)
              n | n IN (:int)} |
           x IN group_carrier modular_group}`;
    `CARD {group_setmul modular_group
             (right_coset modular_group (congruence_subgroup_1 M) x)
             {group_zpow modular_group sl2_s n | n IN (:int)} |
           x IN group_carrier modular_group}`;
    `CARD {group_setmul modular_group
             (right_coset modular_group (congruence_subgroup_1 M) x)
             {y | ?n. y = (ring_mat2 (&1) n (&0) (&1):int^2^2) \/
              y = mat2_neg (ring_mat2 (&1) n (&0) (&1):int^2^2)} |
           x IN group_carrier modular_group}`]
   CURVE_ZERO_ORDERS_EXACT_OF_COUNTS) THEN
  REWRITE_TAC[X1_FIELD_OPS] THEN
  USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sz" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[RING_0; RING_OF_NUM] THEN NO_TAC;
      USE_THEN "deg" SUBST1_TAC THEN USE_THEN "i3" (ACCEPT_TAC o SYM);
      USE_THEN "deg" SUBST1_TAC THEN USE_THEN "i2" (ACCEPT_TAC o SYM);
      USE_THEN "deg" SUBST1_TAC THEN USE_THEN "gen" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`s0:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
        `s1:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
        `sinf:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`M:num`; `p:num`; `kf:C ring`;
        `s0:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
        `s1:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
        `sinf:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`]
       CARD_FIBRES_JQ_X1_LE_CARD_DOUBLE_COSET_GAMMA1) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`w:(((1->num)->C)#((1->num)->C)->bool)->bool`; `j0:C`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ord" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ec_jwidth] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;

the_interface := mg_ig_x1width_saved_interface;;
type_invention_error := mg_ig_x1width_saved_tie;;
