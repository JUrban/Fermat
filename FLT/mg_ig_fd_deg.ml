(* ========================================================================= *)
(* The field of X_1(N q) over the field of GD = Gamma_1(N) INTER             *)
(* Gamma_0(N q), for a prime q that does not divide N, over a field k with a *)
(* homomorphism from the rationals: the field of X_1(N q) contains the field *)
(* of GD, is finite over it, and its degree over it is at most q - 1         *)
(* (X1X0_DEGREE_LE): the degree of the field of X_1(N q) over k(j) is at     *)
(* most the index of +-Gamma_1(N q), which is at most q - 1 times the index  *)
(* of +-GD, and that index is at most the degree of the field of GD over     *)
(* k(j) (X1X0_INDEX_LE_DEGREE).                                              *)
(* ========================================================================= *)

let mg_ig_fd_deg_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_unr.ml";;

let mg_ig_fd_deg_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let X1X0_INDEX_LE_DEGREE = prove
 (`!(k:B ring) N q.
     field k /\ ring_char k = 0 /\ ~(N = 0) /\ prime q /\ coprime(N,q)
     ==> CARD
         (group_cosets modular_group {x | x IN congruence_subgroup_1 (N * q) \/
                                               mat2_neg x IN
                                                   congruence_subgroup_1
                                                       (N * q)}) <=
         (q - 1) *
         extension_degree
          (subfield_generated
            (qexp_function_field_c k
             (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k
               (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)))
                   I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= N * q` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * q` THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC PRIME_GE_2 THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_EQ_GAMMAH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hu = {d | d < N * q /\ coprime(d,N * q) /\ (d == 1) (mod N)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL [`k:B ring`; `N * q:num`; `hu:num->bool`]
    INDEX_SUP_NEG_GAMMAH_LE_FINRANK_ADJOIN_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{x | x IN congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) \/
          mat2_neg x IN
              congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)}`;
    `{x | x IN congruence_subgroup_1 (N * q) \/
      mat2_neg x IN congruence_subgroup_1 (N * q)}`]
   SL2Z_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
      MP_TAC(ASSUME
       `congruence_subgroup_1 (N * q) SUBSET
           congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)`) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 (N * q)` THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN
        REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
        MP_TAC(SPECL [`N * q:num`; `{1}:num->bool`]
          GAMMAH_SL2Z_ARITHMETIC) THEN
        ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
        SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC LE_MULT2 THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_SUP_NEG_COSETS_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let X1X0_DEGREE_ARITH = prove
 (`!a x r i. ~(a = 0) /\ i <= r * a /\ a * x <= i ==> x <= r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * x <= a * r` MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]]);;

let X1X0_DEGREE_LE = prove
 (`!(k:B ring) (h:real->B) N q.
     field k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\
     prime q /\ coprime(N,q)
     ==> ring_carrier
          (qexp_function_field_c k
           (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)))
               SUBSET
         ring_carrier(qexp_function_field_c k (congruence_subgroup_1 (N * q)))
             /\
         finite_extension
          (qexp_function_field_c k
           (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)),
           qexp_function_field_c k (congruence_subgroup_1 (N * q))) I /\
         extension_degree
          (qexp_function_field_c k
           (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)),
           qexp_function_field_c k (congruence_subgroup_1 (N * q))) I <=
               q - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char (k:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `N:num`; `q:num`] X1X0_INDEX_LE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gd =
      congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)` THEN
      STRIP_TAC THEN
  DISCH_THEN(LABEL_TAC "idx") THEN
  MP_TAC(SPECL [`N * q:num`; `congruence_subgroup_1 (N * q)`]
         GAMMA1_SUPERGROUP_FACTS) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `gd SUBSET group_carrier modular_group /\
      congruence_subgroup_1 (N * q) SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `gd subgroup_of modular_group` THEN
      SIMP_TAC[subgroup_of; SL2Z_GROUP];
      MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:B ring) gd) SUBSET
    ring_carrier(qexp_function_field_c k (congruence_subgroup_1 (N * q)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 (N * q)`; `gd:mat2->bool`]
    FINITE_EXTENSION_QEXP_FIELD_SUBSET) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      LABEL_TAC "nz" (REWRITE_RULE[th]
       (MATCH_MP EXTENSION_DEGREE_EQ_0
         (MATCH_MP FINITE_IMP_FIELD_EXTENSION th))))
   ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 (N * q)`; `gd:mat2->bool`]
    QEXP_FIELD_DEGREE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tw") THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `congruence_subgroup_1 (N * q)`;
    `{x | x IN congruence_subgroup_1 (N * q) \/
      mat2_neg x IN congruence_subgroup_1 (N * q)}`]
   FINRANK_ADJOIN_JQ_LBC_QEXP_FIELD_LE_INDEX) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               SL2Z_SUP_NEG_SUBGROUP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 (N * q)`]
      ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    USE_THEN "tw" (fun tw -> LABEL_TAC "up" (REWRITE_RULE[tw] th))) THEN
  REMOVE_THEN "nz" (fun t1 -> REMOVE_THEN "idx" (fun t2 ->
  REMOVE_THEN "up" (fun t3 -> MP_TAC(end_itlist CONJ [t1; t2; t3])))) THEN
  MATCH_ACCEPT_TAC X1X0_DEGREE_ARITH);;

the_interface := mg_ig_fd_deg_saved_interface;;
type_invention_error := mg_ig_fd_deg_saved_tie;;
