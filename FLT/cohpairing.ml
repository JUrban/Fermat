(* ========================================================================= *)
(* From Q1a to Q1b on the T side: the helpers. From Q1a (a perfect, T_l      *)
(* self-adjoint, degeneracy-adjoint pairing family on the parabolic classes  *)
(* at Gamma_0(M)) the theorem                                                *)
(* COHCARRIER_PERFECT_PAIRING_MAP_I_DEG_OF_PARABOLIC_HOMS, which stands      *)
(* behind the proof of Q1a in FLT/ml_aut_pairing.ml, has the same            *)
(* family on the images IMAGE (i_deg 1) (Par M) at every level H with CARD   *)
(* Hm DIV CARD H a unit of l, with trivial diamonds (Q1b). Helpers: H1       *)
(* injectivity and range of i_deg 1, H2 j_deg d' o i_deg 1 = i_deg 1 o j_deg *)
(* d' under the comap condition, H3 transport of a perfect pairing along a   *)
(* linear bijection, H4 i_deg d o i_deg 1, H5 i_deg 1 and T_l, E1 and E2     *)
(* index facts, and the generic GROUP_HOMOMORPHISM_PREIMAGE_LEFT_COSETS_CARD *)
(* of Library/transfer.ml.                                                   *)
(*                                                                           *)
(* COHCARRIER_INDEX_GAMMA_H_EQ_INDEX_GAMMA0_MUL_INDEX: the index of          *)
(* Gamma_H(M) in SL2(Z) is the index of Gamma_0(M) times the index of H in   *)
(* the units mod M (indices as numbers of left cosets).                      *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

needs "FLT/cohparabolic.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_calculus.ml";;
needs "FLT/cohcarrier_commute.ml";;
needs "FLT/cohcarrier_index.ml";;

let COHCARRIER_UNITS_REM_OF_DIVIDES = prove
 (`!M M' u.
    ~(M = 0) /\ M divides M' /\
    u IN group_carrier(unit_group(integer_mod_ring M'))
    ==> u rem &M IN group_carrier(unit_group(integer_mod_ring M))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM; divides] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`u:int`; `&M:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `coprime(u:int,&M')` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_ACCEPT_TAC(INTEGER_RULE
   `!(a:int) (b:int) (m:int) (k:int).
      coprime(b,m * k) ==> (a == b) (mod m) ==> coprime(a,m)`));;

let COHCARRIER_GAMMA0_GAMMA_H_INDEX = prove
 (`!M (H:int->bool).
    ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
    ==> CARD {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (congruence_subgroup_0 M)) x
                (cohcarrier_gamma_h M H) |x|
              x IN congruence_subgroup_0 M} =
        CARD(group_carrier(unit_group(integer_mod_ring M))) DIV CARD H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring M)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring M)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; UNIT_GROUP; SUBSET; IN_ELIM_THM;
                    INTEGER_MOD_RING_UNIT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `H:int->bool`]
    LAGRANGE_THEOREM_LEFT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (congruence_subgroup_0 M)`;
    `unit_group(integer_mod_ring M)`;
    `\m:int^2^2. ring_of_int (integer_mod_ring M) (m$2$2)`;
    `H:int->bool`] GROUP_HOMOMORPHISM_PREIMAGE_LEFT_COSETS_CARD) THEN
  REWRITE_TAC[COHCARRIER_GAMMA0_UNITS] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
               SIMPLE_IMAGE; FINITE_IMAGE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:int` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `w:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:int^2^2` THEN ASM_SIMP_TAC[GROUP_MUL_LINV] THEN
    ASM_SMT_TAC[subgroup_of];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[cohcarrier_gamma_h]]);;

let COHCARRIER_I_DEG_ONE_INJECTIVE_RANGE_OF_UNIT_INDEX =
  let imfd09_h1b_text =
   `!(r:R ring) M (H:int->bool) (Hm:int->bool) (V:B group) (e:R->B->B) du f.
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      Hm = group_carrier(unit_group(integer_mod_ring M)) /\
      cohcarrier_level_le M M Hm H 1 /\ module r (V,e) /\
      du IN Hm /\ f IN group_carrier(FST(cohcarrier_h1 M Hm (V,e)))
      ==> cohcarrier_diamond M H du (cohcarrier_i_deg M H 1 f) =
          cohcarrier_i_deg M H 1 f` in
  let imf_h1_diamond = prove
   (imfd09_h1b_text,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`M:num`; `du:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `cohcarrier_i_deg M H 1 (f:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 M H (V:B group,(e:R->B->B))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `M:num`; `M:num`;
         `group_carrier(unit_group(integer_mod_ring M))`; `H:int->bool`;
         `1:num`; `V:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `du:int`; `s:int^2^2`;
      `cohcarrier_i_deg M H 1 (f:int^2^2->B)`] COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`M:num`; `M:num`;
      `group_carrier(unit_group(integer_mod_ring M))`; `H:int->bool`;
      `1:num`; `s:int^2^2`; `s:int^2^2`; `f:int^2^2->B`]
      COHCARRIER_I_DEG_DIAMOND_RAW_COMM) THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; ARITH_EQ; INT_DIVIDES_1]
      THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP]) in
  let imfd20_a = REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC in
  let imfd20_b =
    MAP_EVERY X_GEN_TAC [`du:int`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `group_carrier(unit_group(integer_mod_ring M))`;
                   `V:B group`; `e:R->B->B`; `du:int`; `f:int^2^2->B`]
      imf_h1_diamond) THEN
    ASM_REWRITE_TAC[] in
  let imfd20_c =
    MAP_EVERY X_GEN_TAC [`f:int^2^2->B`; `f':int^2^2->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:int^2^2->B.
        g IN group_carrier(FST(cohcarrier_h1 M
               (group_carrier(unit_group(integer_mod_ring M)))
               (V:B group,(e:R->B->B))))
        ==> cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
              M H 1 (V,e) (cohcarrier_i_deg M H 1 g) =
            SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                  (V,e))
             (ring_of_num (r:R ring)
               (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV CARD H))
             g`
    ASSUME_TAC in
  let imfd20_c1 =
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`;
                   `group_carrier(unit_group(integer_mod_ring M))`;
                   `M:num`; `H:int->bool`; `1:num`; `V:B group`;
                   `e:R->B->B`; `g:int^2^2->B`]
      COHCARRIER_J_DEG_I_DEG_SELF) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ; COHCARRIER_CONJ_LOWER_1;
                 IMAGE_I; COHCARRIER_GAMMA_H_TOP;
                 COHCARRIER_GAMMA0_GAMMA_H_INDEX] in
  let imfd20_d1 =
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `f':int^2^2->B` th) THEN
                            MP_TAC(SPEC `f:int^2^2->B` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[] in
  let imfd20_e1 =
    MATCH_MP_TAC GROUP_ISOMORPHISM_MODULE_SMUL_UNIT THEN
    EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[PAIR; MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF] in
  let imfd20_f =
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] in
  let imfd20_d =
    SUBGOAL_THEN
     `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (V:B group,(e:R->B->B)))
       (ring_of_num (r:R ring)
         (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
           CARD(H:int->bool)))
       (f:int^2^2->B) =
      SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (V,e))
       (ring_of_num r
         (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
           CARD(H:int->bool)))
       f'`
    ASSUME_TAC in
  let imfd20_e =
    MP_TAC(ISPECL
     [`FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (V:B group,(e:R->B->B)))`;
      `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (V:B group,(e:R->B->B)))`;
      `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (V:B group,(e:R->B->B)))
       (ring_of_num (r:R ring)
         (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
           CARD(H:int->bool)))`]
     GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    ANTS_TAC in
  prove
   (`!(r:R ring) M (H:int->bool) (Hm:int->bool) (V:B group) (e:R->B->B).
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      Hm = group_carrier(unit_group(integer_mod_ring M)) /\
      cohcarrier_level_le M M Hm H 1 /\
      ring_unit r (ring_of_num r (CARD Hm DIV CARD H)) /\ module r (V,e)
      ==> (!f f'. f IN group_carrier(FST(cohcarrier_h1 M Hm (V,e))) /\
                  f' IN group_carrier(FST(cohcarrier_h1 M Hm (V,e))) /\
                  cohcarrier_i_deg M H 1 f = cohcarrier_i_deg M H 1 f'
                  ==> f = f') /\
          (!du f. du IN Hm /\ f IN group_carrier(FST(cohcarrier_h1 M Hm (V,e)))
                  ==> cohcarrier_diamond M H du (cohcarrier_i_deg M H 1 f) =
                      cohcarrier_i_deg M H 1 f)`,
    imfd20_a THENL [ALL_TAC; imfd20_b] THEN
    imfd20_c THENL [imfd20_c1; ALL_TAC] THEN
    imfd20_d THENL [imfd20_d1; ALL_TAC] THEN
    imfd20_e THENL [imfd20_e1; ALL_TAC] THEN
    imfd20_f);;

let COHCARRIER_I_DEG_ONE_HECKE_T = prove
 (`!(r:R ring) M (H:int->bool) (Hm:int->bool) l (V:B group) (e:R->B->B) f.
    H subgroup_of unit_group(integer_mod_ring M) /\
    Hm = group_carrier(unit_group(integer_mod_ring M)) /\
    cohcarrier_level_le M M Hm H 1 /\ ~(l = 0) /\ (prime l \/ l divides M) /\
    module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 M Hm (V,e)))
    ==> cohcarrier_i_deg M H 1 (cohcarrier_hecke_t M Hm l (V,e) f) =
        cohcarrier_hecke_t M H l (V,e) (cohcarrier_i_deg M H 1 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(Hm:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  ASM_CASES_TAC `(l:num) divides M` THENL
   [MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[COPRIME_1; ARITH_EQ];
    MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[COPRIME_1; ARITH_EQ] THEN
    ASM_MESON_TAC[]]);;
