(* ========================================================================= *)
(* T_l and the diamonds commute. For s in Gamma_0(M) with l M dividing its   *)
(* lower left entry, T_l (cohcarrier_diamond_raw s f) =                      *)
(* cohcarrier_diamond_raw s (T_l f) on H1: s alpha = alpha s' with s' =      *)
(* cohcarrier_conj_lower l s, and the composites of the families of T_l and  *)
(* cohcarrier_diamond_raw s have the same cosets; then the commutation       *)
(* criterion HECKE_FAMILY_T_COMM. Also: the diamonds commute, T_l commutes   *)
(* with the diamond operators for l prime, and so all generators of the      *)
(* Hecke-diamond ring commute, which removes the commutation antecedent of   *)
(* COHCARRIER_HECKE_DIAMOND_RING. The file needs FLT/heckecomm.ml and        *)
(* FLT/heckering.ml.                                                         *)
(*                                                                           *)
(*   COHCARRIER_ALPHA_Z_CONJ_LOWER, COHCARRIER_CONJ_LOWER_SANDWICH and       *)
(*   COHCARRIER_FAMT_FAMD_EXISTS: cohcarrier_conj_lower.                     *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_DIAMOND_RAW_COMM: the main statement.                *)
(*                                                                           *)
(*   COHCARRIER_DIAMOND_RAW_COMM, COHCARRIER_HECKE_T_DIAMOND_COMM and        *)
(*   COHCARRIER_DIAMOND_COMM: the diamond operators.                         *)
(*                                                                           *)
(*   COHCARRIER_HECKE_DIAMOND_GENS_COMMUTE and                               *)
(*   COHCARRIER_HECKE_DIAMOND_RING_GENS: the Hecke-diamond ring.             *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

needs "FLT/heckecomm.ml";;
needs "FLT/heckering.ml";;

(* ------------------------------------------------------------------------- *)
(* The conjugate s' = cohcarrier_conj_lower l s. For l dividing the lower    *)
(* left entry of s, s alpha = alpha s' (COHCARRIER_ALPHA_Z_CONJ_LOWER). For  *)
(* s in Gamma_0(M) with l M dividing that entry and t in Gamma_H(M), s' t    *)
(* s^-1 lies in Gamma_H(M) (COHCARRIER_CONJ_LOWER_SANDWICH: its lower right  *)
(* entry is congruent to that of t mod M). COHCARRIER_FAMT_FAMD_EXISTS: for  *)
(* a coset Y of T_l, iota(s) delta Y = iota(s alpha r(Y)^-1) = iota(alpha h) *)
(* iota(s) with h = s' r(Y)^-1 s^-1, and the covering COHCARRIER_FAMT_COVER  *)
(* for alpha h gives Y2 and e with delta Y2 iota(s) = iota(e) iota(s) delta  *)
(* Y.                                                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ALPHA_Z_CONJ_LOWER = prove
 (`!l s:int^2^2.
        ~(l = 0) /\ &l divides s$2$1
        ==> ring_matrix_mul integer_ring s (cohcarrier_alpha_z l) =
            ring_matrix_mul integer_ring (cohcarrier_alpha_z l)
              (cohcarrier_conj_lower l s)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              COHCARRIER_CONJ_LOWER_MAT2; cohcarrier_alpha_z] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let COHCARRIER_CONJ_LOWER_SANDWICH = prove
 (`!M (H:int->bool) l s t.
        ~(l = 0) /\ s IN congruence_subgroup_0 M /\
        &(l * M) divides s$2$1 /\ t IN cohcarrier_gamma_h M H
        ==> group_mul (special_linear_group integer_ring)
             (cohcarrier_conj_lower l s)
             (group_mul (special_linear_group integer_ring) t
               (group_inv (special_linear_group integer_ring) s)) IN
            cohcarrier_gamma_h M H`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides; GSYM INT_OF_NUM_MUL] o
    check (fun th -> concl th = `&(l * M) divides c:int`)) THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
    IN_COHCARRIER_GAMMA_H_MAT2] THEN
  SUBGOAL_THEN `((&l * &M) * gm) div &l = &M * gm:int`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * (&l * &M) * gm:int = &1` THEN
    UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(&M:int) divides c'` THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN
     `((&M * gm) * (a' * --b + b' * a) + d * (c' * --b + d' * a)) rem &M =
      d' rem &M`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `a * d - b * (&l * &M) * gm:int = &1` THEN
    UNDISCH_TAC `(&M:int) divides c'` THEN CONV_TAC INTEGER_RULE]);;

let COHCARRIER_FAMT_FAMD_EXISTS = prove
 (`!M (H:int->bool) l s Y.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        s IN congruence_subgroup_0 M /\ &(l * M) divides s$2$1 /\
        Y IN cohcarrier_famt_cosets M H l
        ==> ?Y2 e. Y2 IN cohcarrier_famt_cosets M H l /\
                   e IN cohcarrier_gamma_h M H /\
                   group_mul (general_linear_group real_ring)
                     (cohcarrier_famt_delta l Y2) (cohcarrier_iota_q s) =
                   group_mul (general_linear_group real_ring)
                     (cohcarrier_iota_q e)
                     (group_mul (general_linear_group real_ring)
                       (cohcarrier_iota_q s) (cohcarrier_famt_delta l Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@y:int^2^2. y IN Y) IN cohcarrier_gamma_h M H`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (@y:int^2^2. y IN Y) IN group_carrier(special_linear_group integer_ring) /\
    &l divides (s:int^2^2)$2$1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0; subgroup_of; SUBSET];
      ASM_SMT_TAC[subgroup_of; SUBSET];
      UNDISCH_TAC `&(l * M) divides (s:int^2^2)$2$1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`; `s:int^2^2`;
    `group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN Y)`]
    COHCARRIER_CONJ_LOWER_SANDWICH) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; DISCH_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`;
    `group_mul (special_linear_group integer_ring)
      (cohcarrier_conj_lower l s)
      (group_mul (special_linear_group integer_ring)
        (group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN Y))
        (group_inv (special_linear_group integer_ring) s))`]
    COHCARRIER_FAMT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y2:int^2^2->bool` (X_CHOOSE_THEN `e1:int^2^2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`Y2:int^2^2->bool`;
    `group_inv (special_linear_group integer_ring) (e1:int^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_iota_q (e1:int^2^2) IN
    group_carrier(general_linear_group real_ring) /\
    cohcarrier_iota_q s IN group_carrier(general_linear_group real_ring) /\
    cohcarrier_famt_delta l Y2 IN
    group_carrier(general_linear_group real_ring) /\
    cohcarrier_famt_delta l Y IN group_carrier(general_linear_group real_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
      COHCARRIER_FAMT_HECKE_FAMILY) THEN
    ASM_REWRITE_TAC[hecke_family] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
    SUBGOAL_THEN `(e1:int^2^2) IN group_carrier(special_linear_group
      integer_ring)`
    MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group real_ring) (cohcarrier_iota_q s)
     (cohcarrier_famt_delta l Y) =
    group_mul (general_linear_group real_ring) (cohcarrier_iota_q e1)
     (group_mul (general_linear_group real_ring) (cohcarrier_famt_delta l Y2)
       (cohcarrier_iota_q s))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `cohcarrier_iota_q e1`)) (concl th))) THEN
    REWRITE_TAC[cohcarrier_famt_delta; GSYM COHCARRIER_IOTA_Q_MUL;
                COHCARRIER_IOTA_Q_EQ; SPECIAL_LINEAR_GROUP] THEN
    CONV_TAC(LAND_CONV(SIMP_CONV[RING_MATRIX_MUL_ASSOC;
                                 RING_MATRIX_INTEGER_RING])) THEN
    ASM_SIMP_TAC[COHCARRIER_ALPHA_Z_CONJ_LOWER] THEN
    SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `s:int^2^2`] GROUP_MUL_LINV) THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_INTEGER_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `group_mul (general_linear_group real_ring)
      (cohcarrier_iota_q s) (cohcarrier_famt_delta l Y)`)) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_IOTA_Q_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `e1:int^2^2` o MATCH_MP GROUP_HOMOMORPHISM_INV o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* For l nonzero, s in Gamma_0(M) with l M dividing its lower left entry and *)
(* f in H1, T_l (cohcarrier_diamond_raw s f) = cohcarrier_diamond_raw s (T_l *)
(* f): at g in Gamma_H(M) both sides are the iterated operators of the       *)
(* family of T_l and the singleton family of s (COHCARRIER_HECKE_T_EQ_FAMT,  *)
(* COHCARRIER_DIAMOND_RAW_EQ_FAMD), and HECKE_FAMILY_T_COMM applies: iota(s) *)
(* delta k1 = iota(u) iota(s) delta k2 gives delta k1 = iota(s^-1 u s) delta *)
(* k2 (s^-1 u s in Gamma_H(M), COHCARRIER_GAMMA_H_NORMAL), delta k1 iota(s)  *)
(* = iota(u) delta k2 iota(s) gives delta k1 = iota(u) delta k2, and         *)
(* COHCARRIER_FAMT_FAMD_EXISTS.                                              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_DIAMOND_RAW_COMM = prove
 (`!r M (H:int->bool) l s (V:B group) (e:R->B->B) f.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ s IN congruence_subgroup_0 M /\
        &(l * M) divides s$2$1 /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_hecke_t M H l (V,e)
             (cohcarrier_diamond_raw M H s f) =
            cohcarrier_diamond_raw M H s
             (cohcarrier_hecke_t M H l (V,e) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) (f:int^2^2->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h M H ==> (f:int^2^2->B) x IN group_carrier V`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
     FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cohcarrier_hecke_t; cohcarrier_diamond_raw;
                    RESTRICTION]] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h M H
        ==> group_mul (special_linear_group integer_ring) s
             (group_mul (special_linear_group integer_ring) x
               (group_inv (special_linear_group integer_ring) s)) IN
            cohcarrier_gamma_h M H`
  ASSUME_TAC THENL [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l (V,e:R->B->B) f x IN group_carrier V`
  ASSUME_TAC THENL [SIMP_TAC[COHCARRIER_HECKE_T_APPLY; GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (V,e:R->B->B) (cohcarrier_diamond_raw M H s f) g =
    hecke_family_t V (cohcarrier_famt_cosets M H l)
     (cohcarrier_famt_eta M H l)
     (hecke_family_t V {s}
       (\k g. group_mul (special_linear_group integer_ring) k
               (group_mul (special_linear_group integer_ring) g
                 (group_inv (special_linear_group integer_ring) k)))
       (f:int^2^2->B)) g /\
    cohcarrier_diamond_raw M H s (cohcarrier_hecke_t M H l (V,e) f) g =
    hecke_family_t V {s}
     (\k g. group_mul (special_linear_group integer_ring) k
             (group_mul (special_linear_group integer_ring) g
               (group_inv (special_linear_group integer_ring) k)))
     (hecke_family_t V (cohcarrier_famt_cosets M H l)
       (cohcarrier_famt_eta M H l) f) g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[COHCARRIER_HECKE_T_EQ_FAMT; FST] THEN
      REWRITE_TAC[hecke_family_t] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_DIAMOND_RAW_EQ_FAMD o
        lhand o snd) THEN
      ASM_SIMP_TAC[hecke_family_t];
      ASM_SIMP_TAC[COHCARRIER_DIAMOND_RAW_EQ_FAMD] THEN
      REWRITE_TAC[hecke_family_t] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      REWRITE_TAC[IN_SING] THEN X_GEN_TAC `k:int^2^2` THEN
      DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_HECKE_T_EQ_FAMT o
        lhand o snd) THEN
      ASM_SIMP_TAC[hecke_family_t; FST]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool)):(int^2^2)group`;
    `general_linear_group real_ring:(real^2^2)group`; `cohcarrier_iota_q`;
    `V:B group`; `cohcarrier_famt_cosets M (H:int->bool) l`;
    `cohcarrier_famt_delta l`; `cohcarrier_famt_act M (H:int->bool)`;
    `cohcarrier_famt_eta M (H:int->bool) l`; `{s:int^2^2}`;
    `cohcarrier_iota_q`; `\(k:int^2^2) (g:int^2^2). k`;
    `\(k:int^2^2) (g:int^2^2).
       group_mul (special_linear_group integer_ring) k
            (group_mul (special_linear_group integer_ring) g
              (group_inv (special_linear_group integer_ring) k))`]
   HECKE_FAMILY_T_COMM) THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_Q_MONOMORPHISM; COHCARRIER_FAMT_HECKE_FAMILY;
               COHCARRIER_FAMD_HECKE_FAMILY;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; IN_SING] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_iota_q s IN group_carrier(general_linear_group real_ring) /\
    (!x. x IN cohcarrier_gamma_h M H
         ==> cohcarrier_iota_q x IN
             group_carrier(general_linear_group real_ring)) /\
    (!X. X IN cohcarrier_famt_cosets M H l
         ==> cohcarrier_famt_delta l X IN
             group_carrier(general_linear_group real_ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
      UNDISCH_TAC
       `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
      SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
      MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `x:int^2^2` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
      INT_ARITH_TAC;
      MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
        COHCARRIER_FAMT_HECKE_FAMILY) THEN
      ASM_REWRITE_TAC[hecke_family] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_DISTINCT) THEN
  ASM_REWRITE_TAC[hecke_family_distinct] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
    th]) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k1:int^2^2->bool`; `k1':int^2^2`;
                       `k2:int^2^2->bool`; `k2':int^2^2`; `u:int^2^2`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `cohcarrier_famt_delta l`)) (concl th) &&
    is_eq(snd(dest_imp(snd(strip_forall(concl th))))) &&
    not(can (find_term ((=) `cohcarrier_iota_q s`)) (concl th)))) THEN
  EXISTS_TAC
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) s)
     (group_mul (special_linear_group integer_ring) u (s:int^2^2))` THEN
  ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) s)
     (group_mul (special_linear_group integer_ring) u (s:int^2^2)) IN
    cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`;
      `group_inv (special_linear_group integer_ring) (s:int^2^2)`;
      `u:int^2^2`] COHCARRIER_GAMMA_H_NORMAL) THEN
    SIMP_TAC[GROUP_INV_INV; ASSUME
      `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
      REWRITE_TAC[subgroup_of] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
   `(u:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_inv (special_linear_group integer_ring) (s:int^2^2) IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `general_linear_group real_ring:(real^2^2)group`
    GROUP_MUL_LCANCEL_IMP) THEN
  EXISTS_TAC `cohcarrier_iota_q s` THEN
  SUBGOAL_THEN
   `cohcarrier_famt_delta l k1 IN group_carrier(general_linear_group
     real_ring) /\
    cohcarrier_famt_delta l k2 IN group_carrier(general_linear_group
      real_ring) /\
    cohcarrier_iota_q u IN group_carrier(general_linear_group real_ring) /\
    cohcarrier_iota_q
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) s)
       (group_mul (special_linear_group integer_ring) u (s:int^2^2))) IN
    group_carrier(general_linear_group real_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `cohcarrier_iota_q u`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC `x0 = group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) s)
     (group_mul (special_linear_group integer_ring) u (s:int^2^2))` THEN
    SUBGOAL_THEN
   `group_mul (general_linear_group real_ring) (cohcarrier_iota_q s)
      (cohcarrier_iota_q x0) =
    group_mul (general_linear_group real_ring) (cohcarrier_iota_q u)
      (cohcarrier_iota_q s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COHCARRIER_IOTA_Q_MUL; COHCARRIER_IOTA_Q_EQ] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      (ISPEC `integer_ring` (REWRITE_RULE[AND_FORALL_THM]
        SPECIAL_LINEAR_GROUP:thm)))))] THEN
    EXPAND_TAC "x0" THEN
    SIMP_TAC[GROUP_MUL_RINV_CANCEL; GROUP_MUL; ASSUME
      `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
      ASSUME `(u:int^2^2) IN group_carrier(special_linear_group
        integer_ring)`];
    ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
   `group_mul (general_linear_group real_ring)
     (group_mul (general_linear_group real_ring) (cohcarrier_iota_q s)
       (cohcarrier_iota_q x0)) (cohcarrier_famt_delta l k2)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `group_mul (general_linear_group real_ring)
      (cohcarrier_iota_q s) (cohcarrier_iota_q x0)`)) THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`k1:int^2^2->bool`; `k1':int^2^2`;
                         `k2:int^2^2->bool`; `k2':int^2^2`; `u:int^2^2`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `cohcarrier_famt_delta l`)) (concl th) &&
      is_eq(snd(dest_imp(snd(strip_forall(concl th))))) &&
      not(can (find_term ((=) `cohcarrier_iota_q s`)) (concl th)))) THEN
    EXISTS_TAC `u:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `cohcarrier_famt_delta l k1 IN group_carrier(general_linear_group
       real_ring) /\
      cohcarrier_famt_delta l k2 IN group_carrier(general_linear_group
        real_ring) /\
      cohcarrier_iota_q u IN group_carrier(general_linear_group real_ring)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
        MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `general_linear_group real_ring:(real^2^2)group`
      GROUP_MUL_RCANCEL_IMP) THEN
    EXISTS_TAC `cohcarrier_iota_q s` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `cohcarrier_iota_q u`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`; `s:int^2^2`;
      `k:int^2^2->bool`]
      COHCARRIER_FAMT_FAMD_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y2:int^2^2->bool` (X_CHOOSE_THEN `u2:int^2^2`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Y2:int^2^2->bool`; `s:int^2^2`; `u2:int^2^2`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators. COHCARRIER_DIAMOND_RAW_COMM:                       *)
(* cohcarrier_diamond_raw s and cohcarrier_diamond_raw t commute on H1,      *)
(* since cohcarrier_diamond_raw s (cohcarrier_diamond_raw t f) =             *)
(* cohcarrier_diamond_raw (t s) f                                            *)
(* (COHCARRIER_DIAMOND_RAW_MUL) and t s and s t have the same lower right    *)
(* entry mod M (COHCARRIER_GAMMA0_UNITS), so both give cohcarrier_diamond    *)
(* (COHCARRIER_DIAMOND_EQ_RAW). COHCARRIER_EXISTS_GAMMA0_REP_LOWER_DIVIDES:  *)
(* for l prime and d a unit mod M, some s in Gamma_0(M) has lower left entry *)
(* l M and lower right entry d + k M coprime to l M. Hence T_l commutes with *)
(* cohcarrier_diamond M H d (COHCARRIER_HECKE_T_DIAMOND_COMM), and the       *)
(* diamond operators commute (COHCARRIER_DIAMOND_COMM).                      *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_DIAMOND_RAW_COMM = prove
 (`!r M (H:int->bool) s t (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M /\ t IN congruence_subgroup_0 M /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond_raw M H s (cohcarrier_diamond_raw M H t f) =
            cohcarrier_diamond_raw M H t (cohcarrier_diamond_raw M H s f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COHCARRIER_DIAMOND_RAW_MUL] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) s t IN
    congruence_subgroup_0 M /\
    group_mul (special_linear_group integer_ring) t s IN
    congruence_subgroup_0 M /\
    ring_of_int (integer_mod_ring M)
     ((group_mul (special_linear_group integer_ring) t s)$2$2) =
    ring_of_int (integer_mod_ring M)
     ((group_mul (special_linear_group integer_ring) (s:int^2^2) t)$2$2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
             CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`;
    `ring_of_int (integer_mod_ring M)
      ((group_mul (special_linear_group integer_ring) (s:int^2^2) t)$2$2)`;
    `group_mul (special_linear_group integer_ring) (t:int^2^2) s`;
    `f:int^2^2->B`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`;
    `ring_of_int (integer_mod_ring M)
      ((group_mul (special_linear_group integer_ring) (s:int^2^2) t)$2$2)`;
    `group_mul (special_linear_group integer_ring) (s:int^2^2) t`;
    `f:int^2^2->B`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let COHCARRIER_EXISTS_GAMMA0_REP_LOWER_DIVIDES = prove
 (`!M l d.
        ~(M = 0) /\ prime l /\
        d IN group_carrier(unit_group(integer_mod_ring M))
        ==> ?s. s IN congruence_subgroup_0 M /\ &(l * M) divides s$2$1 /\
                ring_of_int (integer_mod_ring M) (s$2$2) = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
  ASM_CASES_TAC `M = 0` THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&l) /\ ~((&l:int) divides &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME; GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k:int. ~((&l:int) divides (d + k * &M))`
    STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(&l:int) divides d` THENL
     [EXISTS_TAC `&1:int` THEN DISCH_TAC THEN
      UNDISCH_TAC `~((&l:int) divides &1)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `coprime(d:int,&M)` THEN
      UNDISCH_TAC `(&l:int) divides d` THEN
      UNDISCH_TAC `(&l:int) divides (d + &1 * &M)` THEN
      CONV_TAC INTEGER_RULE;
      EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a b:int. a * (d + k * &M) - b * (&l * &M) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&l:int`; `d + k * &M:int`] INT_PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(d:int,&M)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 a b (&l * &M) (d + k * &M):int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MOD_RING_OF_INT; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_REM_UNIQUE] THEN
    ASM_REWRITE_TAC[INT_ABS_NUM] THEN CONV_TAC INTEGER_RULE]);;

let COHCARRIER_HECKE_T_DIAMOND_COMM = prove
 (`!r M (H:int->bool) l d (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ prime l /\
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_hecke_t M H l (V,e) (cohcarrier_diamond M H d f) =
            cohcarrier_diamond M H d (cohcarrier_hecke_t M H l (V,e) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `l:num`; `d:int`]
    COHCARRIER_EXISTS_GAMMA0_REP_LOWER_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (V,e) f IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                   `e:R->B->B`] COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `d:int`; `s:int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `d:int`; `s:int^2^2`;
    `cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC COHCARRIER_HECKE_T_DIAMOND_RAW_COMM THEN
  EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let COHCARRIER_DIAMOND_COMM = prove
 (`!r M (H:int->bool) d d' (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        d' IN group_carrier(unit_group(integer_mod_ring M)) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H d (cohcarrier_diamond M H d' f) =
            cohcarrier_diamond M H d' (cohcarrier_diamond M H d f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  MP_TAC(SPECL [`M:num`; `d':int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':int^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(unit_group(integer_mod_ring M))
        ==> cohcarrier_diamond M H c f IN
            group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `c:int`] COHCARRIER_DIAMOND_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `d:int`; `s:int^2^2`; `cohcarrier_diamond M H d'
      f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `d':int`; `s':int^2^2`; `cohcarrier_diamond M H d
      f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `d:int`; `s:int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `d':int`; `s':int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_COMM THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
  ASM_REWRITE_TAC[]);;
