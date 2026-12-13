(* ========================================================================= *)
(* The level maps. For M | M' and d | M'/M with H' reducing into H           *)
(* (cohcarrier_level_le), cohcarrier_conj_lower d embeds Gamma_H'(M') into   *)
(* Gamma_H(M) as a subgroup of finite index; precomposition gives            *)
(* cohcarrier_i_deg from H1(M,H) to H1(M',H'), and the transfer back from    *)
(* the image gives cohcarrier_j_deg. The file needs FLT/cohcarrier.ml.       *)
(*                                                                           *)
(*   cohcarrier_conj_lower and COHCARRIER_CONJ_LOWER_MUL: the lower          *)
(*   conjugation.                                                            *)
(*                                                                           *)
(*   cohcarrier_level_le and COHCARRIER_LEVEL_LE_CONJ_LOWER_IN: the level    *)
(*   relation.                                                               *)
(*                                                                           *)
(*   COHCARRIER_IOTA_DEG_HOMOMORPHISM, COHCARRIER_IOTA_DEG_INJECTIVE and     *)
(*   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX: the embedding.                  *)
(*                                                                           *)
(*   cohcarrier_i_deg, COHCARRIER_I_DEG_HOMOMORPHISM, cohcarrier_j_deg and   *)
(*   COHCARRIER_J_DEG_HOMOMORPHISM: the level maps.                          *)
(* ========================================================================= *)

needs "FLT/cohcarrier.ml";;

(* ------------------------------------------------------------------------- *)
(* The lower conjugation. cohcarrier_conj_lower d: ring_mat2 a b c e |->     *)
(* ring_mat2 a (b * d) (c div d) e. On Gamma_0(d), for d nonzero, it lands   *)
(* in SL2(Z) (COHCARRIER_CONJ_LOWER_IN_SL2) and is multiplicative            *)
(* (COHCARRIER_CONJ_LOWER_MUL); it undoes cohcarrier_conj_upper d when d     *)
(* divides the upper right entry (COHCARRIER_CONJ_LOWER_CONJ_UPPER), and     *)
(* cohcarrier_conj_upper d undoes it when d divides the lower left entry     *)
(* (COHCARRIER_CONJ_UPPER_CONJ_LOWER).                                       *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_conj_lower = new_definition
 `cohcarrier_conj_lower d (m:int^2^2) =
        ring_mat2 (m$1$1) (m$1$2 * &d) (m$2$1 div &d) (m$2$2)`;;

let COHCARRIER_CONJ_LOWER_MAT2 = prove
 (`!d a b c e.
        cohcarrier_conj_lower d (ring_mat2 a b c e) =
        ring_mat2 a (b * &d) (c div &d) e`,
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT]);;

let COHCARRIER_CONJ_LOWER_IN_SL2 = prove
 (`!d g. ~(d = 0) /\ g IN congruence_subgroup_0 d
         ==> cohcarrier_conj_lower d g IN
             group_carrier(special_linear_group integer_ring)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&d:int) divides c`)) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
  CONV_TAC INT_RING);;

let COHCARRIER_CONJ_LOWER_MUL = prove
 (`!d g h.
        ~(d = 0) /\ g IN congruence_subgroup_0 d /\
        h IN congruence_subgroup_0 d
        ==> cohcarrier_conj_lower d
              (group_mul (special_linear_group integer_ring) g h) =
            group_mul (special_linear_group integer_ring)
              (cohcarrier_conj_lower d g) (cohcarrier_conj_lower d h)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`;
                       `a':int`; `b':int`; `c':int`; `e':int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm':int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&d:int) divides c'`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&d:int) divides c`)) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  SUBGOAL_THEN
   `(&d * gm) * a' + e * (&d * gm') = &d * (gm * a' + e * gm'):int`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_RING);;

let COHCARRIER_CONJ_LOWER_CONJ_UPPER = prove
 (`!d g. ~(d = 0) /\ &d divides g$1$2
         ==> cohcarrier_conj_lower d (cohcarrier_conj_upper d g) = g`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COHCARRIER_CONJ_UPPER_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

let COHCARRIER_CONJ_UPPER_CONJ_LOWER = prove
 (`!d g. ~(d = 0) /\ &d divides g$2$1
         ==> cohcarrier_conj_upper d (cohcarrier_conj_lower d g) = g`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COHCARRIER_CONJ_UPPER_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The level relation. cohcarrier_level_le M M' H H' d: M divides M', d      *)
(* divides M' DIV M, and u rem M lies in H for u in H'. Then M' = M d e for  *)
(* some e (COHCARRIER_LEVEL_LE_EXISTS_EQ), d divides the lower left entry    *)
(* on Gamma_H'(M') (COHCARRIER_LEVEL_LE_DVD_ENTRY), so Gamma_H'(M') lies in  *)
(* Gamma_0(d) (COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET), and for d nonzero        *)
(* cohcarrier_conj_lower d maps Gamma_H'(M') into Gamma_H(M)                 *)
(* (COHCARRIER_LEVEL_LE_CONJ_LOWER_IN).                                      *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_level_le = new_definition
 `cohcarrier_level_le M M' (H:int->bool) (H':int->bool) d <=>
        (M:num) divides M' /\ (d:num) divides (M' DIV M) /\
        (!u. u IN H' ==> u rem &M IN H)`;;

let COHCARRIER_LEVEL_LE_EXISTS_EQ = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d ==> ?e. M' = M * (d * e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_level_le] THEN
  ASM_CASES_TAC `M = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO; MULT_CLAUSES] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:num`) MP_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC o CONJUNCT1) THEN
  MESON_TAC[]);;

let COHCARRIER_LEVEL_LE_DVD_ENTRY = prove
 (`!M M' (H:int->bool) (H':int->bool) d g.
        cohcarrier_level_le M M' H H' d /\ g IN cohcarrier_gamma_h M' H'
        ==> &d divides g$2$1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC o
    MATCH_MP COHCARRIER_LEVEL_LE_EXISTS_EQ) THEN
  REWRITE_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN CONV_TAC INTEGER_RULE);;

let COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d
        ==> cohcarrier_gamma_h M' H' SUBSET congruence_subgroup_0 d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`M':num`; `H':int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    REWRITE_TAC[SUBSET; congruence_subgroup_0; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_ENTRY]]);;

let COHCARRIER_LEVEL_LE_CONJ_LOWER_IN = prove
 (`!M M' (H:int->bool) (H':int->bool) d g.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        g IN cohcarrier_gamma_h M' H'
        ==> cohcarrier_conj_lower d g IN cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
              REWRITE_RULE[cohcarrier_level_le]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
                MATCH_MP COHCARRIER_LEVEL_LE_EXISTS_EQ) THEN
  DISCH_TAC THEN SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `x:int`] THEN STRIP_TAC THEN
  UNDISCH_TAC `&(M * d * e) divides (c:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&M * &d * &e) * t = &d * (&M * &e * t):int` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    FIRST_X_ASSUM(MP_TAC o SPEC `x rem &(M * d * e)`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC; INT_REM_REM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* For d nonzero, cohcarrier_conj_lower d is a homomorphism from             *)
(* Gamma_H'(M') to Gamma_H(M) (COHCARRIER_IOTA_DEG_HOMOMORPHISM), injective  *)
(* (COHCARRIER_IOTA_DEG_INJECTIVE). Its image contains Gamma_H(M) n Gamma(M' *)
(* d) (COHCARRIER_IOTA_DEG_RANGE_PRINCIPAL), so for M' nonzero it is a       *)
(* subgroup of finite index in Gamma_H(M)                                    *)
(* (COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX), by                              *)
(* FINITE_LEFT_COSETS_SUBGROUP_MONO: a subgroup containing one of finite     *)
(* index has finite index.                                                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_IOTA_DEG_HOMOMORPHISM = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M')
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M' H'),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H))
             (cohcarrier_conj_lower d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_LEVEL_LE_CONJ_LOWER_IN];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_MUL THEN
    ASM_MESON_TAC[COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET; SUBSET]]);;

let COHCARRIER_IOTA_DEG_INJECTIVE = prove
 (`!d g h. ~(d = 0) /\ g IN congruence_subgroup_0 d /\
           h IN congruence_subgroup_0 d /\
           cohcarrier_conj_lower d g = cohcarrier_conj_lower d h
           ==> g = h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `g:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
  MP_TAC(SPECL [`d:num`; `h:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[congruence_subgroup_0; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let COHCARRIER_IOTA_DEG_RANGE_PRINCIPAL = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H' subgroup_of unit_group(integer_mod_ring M')
        ==> cohcarrier_gamma_h M H INTER
            principal_congruence_subgroup (M' * d) SUBSET
            IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_INTER; IN_IMAGE;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_COHCARRIER_GAMMA_H_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `x:int`] THEN STRIP_TAC THEN
  EXISTS_TAC `cohcarrier_conj_upper d (ring_mat2 a b c x)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_UPPER THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    UNDISCH_TAC `&(M' * d) divides (b:int)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_CONJ_UPPER_MAT2; IN_COHCARRIER_GAMMA_H_MAT2] THEN
  UNDISCH_TAC `&(M' * d) divides (b:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&M' * &d) * beta = &d * (&M' * beta):int` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `&(M' * d) divides (c:int)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN `x rem &M' = group_id(unit_group(integer_mod_ring M'))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ] THEN
      UNDISCH_TAC `(x:int == &1) (mod &(M' * d))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
      ASM_MESON_TAC[subgroup_of]]]);;

let FINITE_LEFT_COSETS_SUBGROUP_MONO = prove
 (`!G h k:A->bool.
        h subgroup_of G /\ k subgroup_of G /\ h SUBSET k /\
        FINITE {left_coset G x h |x| x IN group_carrier G}
        ==> FINITE {left_coset G x k |x| x IN group_carrier G}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `h:A->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN
  ASM_REWRITE_TAC[GSYM group_cosets]);;

let COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M')
        ==> IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H) /\
            FINITE
             {left_coset
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) x
                (IMAGE (cohcarrier_conj_lower d)
                       (cohcarrier_gamma_h M' H')) |x|
              x IN cohcarrier_gamma_h M H}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M' (H':int->bool))`;
      `subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`;
      `cohcarrier_conj_lower d`] SUBGROUP_GROUP_IMAGE) THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_HOMOMORPHISM; group_image;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M (H:int->bool) INTER
     principal_congruence_subgroup (M' * d)`;
    `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' (H':int->bool))`]
   FINITE_LEFT_COSETS_SUBGROUP_MONO) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               COHCARRIER_IOTA_DEG_RANGE_PRINCIPAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; PRINCIPAL_CONGRUENCE_SUBGROUP;
                 NORMAL_SUBGROUP_IMP_SUBGROUP];
    REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; PRINCIPAL_CONGRUENCE_SUBGROUP;
                 NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
    EXISTS_TAC `principal_congruence_subgroup (M' * d)` THEN
    ASM_SIMP_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP;
                 SUBSET_REFL; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT;
                 MULT_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* cohcarrier_i_deg M' H' d: f |-> f o cohcarrier_conj_lower d on            *)
(* Gamma_H'(M'), a module homomorphism from H1(M,H) to H1(M',H')             *)
(* (COHCARRIER_I_DEG_HOMOMORPHISM) by COHCARRIER_H1_PRECOMPOSE.              *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_i_deg = new_definition
 `cohcarrier_i_deg M' (H':int->bool) d (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M' H') (f o cohcarrier_conj_lower d)`;;

let COHCARRIER_I_DEG_HOMOMORPHISM = prove
 (`!r M M' (H:int->bool) (H':int->bool) d (V:B group) (e:R->B->B).
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e)
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M' H' (V,e))
             (cohcarrier_i_deg M' H' d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg M' H' d =
    (\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h M' H')
       (f o cohcarrier_conj_lower d))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; cohcarrier_i_deg]; ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_H1_PRECOMPOSE THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* On the image of the embedding cohcarrier_conj_lower d,                    *)
(* cohcarrier_conj_upper d is its inverse, a homomorphism onto Gamma_H'(M')  *)
(* (COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM). cohcarrier_j_deg M H M' H' d A *)
(* f: g |-> the sum over the left cosets X of the image in Gamma_H(M) of     *)
(* f(cohcarrier_conj_upper d (t(g,X))) (COHCARRIER_J_DEG_APPLY), with t      *)
(* given by group_transfer_element, the transfer of f o                      *)
(* cohcarrier_conj_upper d. For M' and d nonzero the cosets are finitely     *)
(* many and cohcarrier_conj_upper d (t(g,X)) lies in Gamma_H'(M')            *)
(* (COHCARRIER_J_DEG_COSETS); so cohcarrier_j_deg maps H1(M',H') to H1(M,H)  *)
(* (COHCARRIER_J_DEG_IN_H1) and is a module homomorphism                     *)
(* (COHCARRIER_J_DEG_HOMOMORPHISM).                                          *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M')
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M' H'))
             (cohcarrier_conj_upper d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M' (H':int->bool))`;
      `subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`;
      `cohcarrier_conj_lower d`] SUBGROUP_GROUP_IMAGE) THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_HOMOMORPHISM; group_image;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h M' H'
        ==> cohcarrier_conj_upper d (cohcarrier_conj_lower d g) = g`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER;
                  COHCARRIER_LEVEL_LE_DVD_ENTRY];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (cohcarrier_conj_lower d g) (cohcarrier_conj_lower d h) =
    cohcarrier_conj_lower d
     (group_mul (special_linear_group integer_ring) g h)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_MUL THEN
    ASM_MESON_TAC[COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`M':num`; `H':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[]);;

let cohcarrier_j_deg = new_definition
 `cohcarrier_j_deg M (H:int->bool) M' (H':int->bool) d
                   (A:B group#(R->B->B)) (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M H)
         (\g. group_sum (FST A)
                {left_coset (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h M H)) x
                   (IMAGE (cohcarrier_conj_lower d)
                          (cohcarrier_gamma_h M' H')) |x|
                 x IN cohcarrier_gamma_h M H}
                (\X. f(cohcarrier_conj_upper d
                        (group_transfer_element
                          (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h M H)) g X))))`;;

let COHCARRIER_J_DEG_APPLY = prove
 (`!M (H:int->bool) M' (H':int->bool) d (A:B group#(R->B->B)) f g.
        g IN cohcarrier_gamma_h M H
        ==> cohcarrier_j_deg M H M' H' d A f g =
            group_sum (FST A)
             {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) x
                (IMAGE (cohcarrier_conj_lower d)
                       (cohcarrier_gamma_h M' H')) |x|
              x IN cohcarrier_gamma_h M H}
             (\X. f(cohcarrier_conj_upper d
                     (group_transfer_element
                       (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h M H)) g X)))`,
  SIMP_TAC[cohcarrier_j_deg; RESTRICTION]);;

let COHCARRIER_J_DEG_COSETS = prove
 (`!M (H:int->bool) M' (H':int->bool) d.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M')
        ==> FINITE
             {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) x
                (IMAGE (cohcarrier_conj_lower d)
                       (cohcarrier_gamma_h M' H')) |x|
              x IN cohcarrier_gamma_h M H} /\
            !g X. g IN cohcarrier_gamma_h M H /\
                  X IN {left_coset (subgroup_generated
                                      (special_linear_group integer_ring)
                                      (cohcarrier_gamma_h M H)) x
                          (IMAGE (cohcarrier_conj_lower d)
                                 (cohcarrier_gamma_h M' H')) |x|
                        x IN cohcarrier_gamma_h M H}
                  ==> cohcarrier_conj_upper d
                       (group_transfer_element
                         (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) g X) IN
                      cohcarrier_gamma_h M' H'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `X:int^2^2->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_transfer_element
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) g X IN
    IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`;
      `IMAGE (cohcarrier_conj_lower d)
             (cohcarrier_gamma_h M' (H':int->bool))`;
      `g:int^2^2`; `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER;
                COHCARRIER_LEVEL_LE_DVD_ENTRY]);;

let COHCARRIER_J_DEG_IN_H1 = prove
 (`!r M (H:int->bool) M' (H':int->bool) d (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
        ==> cohcarrier_j_deg M H M' H' d (V,e) f IN
            group_carrier(FST(cohcarrier_h1 M H (V,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th])) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_j_deg; RESTRICTION_IN_EXTENSIONAL; FST] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' (H':int->bool))`;
    `V:B group`; `e:R->B->B`;
    `(f:int^2^2->B) o cohcarrier_conj_upper d`]
   GROUP_TRANSFER_HOMOMORPHISM_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    SUBGOAL_THEN
     `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
      cohcarrier_gamma_h M (H:int->bool)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
        check (fun th -> can (term_match [] `s subgroup_of
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M (H:int->bool))`) (concl th))) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' (H':int->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; o_THM]]);;

let COHCARRIER_J_DEG_HOMOMORPHISM = prove
 (`!r M (H:int->bool) M' (H':int->bool) d (V:B group) (e:R->B->B).
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e)
        ==> module_homomorphism r
             (cohcarrier_h1 M' H' (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_j_deg M H M' H' d (V,e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`]
    COHCARRIER_J_DEG_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f z. f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e:R->B->B))) /\
          z IN cohcarrier_gamma_h M' H'
          ==> (f:int^2^2->B) z IN group_carrier V`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_SIMP_TAC[FST; IN_ELIM_THM; GROUP_HOMOMORPHISM; SUBSET;
                 FORALL_IN_IMAGE; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC COHCARRIER_J_DEG_IN_H1 THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN
    MAP_EVERY X_GEN_TAC [`f:int^2^2->B`; `f':int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; FST] THEN
      GEN_REWRITE_TAC RAND_CONV [RESTRICTION] THEN
      ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; FST] THEN
      MATCH_MP_TAC GROUP_SUM_ABELIAN_MUL_EQ THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]];
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN
    MAP_EVERY X_GEN_TAC [`a:R`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; FST] THEN
      GEN_REWRITE_TAC RAND_CONV [RESTRICTION] THEN
      ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; FST] THEN
      MATCH_MP_TAC GROUP_SUM_ABELIAN_HOM_EQ THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]]]);;
