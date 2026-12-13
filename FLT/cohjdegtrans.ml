(* ========================================================================= *)
(* Transitivity of the degeneracy maps between the modules                   *)
(* Hom(Gamma_H(M),V) of congruence subgroups.                                *)
(*                                                                           *)
(* cohcarrier_j_deg M H M' H' d sends a homomorphism f on Gamma_H'(M') to    *)
(* the transfer to Gamma_H(M) of f o conj_upper d from the image of          *)
(* Gamma_H'(M') under conj_lower d (g |-> diag(1,d) g diag(1,d)^-1 in the    *)
(* lower left corner). Two compositions with a transfer at one level (the    *)
(* degeneracy map of degree 1 between two unit groups of the same level)     *)
(* are again degeneracy maps:                                                *)
(*                                                                           *)
(*   COHCARRIER_J_DEG_TRANS_LEFT    the transfer at the lower level M after  *)
(*                                  j_deg of degree d;                       *)
(*   COHCARRIER_J_DEG_TRANS_RIGHT   j_deg of degree d after the transfer at  *)
(*                                  the upper level M'.                      *)
(*                                                                           *)
(* Both are the transitivity of the transfer through an intermediate         *)
(* subgroup (COHCARRIER_TRANSFER_TRANSITIVE); for the second the inner       *)
(* transfer is carried along the isomorphism conj_lower d from               *)
(* Gamma_H0'(M') onto its image (GROUP_TRANSFER_COMAP). The case of one      *)
(* level and degree 1 is COHCARRIER_J_DEG_ONE_TRANS.                         *)
(* ========================================================================= *)

needs "FLT/iatwcoinv1.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "Library/transfer.ml";;
needs "FLT/cohcarrier_calculus.ml";;

let cohjdegtrans_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The transfer at the lower level after a degeneracy map.                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_TRANS_LEFT =
  let conj_upper_1 = prove
   (`!m:int^2^2. cohcarrier_conj_upper 1 m = m`,
    GEN_TAC THEN
    MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ]) in
  prove
 (`!(ro:R ring) M M' (H0:int->bool) (H:int->bool) (H':int->bool) d
    (V:B group) (e:R->B->B) f.
     ~(M' = 0) /\ ~(d = 0) /\
     H0 subgroup_of unit_group(integer_mod_ring M) /\
     H subgroup_of unit_group(integer_mod_ring M) /\
     H' subgroup_of unit_group(integer_mod_ring M') /\
     cohcarrier_level_le M M H0 H 1 /\ cohcarrier_level_le M M' H H' d /\
     module ro (V,e) /\
     f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
     ==> cohcarrier_j_deg M H0 M H 1 (V,e)
           (cohcarrier_j_deg M H M' H' d (V,e) f) =
         cohcarrier_j_deg M H0 M' H' d (V,e) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `cohcarrier_level_le 0 M' H (H':int->bool) d` THEN
    ASM_REWRITE_TAC[cohcarrier_level_le; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_level_le M M' H0 (H':int->bool) d` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_level_le]) THEN
    REWRITE_TAC[cohcarrier_level_le] THEN ASM_MESON_TAC[INT_REM_REM];
    ALL_TAC] THEN
  MAP_EVERY (fun (m,a,m',b,dd) ->
    MP_TAC(ISPECL [m; a; m'; b; dd] COHCARRIER_J_DEG_COSETS) THEN
    MP_TAC(ISPECL [m; m'; a; b; dd] COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX))
   [`M:num`,`H0:int->bool`,`M':num`,`H':int->bool`,`d:num`;
    `M:num`,`H0:int->bool`,`M:num`,`H:int->bool`,`1:num`;
    `M:num`,`H:int->bool`,`M':num`,`H':int->bool`,`d:num`] THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; conj_upper_1;
                  IMAGE_I; I_THM] THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`M:num`; `H0:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M H SUBSET cohcarrier_gamma_h M H0 /\
    IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
    cohcarrier_gamma_h M H /\
    IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
    cohcarrier_gamma_h M H0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper d)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' (H':int->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `f IN group_carrier
              (FST(cohcarrier_h1 M' H' (V:B group,e:R->B->B)))` THEN
      MP_TAC(ISPECL [`ro:R ring`; `M':num`; `H':int->bool`;
                     `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM; FST]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H0` THENL
   [ALL_TAC; ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; conj_upper_1; IMAGE_I; FST] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_sum (V:B group)
     {left_coset (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H0)) y (cohcarrier_gamma_h M H) |y|
      y IN cohcarrier_gamma_h M H0}
     (\Y. group_sum V
       {left_coset (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H)) z
          (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')) |z|
        z IN cohcarrier_gamma_h M H}
       (\Z. (f:int^2^2->B) (cohcarrier_conj_upper d (group_transfer_element
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H))
          (group_transfer_element
            (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H0)) g Y) Z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:int^2^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`;
      `(V:B group,e:R->B->B)`; `f:int^2^2->B`;
      `group_transfer_element
         (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M H0)) g Y`] COHCARRIER_J_DEG_APPLY) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FST];
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H0)`;
      `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')`;
      `cohcarrier_gamma_h M H`; `V:B group`;
      `(f:int^2^2->B) o cohcarrier_conj_upper d`; `g:int^2^2`]
      COHCARRIER_TRANSFER_TRANSITIVE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_GENERATED_IDEMPOT; group_transfer; o_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A degeneracy map after the transfer at the upper level.                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_TRANS_RIGHT =
  let conj_upper_1 = prove
   (`!m:int^2^2. cohcarrier_conj_upper 1 m = m`,
    GEN_TAC THEN
    MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ]) in
  prove
 (`!(ro:R ring) M M' (H0:int->bool) (H0':int->bool) (H':int->bool) d
    (V:B group) (e:R->B->B) f.
     ~(M' = 0) /\ ~(d = 0) /\
     H0 subgroup_of unit_group(integer_mod_ring M) /\
     H0' subgroup_of unit_group(integer_mod_ring M') /\
     H' subgroup_of unit_group(integer_mod_ring M') /\
     cohcarrier_level_le M M' H0 H0' d /\ cohcarrier_level_le M' M' H0' H' 1 /\
     module ro (V,e) /\
     f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
     ==> cohcarrier_j_deg M H0 M' H0' d (V,e)
           (cohcarrier_j_deg M' H0' M' H' 1 (V,e) f) =
         cohcarrier_j_deg M H0 M' H' d (V,e) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cohcarrier_level_le M M' H0 (H':int->bool) d` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_level_le]) THEN
    ASM_REWRITE_TAC[cohcarrier_level_le] THEN
    X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `u rem &M' = u` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
      UNDISCH_TAC `H' subgroup_of unit_group(integer_mod_ring M')` THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM; ring_unit] THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (m,a,m',b,dd) ->
    MP_TAC(ISPECL [m; a; m'; b; dd] COHCARRIER_J_DEG_COSETS) THEN
    MP_TAC(ISPECL [m; m'; a; b; dd] COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX))
   [`M:num`,`H0:int->bool`,`M':num`,`H':int->bool`,`d:num`;
    `M:num`,`H0:int->bool`,`M':num`,`H0':int->bool`,`d:num`;
    `M':num`,`H0':int->bool`,`M':num`,`H':int->bool`,`1:num`] THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; conj_upper_1;
                  IMAGE_I; I_THM] THEN
  MP_TAC(ISPECL [`M':num`; `H':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`M':num`; `H0':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`M:num`; `H0:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `L = IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H0')` THEN
  ABBREV_TAC
   `K = IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')` THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M' H' SUBSET cohcarrier_gamma_h M' H0' /\
    (L:int^2^2->bool) SUBSET cohcarrier_gamma_h M H0 /\
    (K:int^2^2->bool) SUBSET cohcarrier_gamma_h M H0 /\
    L subgroup_of special_linear_group integer_ring /\
    K subgroup_of special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(K:int^2^2->bool) SUBSET L` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K"; "L"] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN cohcarrier_gamma_h M' H0'
        ==> cohcarrier_conj_upper d (cohcarrier_conj_lower d z) = z`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER;
                  COHCARRIER_LEVEL_LE_DVD_ENTRY];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring) (K:int^2^2->bool),
      V) ((f:int^2^2->B) o cohcarrier_conj_upper d)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' (H':int->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `H0:int->bool`] THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `f IN group_carrier
              (FST(cohcarrier_h1 M' H' (V:B group,e:R->B->B)))` THEN
      MP_TAC(ISPECL [`ro:R ring`; `M':num`; `H':int->bool`;
                     `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM; FST]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {left_coset (subgroup_generated (special_linear_group integer_ring)
              L) x (K:int^2^2->bool) |x| x IN L}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{left_coset (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M H0)) x (K:int^2^2->bool) |x|
       x IN cohcarrier_gamma_h M H0}` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:int^2^2` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[left_coset; group_setmul; CONJUNCT2 SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M' H0'),
      subgroup_generated (special_linear_group integer_ring)
        (L:int^2^2->bool))
     (cohcarrier_conj_lower d)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M' (H0':int->bool))`;
      `subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H0:int->bool))`;
      `L:int^2^2->bool`; `cohcarrier_conj_lower d`]
      GROUP_HOMOMORPHISM_INTO_SUBGROUP) THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_HOMOMORPHISM;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_GENERATED_IDEMPOT; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(K:int^2^2->bool) subgroup_of
    subgroup_generated (special_linear_group integer_ring) L`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN (L:int^2^2->bool)
        ==> ?z. z IN cohcarrier_gamma_h M' H0' /\
                cohcarrier_conj_lower d z IN
                left_coset (subgroup_generated
                  (special_linear_group integer_ring) L) x K`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?z. z IN cohcarrier_gamma_h M' H0' /\ x = cohcarrier_conj_lower d z`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(x:int^2^2) IN L` THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `z:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN cohcarrier_gamma_h M' H0' /\
         cohcarrier_conj_lower d z IN (K:int^2^2->bool)} =
    cohcarrier_gamma_h M' H'`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `z:int^2^2` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `w:int^2^2` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `z:int^2^2 = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[SUBSET];
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        EXISTS_TAC `z:int^2^2` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H0` THENL
   [ALL_TAC; ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY] THEN REWRITE_TAC[FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H0)`;
    `K:int^2^2->bool`; `L:int^2^2->bool`; `V:B group`;
    `(f:int^2^2->B) o cohcarrier_conj_upper d`; `g:int^2^2`]
    COHCARRIER_TRANSFER_TRANSITIVE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT; group_transfer; o_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?y0. y0 IN cohcarrier_gamma_h M' H0' /\
         group_transfer_element
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H0)) g Y =
         cohcarrier_conj_lower d y0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H0:int->bool))`;
      `L:int^2^2->bool`; `g:int^2^2`; `Y:int^2^2->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      DISCH_THEN(MP_TAC o el 3 o CONJUNCTS)] THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; conj_upper_1; IMAGE_I; FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M' (H0':int->bool))`;
    `subgroup_generated (special_linear_group integer_ring)
      (L:int^2^2->bool)`;
    `V:B group`; `cohcarrier_conj_lower d`; `K:int^2^2->bool`;
    `(f:int^2^2->B) o cohcarrier_conj_upper d`; `y0:int^2^2`]
    GROUP_TRANSFER_COMAP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT; o_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[SUBSET]);;

the_interface := cohjdegtrans_saved_interface;;
