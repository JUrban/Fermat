(* ========================================================================= *)
(* Hecke operators, level maps and diamonds on the carriers                  *)
(* H1 = Hom(Gamma_H(M),A): the identities between two of them that come from *)
(* ONE correspondence. Each operator is the map of a correspondence (k,c), a *)
(* subgroup k of finite index in Gamma_H(M) with a homomorphism c on it      *)
(* (cohcarrier_cores of FLT/cohlower.ml):                                    *)
(*                                                                           *)
(*   T_l            (Gamma_H(M) INTER Gamma^0(l), conj_upper l)              *)
(*   j_deg          (the image K of Gamma_H'(M') under conj_lower d,         *)
(*                   conj_upper d)                                           *)
(*   the lower T_q  (Gamma_H(M) INTER Gamma_0(q M), conj_lower q)            *)
(*   i_deg, the raw diamonds, the Fricke map: (Gamma_H(M), c) with c         *)
(*   conj_lower d, the conjugation by s, the Fricke map W_M of matrices.     *)
(*                                                                           *)
(* By the composition law of FLT/cohcarrier_calculus.ml the composite        *)
(* of the maps of (k1,c1) and (k2,c2) is the map of (k,c), k the preimage of *)
(* k2 in k1 and c = c2 o c1, as soon as c1(k1) meets every coset of k2. An   *)
(* identity "op1 o op2 = op3 o op4" is proved by bringing both sides to one  *)
(* pair (k,c); what is used besides are the matrix lemmas of                 *)
(* FLT/cohcarrier_matrices.ml (c1 meets the cosets; the preimage; the        *)
(* two maps agree on k).                                                     *)
(*                                                                           *)
(*   COHCARRIER_J_DEG_HECKE_T_COMM: T_l commutes with j_deg for l coprime to *)
(*   d or dividing M, and coprime to M' / (M d); its four cases              *)
(*   COHCARRIER_J_DEG_HECKE_T_COMM_FLAT, _OF_DVD_COPRIME, _OF_DVD, _ONE.     *)
(*                                                                           *)
(*   COHCARRIER_J_DEG_DIAMOND_RAW_COMM, COHCARRIER_I_DEG_DIAMOND_RAW_COMM:   *)
(*   the level maps commute with the raw diamonds.                           *)
(*                                                                           *)
(*   COHCARRIER_I_DEG_HECKE_T_COMM_OF_CARD: i_deg commutes with T_l for l    *)
(*   coprime to d when the two upper groups have the same index; the cases   *)
(*   COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME (l prime, not dividing M'),    *)
(*   _OF_DVD (l dividing M), COHCARRIER_HECKE_T_I_DEG_1_COMM_OF_DVD.         *)
(*                                                                           *)
(*   COHCARRIER_I_DEG_COMP, COHCARRIER_DIAMOND_TOP,                          *)
(*   COHCARRIER_J_DEG_COMP_COEFF: the level maps compose; the diamonds are   *)
(*   trivial at the full level; j_deg commutes with a map of coefficients.   *)
(*                                                                           *)
(*   COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW_COPRIME: the lower *)
(*   operator at q nonzero and coprime to N is T_q after a diamond; so on    *)
(*   diamond-invariant classes and at the full level the two agree           *)
(*   (COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT_COPRIME,        *)
(*   COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_COPRIME); the forms at a prime q  *)
(*   not dividing N: COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW,   *)
(*   COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT,                 *)
(*   COHCARRIER_HECKE_SYM_TOP, COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_PRIME.  *)
(*                                                                           *)
(*   COHCARRIER_FRICKE_H1_HECKE_LOWER: the Fricke map carries the lower      *)
(*   operator to T_q.                                                        *)
(*                                                                           *)
(*   COHCARRIER_AL_TRANSFER_SUM_AUT: the transfer and an endomorphism that   *)
(*   pulls the subgroup back to itself.                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

let cohcarrier_commute_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohcarrier_calculus.ml";;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := cohcarrier_commute_saved_tie;;

let cohcarrier_commute_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The level map j_deg and the Hecke operators. For l coprime to d or        *)
(* dividing M, and coprime to M' / (M d), both composites of T_l and j_deg   *)
(* are the map of the correspondence                                         *)
(*   (K INTER Gamma^0(l d), conj_upper l o conj_upper d),                    *)
(* K the image of Gamma_H'(M') under conj_lower d: conj_upper l meets every  *)
(* coset of K and pulls K back to K INTER Gamma^0(l d). The four cases that  *)
(* are used follow.                                                          *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_HECKE_T_COMM = prove
 (`!r M (H:int->bool) M' (H':int->bool) d l (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        ~(l = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        (coprime(l,d) \/ l divides M) /\ coprime(l,M' DIV (M * d)) /\
        f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
        ==> cohcarrier_hecke_t M H l (V,e)
             (cohcarrier_j_deg M H M' H' d (V,e) f) =
            cohcarrier_j_deg M H M' H' d (V,e)
             (cohcarrier_hecke_t M' H' l (V,e) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:num) divides M'` ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_LEVEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper d) /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M' H' INTER cohcarrier_gamma0_upper l),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' (H':int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM] THEN
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
        ==> z IN cohcarrier_gamma_h M H`
  (LABEL_TAC "kg") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[COHCARRIER_LEVEL_LE_CONJ_LOWER_IN];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cohcarrier_cores M H
      (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') INTER
       cohcarrier_gamma0_upper (l * d))
      (cohcarrier_conj_upper l o cohcarrier_conj_upper d)
      (V:B group,e:R->B->B) f` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [COHCARRIER_HECKE_T_CORES] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV)
     [COHCARRIER_J_DEG_CORES] THEN
    MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_GEN THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                 COHCARRIER_CONJ_UPPER_HOMOMORPHISM;
                 COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:int^2^2` THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`;
                    `d:num`; `l:num`; `x:int^2^2`]
        COHCARRIER_CONJ_UPPER_MEETS_IOTA_RANGE_GEN) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN MESON_TAC[];
      MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`;
                    `d:num`; `l:num`; `x:int^2^2`]
        COHCARRIER_CONJ_UPPER_IN_IOTA_RANGE_IFF_MUL) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN
      USE_THEN "kg" (MP_TAC o SPEC `x:int^2^2`) THEN
      MP_TAC(SPEC `x:int^2^2` (REWRITE_RULE[SUBSET]
       (SPECL [`l:num`; `d:num`] COHCARRIER_GAMMA0_UPPER_MUL_SUBSET))) THEN
      CONV_TAC TAUT;
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_ACCEPT_TAC COHCARRIER_CONJ_UPPER_CONJ_UPPER_COMM];
    CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV)
     [COHCARRIER_HECKE_T_CORES] THEN
    MATCH_MP_TAC COHCARRIER_J_DEG_COMPOSE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE; o_THM] THEN
    X_GEN_TAC `x:int^2^2` THEN
    MP_TAC(SPECL [`M':num`; `H':int->bool`; `d:num`; `l:num`; `x:int^2^2`]
      COHCARRIER_IOTA_RANGE_CONJ_UPPER_IN_UPPER_MUL) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN CONV_TAC TAUT]);;

let COHCARRIER_J_DEG_HECKE_T_COMM_FLAT = prove
 (`!r M (H:int->bool) M' (H':int->bool) d l (V:B group) (e:R->B->B) f.
          cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
          H subgroup_of unit_group(integer_mod_ring M) /\
          H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
          prime l /\ coprime(l,d) /\ ~(l divides M') /\
          f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
          ==> cohcarrier_hecke_t M H l (V,e)
               (cohcarrier_j_deg M H M' H' d (V,e) f) =
              cohcarrier_j_deg M H M' H' d (V,e)
               (cohcarrier_hecke_t M' H' l (V,e) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_J_DEG_HECKE_T_COMM THEN
  EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    MATCH_MP COHCARRIER_LEVEL_LE_EXISTS_EQ) THEN
  SUBGOAL_THEN `(M * d * m) DIV (M * d) = m` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC DIV_MULT THEN
    UNDISCH_TAC `~(M * d * m = 0)` THEN SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    UNDISCH_TAC `~(l divides M * d * m)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE]);;

let COHCARRIER_J_DEG_HECKE_T_COMM_OF_DVD_COPRIME = prove
 (`!r M (H:int->bool) M' (H':int->bool) d l (V:B group) (e:R->B->B) f.
          cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\ ~(l = 0)
              /\
          H subgroup_of unit_group(integer_mod_ring M) /\
          H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
          coprime(l,M' DIV (M * d)) /\ l divides M /\
          f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
          ==> cohcarrier_hecke_t M H l (V,e)
               (cohcarrier_j_deg M H M' H' d (V,e) f) =
              cohcarrier_j_deg M H M' H' d (V,e)
               (cohcarrier_hecke_t M' H' l (V,e) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_J_DEG_HECKE_T_COMM THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_J_DEG_HECKE_T_COMM_ONE = prove
 (`!r L (H:int->bool) (H':int->bool) (A:B group#(R->B->B)).
          ~(L = 0) /\ cohcarrier_level_le L L H' H 1 /\
          H subgroup_of unit_group(integer_mod_ring L) /\
          H' subgroup_of unit_group(integer_mod_ring L) /\ module r A
          ==> !l x. prime l /\
                    x IN group_carrier(FST(cohcarrier_h1 L H A))
                    ==> cohcarrier_j_deg L H' L H 1 A
                         (cohcarrier_hecke_t L H l A x) =
                        cohcarrier_hecke_t L H' l A
                         (cohcarrier_j_deg L H' L H 1 A x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_J_DEG_HECKE_T_COMM THEN
  EXISTS_TAC `r:R ring` THEN
  ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES; DIV_REFL; COPRIME_1; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* j_deg and the raw diamonds. For s in Gamma_0(M) INTER Gamma_0(M') put     *)
(* u = conj_lower d s: then s = u c with c in Gamma_H(M), so s and u give    *)
(* one diamond on H1; conjugation by u keeps K, the image of Gamma_H'(M')    *)
(* under conj_lower d, and conj_upper d turns it into conjugation by s. Both *)
(* composites are the map of (K, conjugation by s o conj_upper d).           *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_DIAMOND_RAW_COMM = prove
 (`!r M (H:int->bool) M' (H':int->bool) d (V:B group) (e:R->B->B) s f.
          cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
          H subgroup_of unit_group(integer_mod_ring M) /\
          H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
          s IN congruence_subgroup_0 M /\ s IN congruence_subgroup_0 M' /\
          f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
          ==> cohcarrier_diamond_raw M H s
               (cohcarrier_j_deg M H M' H' d (V,e) f) =
              cohcarrier_j_deg M H M' H' d (V,e)
               (cohcarrier_diamond_raw M' H' s f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`;
                `s:int^2^2`]
    COHCARRIER_CONJ_LOWER_GAMMA0_QUOTIENT_IN_GAMMA_H) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = cohcarrier_conj_lower d s` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (u:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(s:int^2^2) IN congruence_subgroup_0 M`;
      `(u:int^2^2) IN congruence_subgroup_0 M`] THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `M':num`;
                 `H':int->bool`; `d:num`; `V:B group`; `e:R->B->B`;
                 `f:int^2^2->B`] COHCARRIER_J_DEG_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `u:int^2^2`]
    COHCARRIER_DIAMOND_RAW_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `cohcarrier_j_deg M H M' H' d (V:B group,e:R->B->B) f` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_diamond_raw M H s
      (cohcarrier_j_deg M H M' H' d (V:B group,e:R->B->B) f) =
    cohcarrier_diamond_raw M H u (cohcarrier_j_deg M H M' H' d (V,e) f)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`M:num`; `H:int->bool`; `u:int^2^2`;
      `group_mul (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring) u) (s:int^2^2)`;
      `cohcarrier_j_deg M H M' H' d (V:B group,e:R->B->B) f`]
     COHCARRIER_DIAMOND_RAW_MUL) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]
    THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `u:int^2^2`;
                 `cohcarrier_j_deg M H M' H' d (V:B group,e:R->B->B) f`]
    COHCARRIER_DIAMOND_RAW_CORES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `s:int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_RAW_CORES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN cohcarrier_gamma_h M' H'
        ==> cohcarrier_conj_lower d w IN cohcarrier_gamma_h M H /\
            cohcarrier_conj_upper d (cohcarrier_conj_lower d w) = w`
  (LABEL_TAC "kg") THENL
   [ASM_MESON_TAC[COHCARRIER_LEVEL_LE_CONJ_LOWER_IN;
                  COHCARRIER_CONJ_UPPER_CONJ_LOWER;
                  COHCARRIER_LEVEL_LE_DVD_ENTRY];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cohcarrier_cores M H
      (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H'))
      (group_conjugation (special_linear_group integer_ring) s o
       cohcarrier_conj_upper d)
      (V:B group,e:R->B->B) f` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV)
     [COHCARRIER_J_DEG_CORES] THEN
    MATCH_MP_TAC COHCARRIER_CORES_ONTO_COMPOSE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_CONJUGATION_HOMOMORPHISM;
                 COHCARRIER_GAMMA_H_CONJUGATION_ONTO;
                 COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M' (H':int->bool))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
        MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
        MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:int^2^2` THEN
      ASM_CASES_TAC `(x:int^2^2) IN cohcarrier_gamma_h M H` THENL
       [ASM_REWRITE_TAC[group_conjugation] THEN CONV_TAC SYM_CONV THEN
        EXPAND_TAC "u" THEN
        MATCH_MP_TAC COHCARRIER_IOTA_RANGE_CONJUGATE_IFF THEN
        MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN
        ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                      SUBSET];
        ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]];
      REWRITE_TAC[FORALL_IN_IMAGE; o_THM; group_conjugation] THEN
      X_GEN_TAC `w:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      EXPAND_TAC "u" THEN
      MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJUGATE_CONJ_LOWER THEN
      MAP_EVERY EXISTS_TAC
       [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`] THEN
      ASM_REWRITE_TAC[]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_J_DEG_COMPOSE THEN
    EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_WHOLE; o_THM] THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The level map i_deg and the Hecke operators. For l coprime to d the       *)
(* preimage of Gamma_H(M) INTER Gamma^0(l) under conj_lower d is             *)
(* Gamma_H'(M') INTER Gamma^0(l); if the two upper groups have the same      *)
(* index, conj_lower d meets every coset of the first, and both composites   *)
(* of i_deg and T_l are the map of the correspondence                        *)
(*   (Gamma_H'(M') INTER Gamma^0(l), conj_lower d o conj_upper l).           *)
(* The index is l + 1 for a prime l not dividing M' and l for l dividing M.  *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_I_DEG_HECKE_T_COMM_OF_CARD = prove
 (`!r M M' (H:int->bool) (H':int->bool) d l (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\ ~(l = 0) /\
        coprime(l,d) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        module r (V,e) /\
        CARD {left_coset (subgroup_generated (special_linear_group
                            integer_ring) (cohcarrier_gamma_h M' H')) x
                (cohcarrier_gamma_h M' H' INTER cohcarrier_gamma0_upper l)
              |x| x IN cohcarrier_gamma_h M' H'} =
        CARD {left_coset (subgroup_generated (special_linear_group
                            integer_ring) (cohcarrier_gamma_h M H)) x
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)
              |x| x IN cohcarrier_gamma_h M H} /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_i_deg M' H' d (cohcarrier_hecke_t M H l (V,e) f) =
            cohcarrier_hecke_t M' H' l (V,e) (cohcarrier_i_deg M' H' d f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h M' H' /\
        cohcarrier_conj_lower d x IN
        cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l <=>
        x IN cohcarrier_gamma_h M' H' INTER cohcarrier_gamma0_upper l`
  (LABEL_TAC "pre") THENL
   [X_GEN_TAC `x:int^2^2` THEN REWRITE_TAC[IN_INTER] THEN
    ASM_CASES_TAC `(x:int^2^2) IN cohcarrier_gamma_h M' H'` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`;
                  `x:int^2^2`] COHCARRIER_LEVEL_LE_CONJ_LOWER_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_GAMMA0_UPPER THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_HECKE_T_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `M':num`; `H:int->bool`;
                 `H':int->bool`; `d:num`; `V:B group`; `e:R->B->B`;
                 `cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f`]
    COHCARRIER_I_DEG_CORES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `M':num`; `H:int->bool`;
                 `H':int->bool`; `d:num`; `V:B group`; `e:R->B->B`;
                 `f:int^2^2->B`] COHCARRIER_I_DEG_CORES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM] THEN
    MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cohcarrier_cores M' H'
      (cohcarrier_gamma_h M' H' INTER cohcarrier_gamma0_upper l)
      (cohcarrier_conj_lower d o cohcarrier_conj_upper l)
      (V:B group,e:R->B->B) f` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV)
     [COHCARRIER_HECKE_T_CORES] THEN
    MATCH_MP_TAC COHCARRIER_CORES_WHOLE_COMPOSE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_HOMOMORPHISM;
                 COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M' (H':int->bool))`;
        `subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M (H:int->bool))`;
        `cohcarrier_conj_lower d`;
        `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`]
       GROUP_HOMOMORPHISM_MEETS_COSETS) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP;
                   COHCARRIER_IOTA_DEG_HOMOMORPHISM;
                   COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                   COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                   SET_RULE `{z:int^2^2 | z IN s} = s`] THEN
      REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED];
      REWRITE_TAC[IN_INTER; o_THM] THEN X_GEN_TAC `x:int^2^2` THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER_COMM THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[COHCARRIER_GAMMA0_UPPER_DVD;
                    COHCARRIER_LEVEL_LE_DVD_ENTRY]];
    CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [COHCARRIER_HECKE_T_CORES] THEN
    MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_WHOLE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                 COHCARRIER_CONJ_UPPER_HOMOMORPHISM; o_THM]]);;

let COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME = prove
 (`!r M M' (H:int->bool) (H':int->bool) d l (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\ coprime(l,d) /\
        prime l /\ ~(l divides M') /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_i_deg M' H' d (cohcarrier_hecke_t M H l (V,e) f) =
            cohcarrier_hecke_t M' H' l (V,e) (cohcarrier_i_deg M' H' d f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_CARD THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(l = 0) /\ ~((l:num) divides M)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
      REWRITE_TAC[PRIME_0];
      DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides M')` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `cohcarrier_level_le M M' (H:int->bool) H' d` THEN
      SIMP_TAC[cohcarrier_level_le]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M':num`; `H':int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD = prove
 (`!r M M' (H:int->bool) (H':int->bool) d l (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\ ~(l = 0) /\
        coprime(l,d) /\ l divides M /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_i_deg M' H' d (cohcarrier_hecke_t M H l (V,e) f) =
            cohcarrier_hecke_t M' H' l (V,e) (cohcarrier_i_deg M' H' d f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_CARD THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(l:num) divides M'` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `cohcarrier_level_le M M' (H:int->bool) H' d` THEN
    SIMP_TAC[cohcarrier_level_le];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M':num`; `H':int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_DVD) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_DVD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let COHCARRIER_HECKE_T_I_DEG_1_COMM_OF_DVD = prove
 (`!r N q (V:B group) (e:R->B->B) f.
        ~(q = 0) /\ q divides N /\
        cohcarrier_level_le N (N * q)
          (group_carrier(unit_group(integer_mod_ring N)))
          (group_carrier(unit_group(integer_mod_ring (N * q)))) 1 /\
        module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
        ==> cohcarrier_hecke_t (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q)))) q (V,e)
              (cohcarrier_i_deg (N * q)
                 (group_carrier(unit_group(integer_mod_ring (N * q)))) 1 f) =
            cohcarrier_i_deg (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
              (cohcarrier_hecke_t N
                 (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD THEN
  EXISTS_TAC `r:R ring` THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COPRIME_1; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The level maps i_deg compose, as conj_lower of a product is a composite   *)
(* of two. At the full level every diamond is the identity on H1. j_deg      *)
(* commutes with a homomorphism of the coefficients. i_deg commutes with the *)
(* raw diamonds (an identity of functions: no transfer in it).               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_I_DEG_COMP = prove
 (`!M2 M3 (H2:int->bool) (H3:int->bool) d1 d2 (f:int^2^2->B).
        cohcarrier_level_le M2 M3 H2 H3 d2 /\ ~(d2 = 0)
        ==> cohcarrier_i_deg M3 H3 (d1 * d2) f =
            cohcarrier_i_deg M3 H3 d2 (cohcarrier_i_deg M2 H2 d1 f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_i_deg; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M3 H3` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M2:num`; `M3:num`; `H2:int->bool`; `H3:int->bool`;
                 `d2:num`; `g:int^2^2`] COHCARRIER_LEVEL_LE_CONJ_LOWER_IN) THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_COMP]);;

let COHCARRIER_DIAMOND_TOP = prove
 (`!(r:R ring) M (V:B group) (e:R->B->B) (d:int) (f:int^2^2->B).
        ~(M = 0) /\ module r (V,e) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        f IN group_carrier(FST(cohcarrier_h1 M
               (group_carrier(unit_group(integer_mod_ring M))) (V,e)))
        ==> cohcarrier_diamond M
              (group_carrier(unit_group(integer_mod_ring M))) d f = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `V:B group`; `e:R->B->B`; `d:int`; `s:int^2^2`; `f:int^2^2->B`]
   COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `V:B group`; `e:R->B->B`; `s:int^2^2`; `f:int^2^2->B`]
   COHCARRIER_DIAMOND_RAW_TRIVIAL) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP]);;

let COHCARRIER_J_DEG_COMP_COEFF = prove
 (`!M (H:int->bool) M' (H':int->bool) d (V:B group) (e:R->B->B)
     (W:C group) (e':S->C->C) (g:B->C) (psi:int^2^2->B).
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        abelian_group V /\ abelian_group W /\ group_homomorphism(V,W) g /\
        psi IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
        ==> cohcarrier_j_deg M H M' H' d (W,e')
             (RESTRICTION (cohcarrier_gamma_h M' H') (g o psi)) =
            RESTRICTION (cohcarrier_gamma_h M H)
             (g o cohcarrier_j_deg M H M' H' d (V,e) psi)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN cohcarrier_gamma_h M' H'
        ==> (psi:int^2^2->B) y IN group_carrier V`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) o
      REWRITE_RULE[cohcarrier_h1; FST]) THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`]
    COHCARRIER_J_DEG_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g0:int^2^2` THEN
  ASM_CASES_TAC `(g0:int^2^2) IN cohcarrier_gamma_h M H` THENL
   [ALL_TAC; ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; FST] THEN
  W(fun (asl,w) ->
    let k = rand(rator(lhs w)) and v = rand(rand(rhs w)) in
    MP_TAC(ISPECL [`V:B group`; `W:C group`; `g:B->C`; k; v]
      GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[o_THM; RESTRICTION]);;

let COHCARRIER_I_DEG_DIAMOND_RAW_COMM = prove
 (`!M M' (H:int->bool) (H':int->bool) d s' s (f:int^2^2->B).
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        s' IN congruence_subgroup_0 M' /\ &d divides s'$2$1 /\
        s IN congruence_subgroup_0 M /\ s = cohcarrier_conj_lower d s'
        ==> cohcarrier_i_deg M' H' d (cohcarrier_diamond_raw M H s f) =
            cohcarrier_diamond_raw M' H' s' (cohcarrier_i_deg M' H' d f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s':int^2^2) IN congruence_subgroup_0 d /\
    s' IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s':int^2^2) IN congruence_subgroup_0 M'` THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; cohcarrier_i_deg; cohcarrier_diamond_raw;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M' H'` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower d g IN cohcarrier_gamma_h M H /\
    group_mul (special_linear_group integer_ring) s'
      (group_mul (special_linear_group integer_ring) g
        (group_inv (special_linear_group integer_ring) s')) IN
    cohcarrier_gamma_h M' H'`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
      EXISTS_TAC `M':num` THEN EXISTS_TAC `H':int->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN congruence_subgroup_0 d /\
    group_inv (special_linear_group integer_ring) s' IN
    congruence_subgroup_0 d /\
    group_mul (special_linear_group integer_ring) g
      (group_inv (special_linear_group integer_ring) s') IN
    congruence_subgroup_0 d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `d:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:int^2^2) IN congruence_subgroup_0 d` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`;
                     `d:num`] COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_MUL] THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV
   (MATCH_MP COHCARRIER_CONJ_LOWER_HOMOMORPHISM_GAMMA0
     (ASSUME `~(d = 0)`))) THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
           CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `s':int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lower operator and T_q for q nonzero and coprime to N. With           *)
(* q B + N A = 1, gamma = [q B, -A; N, 1] in Gamma_H(N) and                  *)
(* tau = [q, A; -N, B] in Gamma_0(N): x in Gamma_H(N) lies in Gamma_0(q N)   *)
(* exactly when gamma x gamma^-1 lies in Gamma^0(q), and then                *)
(*   conj_lower q x = tau (conj_upper q (gamma x gamma^-1)) tau^-1.          *)
(* So the correspondence of the lower operator is that of T_q after the      *)
(* diamond of tau, pulled back along conjugation by gamma, which is the      *)
(* identity on H1. On diamond-invariant classes the two operators agree,     *)
(* so at the full level. The forms at a prime q not dividing N follow.       *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW_COPRIME = prove
 (`!r N q (H:int->bool) (V:B group) (e:R->B->B).
        ~(q = 0) /\ ~(N = 0) /\ coprime(q,N) /\
        H subgroup_of unit_group(integer_mod_ring N) /\ module r (V,e)
        ==> ?tw. tw IN congruence_subgroup_0 N /\ tw$1$1 = &q /\
                  !f. f IN group_carrier(FST(cohcarrier_h1 N H (V,e)))
                      ==> cohcarrier_hecke_lower N H q (V,e) f =
                          cohcarrier_hecke_t N H q (V,e)
                            (cohcarrier_diamond_raw N H tw f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?A B. &q * B + &N * A = &1:int` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(q:num,N)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `H:int->bool`; `A:int`; `B:int`]
    COHCARRIER_HECKE_LOWER_SYM_MATRICES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g2 = ring_mat2 (&q * B) (--A) (&N) (&1:int)` THEN
  ABBREV_TAC `tw = ring_mat2 (&q) A (-- &N) (B:int)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mat"))) THEN
  EXISTS_TAC `tw:int^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "tw" THEN REWRITE_TAC[RING_MAT2_COMPONENT]; ALL_TAC] THEN
  X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g2:int^2^2) IN congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `tw:int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_RAW_CORES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q),
      subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h N H))
     (group_conjugation (special_linear_group integer_ring) tw o
      cohcarrier_conj_upper q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N (H:int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM;
                 COHCARRIER_GAMMA_H_CONJUGATION_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `N:num`; `H:int->bool`; `N:num`; `H:int->bool`;
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper q`;
    `group_conjugation (special_linear_group integer_ring) (tw:int^2^2) o
     cohcarrier_conj_upper q`;
    `V:B group`; `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_CORES_IN_H1) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q),V)
     ((f:int^2^2->B) o
      (group_conjugation (special_linear_group integer_ring) tw o
       cohcarrier_conj_upper q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N (H:int->bool))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t N H q (V,e)
     (cohcarrier_cores N H (cohcarrier_gamma_h N H)
       (group_conjugation (special_linear_group integer_ring) tw)
       (V:B group,e:R->B->B) f) =
    cohcarrier_cores N H
     (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q)
     (group_conjugation (special_linear_group integer_ring) tw o
      cohcarrier_conj_upper q) (V,e) f`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [COHCARRIER_HECKE_T_CORES] THEN
    MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_WHOLE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                 COHCARRIER_CONJ_UPPER_HOMOMORPHISM; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `N:num`; `H:int->bool`; `V:B group`; `e:R->B->B`;
    `g2:int^2^2`;
    `cohcarrier_cores N H
      (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q)
      (group_conjugation (special_linear_group integer_ring) tw o
       cohcarrier_conj_upper q) (V:B group,e:R->B->B) f`]
   COHCARRIER_DIAMOND_RAW_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `N:num`; `H:int->bool`; `V:B group`; `e:R->B->B`;
    `g2:int^2^2`;
    `cohcarrier_cores N H
      (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q)
      (group_conjugation (special_linear_group integer_ring) tw o
       cohcarrier_conj_upper q) (V:B group,e:R->B->B) f`]
   COHCARRIER_DIAMOND_RAW_CORES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[cohcarrier_hecke_lower] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COHCARRIER_CORES_ONTO_COMPOSE THEN EXISTS_TAC `r:R ring` THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_CONJUGATION_HOMOMORPHISM;
               COHCARRIER_GAMMA_H_CONJUGATION_ONTO;
               COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE] THEN
  CONJ_TAC THEN X_GEN_TAC `x:int^2^2` THENL
   [REWRITE_TAC[IN_INTER] THEN
    ASM_CASES_TAC `(x:int^2^2) IN cohcarrier_gamma_h N H` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "mat" (MP_TAC o SPEC `x:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`N:num`; `H:int->bool`; `g2:int^2^2`; `x:int^2^2`]
      COHCARRIER_GAMMA_H_NORMAL) THEN
    ASM_REWRITE_TAC[group_conjugation] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[IN_INTER; o_THM; group_conjugation] THEN STRIP_TAC THEN
    USE_THEN "mat" (MP_TAC o SPEC `x:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]);;

let COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW = prove
 (`!r N q (H:int->bool) (V:B group) (e:R->B->B).
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N) /\ module r (V,e)
        ==> ?tw. tw IN congruence_subgroup_0 N /\ tw$1$1 = &q /\
                  !f. f IN group_carrier(FST(cohcarrier_h1 N H (V,e)))
                      ==> cohcarrier_hecke_lower N H q (V,e) f =
                          cohcarrier_hecke_t N H q (V,e)
                            (cohcarrier_diamond_raw N H tw f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW_COPRIME
  THEN EXISTS_TAC `r:R ring` THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_IMP_NZ] THEN
  ASM_MESON_TAC[DIVIDES_0]);;

let COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT_COPRIME = prove
 (`!r N q (H:int->bool) (V:B group) (e:R->B->B) f.
        ~(q = 0) /\ ~(N = 0) /\ coprime(q,N) /\
        H subgroup_of unit_group(integer_mod_ring N) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N H (V,e))) /\
        (!s. s IN congruence_subgroup_0 N
             ==> cohcarrier_diamond_raw N H s f = f)
        ==> cohcarrier_hecke_lower N H q (V,e) f =
            cohcarrier_hecke_t N H q (V,e) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`; `V:B group`;
                `e:R->B->B`]
    COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:int^2^2->B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `cohcarrier_hecke_lower N H q (V:B group,e:R->B->B)`))
      (concl th))) THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_COPRIME = prove
 (`!r N q (V:B group) (e:R->B->B) f.
        ~(q = 0) /\ ~(N = 0) /\ coprime(q,N) /\ module r (V,e) /\
        f IN group_carrier
               (FST(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (V,e)))
        ==> cohcarrier_hecke_lower N
              (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f =
            cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT_COPRIME
  THEN EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP]);;

let COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT = prove
 (`!r N q (H:int->bool) (V:B group) (e:R->B->B) f.
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N H (V,e))) /\
        (!s. s IN congruence_subgroup_0 N
             ==> cohcarrier_diamond_raw N H s f = f)
        ==> cohcarrier_hecke_lower N H q (V,e) f =
            cohcarrier_hecke_t N H q (V,e) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`; `V:B group`;
                `e:R->B->B`]
    COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:int^2^2->B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `cohcarrier_hecke_lower N H q (V:B group,e:R->B->B)`))
      (concl th))) THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_HECKE_SYM_TOP = prove
 (`!(r:R ring) M q (V:B group) (e:R->B->B) (f:int^2^2->B).
        prime q /\ ~(q divides M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M
               (group_carrier(unit_group(integer_mod_ring M))) (V,e)))
        ==> cohcarrier_hecke_lower M
              (group_carrier(unit_group(integer_mod_ring M))) q (V,e) f =
            cohcarrier_hecke_t M
              (group_carrier(unit_group(integer_mod_ring M))) q (V,e) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `q:num`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
   COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `V:B group`; `e:R->B->B`; `s:int^2^2`; `f:int^2^2->B`]
   COHCARRIER_DIAMOND_RAW_TRIVIAL) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP]);;

let COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_PRIME = prove
 (`!r N q (V:B group) (e:R->B->B) f.
        prime q /\ ~(q divides N) /\ module r (V,e) /\
        f IN group_carrier
               (FST(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (V,e)))
        ==> cohcarrier_hecke_lower N
              (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f =
            cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_HECKE_LOWER_EQ_HECKE_T_OF_DIAMOND_INVARIANT THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke map f |-> f o W_M on H1 is the map of the correspondence       *)
(* (Gamma_H(M), W_M). W_M carries Gamma_H(M) INTER Gamma^0(q) onto           *)
(* Gamma_H(M) INTER Gamma_0(q M) and conj_upper q to conj_lower q there, so  *)
(* it carries the lower operator to T_q: both composites are the map of      *)
(*   (Gamma_H(M) INTER Gamma^0(q), W_M o conj_upper q).                      *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_FRICKE_H1_CORES = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),V)
             (f o cohcarrier_fricke_mat M) /\
            cohcarrier_fricke_h1 M H f =
            cohcarrier_cores M H (cohcarrier_gamma_h M H)
              (cohcarrier_fricke_mat M) (V,e) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC COHCARRIER_FRICKE_MAT_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`; `cohcarrier_fricke_mat M`;
      `V:B group`; `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_CORES_WHOLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[cohcarrier_fricke_h1; RESTRICTION_EXTENSION; o_THM]]);;

let COHCARRIER_FRICKE_H1_HECKE_LOWER = prove
 (`!r M (H:int->bool) q (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_fricke_h1 M H (cohcarrier_hecke_lower M H q (V,e) f) =
            cohcarrier_hecke_t M H q (V,e) (cohcarrier_fricke_h1 M H f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `q:num`; `V:B group`;
                 `e:R->B->B`] COHCARRIER_HECKE_LOWER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`;
                 `cohcarrier_hecke_lower M H q (V:B group,e:R->B->B) f`]
    COHCARRIER_FRICKE_H1_CORES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_FRICKE_H1_CORES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h M H ==> x IN congruence_subgroup_0 M`
  (LABEL_TAC "g0") THENL
   [MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cohcarrier_cores M H
      (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q)
      (cohcarrier_fricke_mat M o cohcarrier_conj_upper q)
      (V:B group,e:R->B->B) f` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_hecke_lower] THEN
    MATCH_MP_TAC COHCARRIER_CORES_ONTO_COMPOSE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_LOWER_FINITE_INDEX] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC COHCARRIER_FRICKE_MAT_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      EXISTS_TAC `cohcarrier_fricke_mat M y` THEN
      ASM_SIMP_TAC[COHCARRIER_FRICKE_MAT_IN_GAMMA_H;
                   COHCARRIER_FRICKE_MAT_INVOLUTION];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M (H:int->bool))` THEN
      ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM] THEN
      MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:int^2^2` THEN
      MP_TAC(ISPECL [`M:num`; `H:int->bool`; `q:num`]
        COHCARRIER_FRICKE_MAT_IMAGE_UPPER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
      ASM_CASES_TAC `(x:int^2^2) IN cohcarrier_gamma_h M H` THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `x:int^2^2` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `z:int^2^2` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `x:int^2^2 = z` SUBST1_TAC THENL
         [ASM_MESON_TAC[COHCARRIER_FRICKE_MAT_INVOLUTION];
          ASM_REWRITE_TAC[]]];
      REWRITE_TAC[IN_INTER; o_THM] THEN X_GEN_TAC `x:int^2^2` THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC COHCARRIER_FRICKE_MAT_CONJ_UPPER THEN ASM_SIMP_TAC[]];
    CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [COHCARRIER_HECKE_T_CORES] THEN
    MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_WHOLE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                 COHCARRIER_CONJ_UPPER_HOMOMORPHISM; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The transfer and an endomorphism e of G that pulls h back to h: the       *)
(* cosets of h are permuted, and the transfer at e(g) is the transfer of     *)
(* f o e at g.                                                               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_TRANSFER_SUM_AUT = prove
 (`!(G:K group) h (A:B group) (f:K->B) (e:K->K) g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism(subgroup_generated G h,A) f /\
        group_homomorphism(G,G) e /\
        (!x. x IN group_carrier G ==> (e x IN h <=> x IN h)) /\
        g IN group_carrier G
        ==> group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(group_transfer_element G (e g) X)) =
            group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(e(group_transfer_element G g X)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{z | z IN group_carrier G /\ (e:K->K) z IN h} = h`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `G:K group`; `e:K->K`; `h:K->bool`;
                 `A:B group`; `f:K->B`; `g:K`] GROUP_TRANSFER_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MEETS_COSETS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_transfer; o_THM]]);;

the_interface := cohcarrier_commute_saved_interface;;
type_invention_error := cohcarrier_commute_saved_tie;;
