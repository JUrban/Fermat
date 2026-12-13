(* ========================================================================= *)
(* Modularity lifting: IHARA'S LEMMA in the forms that the theorems of the   *)
(* tree take as an antecedent.                                               *)
(*                                                                           *)
(* The tree states its rungs on the modules cohcarrier_h1 N H (V,e) (the     *)
(* homomorphisms of Gamma_H(N) into V) and leaves Ihara's lemma open as an   *)
(* antecedent: two classes g, h of level N with i_1 g + i_q h = 0 at the     *)
(* level N q are Eisenstein (T_l0 acts as l0 + 1) at the primes l0 that do   *)
(* not divide N q. This file proves these antecedents, word for word in the  *)
(* texts of those theorems, for coefficient modules WITHOUT ELEMENTS OF      *)
(* ORDER 2 (every module over a ring in which 2 is a unit:                   *)
(* ML_A0_MODULE_NO_TWO_TORSION).                                             *)
(*                                                                           *)
(*  ML_IHARA_KERNEL_PAIR: the pairs of Gamma_0(N), for every prime r not     *)
(*    dividing N and every prime l0 not dividing N r. Its consequent is the  *)
(*    inline antecedent of AUXLEVEL_IS_EIS_OF_I_DEG (auxlevel.ml) and of     *)
(*    COHCARRIER_IS_EIS_OF_LEVEL_PAIR (cohrungp.ml).                         *)
(*  ML_IHARA_CLAUSE_RUNG_AT_P: the clause of COHCARRIER_RUNG_AT_P            *)
(*    (cohrungp.ml: every level M prime to p, every prime l0 not dividing M  *)
(*    p, every module over the ring l on the type of its residue field),     *)
(*    from five hypotheses of that theorem (the residue map onto a field,    *)
(*    prime p, ~(p = 2), p in the kernel).                                   *)
(*  ML_IHARA_CLAUSE_TSIDE: the clause of COHCARRIER_RUNG_AT_P_TSIDE          *)
(*    (cohrungtside.ml), where H and Hp are the full unit groups of the      *)
(*    levels N and N p.                                                      *)
(*  ML_IHARA_CLAUSE_CORNER_RESIDUAL_GEN: the clause of                       *)
(*    COHCARRIER_INJECTIVE_AND_RESIDUAL_CORNER_SUBMODULE_OF_IS_EIS_OF_DVD    *)
(*    (cohcornerresidual.ml: the step from the level N q to N q^2 for every  *)
(*    module without q-torsion on the type of the residue field), at EVERY   *)
(*    prime q not dividing N, over a ring in which 2 is a unit.              *)
(*  ML_IHARA_CLAUSES_THREE_COPY: the two inline antecedents of               *)
(*    THREE_COPY_INJECTIVE_OF_IS_EIS (cohtower.ml).                          *)
(*  ML_IHARA_KERNEL_PAIR_GAMMA_H: the pairs of Gamma_H(N) that are invariant *)
(*    under the diamond operators, for subgroups H, H' whose indices are     *)
(*    units of the coefficient ring. Its consequent is the antecedent of     *)
(*    COHCARRIER_IHARA_MOD_UNIFORMIZER_OF_EISENSTEIN (cohihara.ml), of       *)
(*    COHCARRIER_IHARA_COMB_MOD_UNIFORMIZER_OF_EISENSTEIN (cohihara.ml) and, *)
(*    at H' = cohcarrier_pre_h N p H, of the nine rungs                      *)
(*    COHCARRIER_RUNG_AT_RESIDUE_CHAR_ON_H1 (cohrungh1.ml), .._CORNER        *)
(*    (cohrungcomb.ml), .._HECKE (cohrunghecke.ml), .._ORDINARY              *)
(*    (cohrungjeq.ml), .._PAIRED (cohrungpaired.ml), .._SPLIT                *)
(*    (cohrungsplit.ml), .._FREE (cohrungfree.ml), .._FG (cohrungfg.ml),     *)
(*    .._FULL (cohrungfull.ml).                                              *)
(*                                                                           *)
(* A user of these theorems supplies what their contexts leave open: that    *)
(* V has no element of order 2 and, for the theorems of cohtower.ml,         *)
(* cohcornerresidual.ml and cohihara.ml, that q and l0 are primes with q     *)
(* not dividing N and l0 not dividing N q. For Gamma_H the invariance        *)
(* under the diamond operators cannot be dropped, and the two indices must   *)
(* be units of the ring.                                                     *)
(*                                                                           *)
(* What the file rests on:                                                   *)
(*  IHARA_KERNEL_PAIR_CONGRUENCE (Library/sl2_congruence_property.ml): for   *)
(*    a prime r and N prime to r there is M > 0 prime to r such that two     *)
(*    homomorphisms f1, f2 of Gamma_0(N) into an abelian group without       *)
(*    elements of order 2 with f1(x) f2(D x D^-1) = 1 on Gamma_0(N r), D =   *)
(*    diag(r,1), vanish on Gamma_0(N) INTER Gamma(M): the amalgam structure  *)
(*    of Gamma_0(N)[1/r] and the congruence subgroup property of             *)
(*    SL2(Z[1/r]) up to 2-torsion (Dirichlet's theorem on primes in          *)
(*    arithmetic progressions enters there);                                 *)
(*  ML_IHARA_CONGRUENCE_CLASS_IS_EIS (FLT/ml_a0_hecke.ml): a class of        *)
(*    level N that vanishes on Gamma_0(N) INTER Gamma(M) is Eisenstein at    *)
(*    every prime not dividing N;                                            *)
(*  ML_IHARA_STEP_SQUARE_GEN (FLT/ml_a0_step.ml): the step from the          *)
(*    level N q to N q^2 at every prime q;                                   *)
(*  COHCARRIER_IS_EIS_OF_LEVEL_PAIR (FLT/cohrungp.ml): the passage from      *)
(*    Gamma_0(N) to Gamma_H(N); AUXLEVEL_LEVEL_LE_TOP (auxlevel.ml);         *)
(*    RESIDUE_MAP_UNIT (artinlocal.ml).                                      *)
(*                                                                           *)
(* The proofs are instantiations: a class is a homomorphism of Gamma_0(N),   *)
(* and the relation i_1 g + i_r h = 0 at the level N r reads g(x) h(D x      *)
(* D^-1) = 1 for x in Gamma_0(N r). No new constant. The file pins the       *)
(* numeral priorities after its needs lines and restores the interface at    *)
(* its end.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 8 theorems of this file are kept.    *)

(* ------------------------------------------------------------------------- *)
(* THE ORDER OF THE NEEDS LINES is chosen on purpose. The files loaded first *)
(* (FLT/cohrungp.ml, artinlocal.ml, auxlevel.ml) do not pin their            *)
(* numeral priorities: each is read under the order that the files before it *)
(* leave. So they come first, exactly as in a fresh load of cohrungp.ml, and *)
(* the library file with the complex numbers (100/dirichlet.ml and           *)
(* Multivariate/, through Library/sl2_centrality.ml) comes last: every file  *)
(* of the closure is then read under an order of the priorities under which  *)
(* another load reads it too.                                                *)
(* ------------------------------------------------------------------------- *)

let ml_a0_ihara_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohrungp.ml";;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "FLT/auxlevel.ml";;
type_invention_error := false;;
needs "FLT/ml_a0_hecke.ml";;
type_invention_error := false;;
needs "FLT/ml_a0_step.ml";;
type_invention_error := false;;
needs "Library/sl2_congruence_property.ml";;
type_invention_error := true;;

let ml_a0_ihara_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Ihara's lemma for Gamma_0(N): the kernel pairs of the two degeneracy maps *)
(* from the level N to the level N r are Eisenstein at every prime l0 not    *)
(* dividing N r.                                                             *)
(* ------------------------------------------------------------------------- *)

let ML_IHARA_KERNEL_PAIR = prove
 (`!(ro:R ring) (V:B group) (e:R->B->B) l0 N r.
        prime r /\ ~(r divides N) /\ prime l0 /\ ~(l0 divides N * r) /\
        module ro (V,e) /\
        (!a. a IN group_carrier V /\ group_pow V a 2 = group_id V
             ==> a = group_id V)
        ==> !g h.
              g IN group_carrier(FST(cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N))) (V,e))) /\
              h IN group_carrier(FST(cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N))) (V,e))) /\
              group_mul (FST(cohcarrier_h1 (N * r)
                  (group_carrier(unit_group(integer_mod_ring (N * r))))
                  (V,e)))
               (cohcarrier_i_deg (N * r)
                  (group_carrier(unit_group(integer_mod_ring (N * r)))) 1 g)
               (cohcarrier_i_deg (N * r)
                  (group_carrier(unit_group(integer_mod_ring (N * r)))) r h) =
              group_id (FST(cohcarrier_h1 (N * r)
                  (group_carrier(unit_group(integer_mod_ring (N * r))))
                  (V,e)))
              ==> cohcarrier_is_eis ro N
                    (group_carrier(unit_group(integer_mod_ring N))) (V,e)
                    l0 g /\
                  cohcarrier_is_eis ro N
                    (group_carrier(unit_group(integer_mod_ring N))) (V,e)
                    l0 h`,
  MAP_EVERY X_GEN_TAC
   [`ro:R ring`; `W:B group`; `e:R->B->B`; `l0:num`; `N:num`; `r:num`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f1:int^2^2->B`; `f2:int^2^2->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ coprime(N:num,r) /\ ~((l0:num) divides N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_0];
      ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
      ASM_MESON_TAC[DIVIDES_RMUL]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 N),W) (f1:int^2^2->B) /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 N),W) (f2:int^2^2->B)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `N:num`;
      `group_carrier(unit_group(integer_mod_ring N))`;
      `(W:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FST; COHCARRIER_GAMMA_H_TOP] THEN
    DISCH_THEN(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th; IN_ELIM_THM])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. ring_mat2 a b c d IN congruence_subgroup_0 (N * r)
              ==> group_mul W ((f1:int^2^2->B) (ring_mat2 a b c d))
                              (f2 (ring_mat2 a (b * &r) (c div &r) d)) =
                  group_id W`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `ring_mat2 a b c d:int^2^2` o
      check (fun th -> is_eq(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "cohcarrier_i_deg")) (concl th))) THEN
    REWRITE_TAC[COHCARRIER_H1_OPS; cohcarrier_i_deg; COHCARRIER_GAMMA_H_TOP;
                RESTRICTION; o_THM] THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_MAT2; INT_MUL_RID; INT_DIV_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `N:num`]
    (INST_TYPE [`:B`,`:C`] IHARA_KERNEL_PAIR_CONGRUENCE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL
   [`W:B group`; `f1:int^2^2->B`; `f2:int^2^2->B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC ML_IHARA_CONGRUENCE_CLASS_IS_EIS THEN
  EXISTS_TAC `M:num` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two lemmas on the hypothesis "no element of order 2": it holds for the    *)
(* modules over a ring in which 2 is a unit, and 2 is a unit of a ring with  *)
(* a residue map onto a field in which an odd prime p is zero.               *)
(* ------------------------------------------------------------------------- *)

let ML_A0_MODULE_NO_TWO_TORSION = prove
 (`!(r:R ring) (W:B group) (e:R->B->B).
        module r (W,e) /\ ring_unit r (ring_of_num r 2)
        ==> !a. a IN group_carrier W /\ group_pow W a 2 = group_id W
                ==> a = group_id W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `(W:B group,e:R->B->B)`;
                 `ring_of_num (r:R ring) 2`; `a:B`]
    MODULE_SMUL_UNIT_EQ_ID) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]));;

let ML_A0_RESIDUE_MAP_TWO_UNIT = prove
 (`!(l:B ring) (kf:K ring) (pl:B->K) p.
        residue_map (l,kf) pl /\ field kf /\ prime p /\ ~(p = 2) /\
        pl(ring_of_num l p) = ring_0 kf
        ==> ring_unit l (ring_of_num l 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `kf:K ring`; `pl:B->K`;
                 `ring_of_num (l:B ring) 2`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,kf:K ring) (pl:B->K)` ASSUME_TAC
  THENL
   [ASM_MESON_TAC[residue_map; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th in
    RULE_ASSUM_TAC(REWRITE_RULE[th']) THEN REWRITE_TAC[th']) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_EQ_0]) THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_char (kf:K ring) = 1` MP_TAC THENL
   [ASM_SMT_TAC[prime; PRIME_2; ARITH_RULE `~(2 = 1)`];
    ASM_MESON_TAC[RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The passage to Gamma_H(N): pairs that are invariant under the diamond     *)
(* operators, for subgroups H of the units mod N and H' of the units mod N q *)
(* whose indices are units of the coefficient ring (the hypotheses of        *)
(* COHCARRIER_IS_EIS_OF_LEVEL_PAIR, cohrungp.ml). The conclusion is          *)
(* cohcarrier_is_eis unfolded, as in the texts of cohihara.ml and of the     *)
(* rungs on H1.                                                              *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_a0_ihara_saved_interface;;
type_invention_error := ml_a0_ihara_saved_tie;;
