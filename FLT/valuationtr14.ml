(* ========================================================================= *)
(* Valuation subrings under Galois groups: conjugacy of extensions, inertia  *)
(* and wild inertia for DVRs, residue fields and Frobenius lifts for number  *)
(* fields, and invariant rings of finite groups (degree index, integral      *)
(* closure, Reynolds retraction).                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 17 theorems of this file is kept.    *)

type_invention_error := false;;
needs "Library/permutations.ml";;
needs "Library/galois.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/numfield.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/integrality.ml";;
type_invention_error := true;;
needs "FLT/valuation_finite.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/integralextend.ml";;

(* h makes l a field extension of k; v is a valuation subring of             *)
(* l and m the maximal ideal of its valuation ring. The membership of        *)
(* an element of the Galois group in the inertia subgroup, read in the       *)
(* decomposition subgroup, is spelled as three clauses: f is in the Galois   *)
(* group, f preserves v (f x IN v <=> x IN v on l) and f acts trivially      *)
(* modulo m on v. Proof: local l_perm (a permutation of s maps a subset onto *)
(* itself iff it preserves membership).                                      *)
let VALUATION_SUBRING_INERTIA_GROUP_CLAUSES =
  let l_perm = prove
     (`!(f:B->B) s v. f permutes s /\ v SUBSET s
             ==> (IMAGE f v = v <=> !x. x IN s ==> (f x IN v <=> x IN v))`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_SURJECTIVE) THEN
      FIRST_ASSUM(ASSUME_TAC o GEN `x:B` o MATCH_MP PERMUTES_IN_IMAGE) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
          MP_TAC(SPEC `(f:B->B) x` th)) THEN
        ASM_REWRITE_TAC[UNWIND_THM1] THEN MESON_TAC[];
        DISCH_TAC THEN X_GEN_TAC `x:B` THEN
        FIRST_ASSUM(X_CHOOSE_TAC `y:B` o SPEC `x:B`) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[UNWIND_THM1] THEN
        ASM_CASES_TAC `(y:B) IN s` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `~((f:B->B) y IN s)` MP_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(v:B->bool) SUBSET s` THEN
        UNDISCH_TAC `~((y:B) IN s)` THEN SET_TAC[]]) in
    prove
   (`!(h:A->B) k l v m f.
     field_extension(k,l) h /\ valuation_subring l v /\
     maximal_ideal (subring_generated l v) m
     ==> (f IN group_carrier(inertia_group(k,l) h (subring_generated l v) m) <=>
          f IN group_carrier(galois_group(k,l) h) /\
          (!x. x IN ring_carrier l ==> (f x IN v <=> x IN v)) /\
          (!a. a IN v ==> ring_sub l (f a) a IN m))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) subring_of l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `subring_generated l (v:B->bool)`; `m:B->bool`]
           (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; MAXIMAL_IMP_RING_IDEAL;
                   VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[SUBSET_REFL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `IMAGE (f:B->B) m = m <=> IMAGE f v = v` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:B->bool`]
             (CONJUNCT1 DECOMPOSITION_GROUP)) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`;
                     `m:B->bool`] VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> (p /\ r <=> q /\ r)`) THEN
    MATCH_MP_TAC l_perm THEN CONJ_TAC THENL
     [UNDISCH_TAC `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN SIMP_TAC[]]);;
