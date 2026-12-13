(* ========================================================================= *)
(* Kummer theory and Mazur's p-finiteness condition for G_{K,S}.             *)
(* For a number field k, a field extension l of k along h containing a       *)
(* primitive p-th root of unity, a finite set S of primes of O_k and         *)
(* K_S = maximal_unramified_outside (k,l) h S of FLT/maxunramified.ml:       *)
(*                                                                           *)
(*   for every finite subextension e of K_S, the subfields of K_S that are   *)
(*   Galois of degree p over e are finitely many                             *)
(*   (MAXIMAL_UNRAMIFIED_OUTSIDE_CYCLIC_FINITE)                              *)
(*   so G_{K,S} = galois_group(k,K_S) h satisfies Mazur's p-finiteness       *)
(*   condition (P_FINITENESS_CONDITION_MAXIMAL_UNRAMIFIED_OUTSIDE), in       *)
(*   particular for an algebraic closure l of k                              *)
(*   (P_FINITENESS_CONDITION_ALGEBRAIC_CLOSURE_UNRAMIFIED_OUTSIDE)           *)
(*                                                                           *)
(* The first is the hypothesis of                                            *)
(* P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE, so Mazur's universal           *)
(* deformation theorem applies to G_{K,S}. Only the cyclic degree-p          *)
(* extensions are needed for this, so Kummer theory and the finiteness of    *)
(* K(S,p) replace Hermite-Minkowski.                                         *)
(*                                                                           *)
(* Routes: finiteness for a larger S gives it for S                          *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_MONO), so S contains the primes over p. For a *)
(* root of unity z of order n, k(z)/k is finite Galois and unramified at the *)
(* primes not over n: an inertia element fixes z by                          *)
(* ROOTS_OF_UNITY_EQ_MOD_IDEAL (NUMBER_FIELD_ROOT_OF_UNITY_INERTIA_GROUP,    *)
(* ROOT_OF_UNITY_SUBFIELD_UNRAMIFIED_OUTSIDE); so L = e(z) lies in K_S, and  *)
(* [L:e] < p because the Galois group injects into the n-th roots of unity   *)
(* other than 1 (EXTENSION_DEGREE_ROOT_OF_UNITY_LT). For m in the set,       *)
(* m INTER L = e and the compositum m L is Galois of degree p over L         *)
(* (GALOIS_COMPOSITUM_PRIME_DEGREE, from natural irrationalities),           *)
(* unramified at the primes of O_L not over S (UNRAMIFIED_OUTSIDE_RELATIVE,  *)
(* through the ramification index tower). Kummer theory gives m L = L(b)     *)
(* with b^p in L (KUMMER_SUBFIELD_GENERATOR), and p divides v_Q(b^p) at      *)
(* those primes, since v_Q'(b^p) = p v_Q'(b) and e(Q'|Q) = 1                 *)
(* (KUMMER_VALUATION_DIVISIBLE); so b^p = c y^p with c in the finite set of  *)
(* NUMBER_FIELD_KSM_FINITE and m L = L(b / y) with (b / y)^p = c, one of     *)
(* finitely many fields (KUMMER_UNRAMIFIED_EXTENSIONS_FINITE,                *)
(* FIELD_POW_EQ_FINITE). Finally m |-> m L is injective: two distinct Galois *)
(* degree-p extensions of e would generate degree p^2 over e, which does not *)
(* divide [m L:e] = p [L:e] (GALOIS_PRIME_DEGREE_SUBFIELDS_EQ).              *)
(*                                                                           *)
(* Reference: Mazur, Deforming Galois representations (1989), section 1.1    *)
(* (the condition Phi_p); for K(S,m), Silverman, The Arithmetic of Elliptic  *)
(* Curves, VIII.1.6 (ANT/sunits.ml).                                         *)
(*                                                                           *)
(* Uses: ANT/sunits.ml (NUMBER_FIELD_KSM_FINITE), FLT/maxunramified.ml       *)
(* (unramified_outside, maximal_unramified_outside,                          *)
(* P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE) and FLT/cyclochar.ml           *)
(* (ROOTS_OF_UNITY_EQ_MOD_IDEAL, ROOT_OF_UNITY_IN_RING_OF_INTEGERS). The six *)
(* generic Galois lemmas GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT,                 *)
(* EXTENSION_DEGREE_ROOT_OF_UNITY_LT, SUBFIELD_INTER_PRIME_DEGREE,           *)
(* GALOIS_COMPOSITUM_PRIME_DEGREE, GALOIS_PRIME_DEGREE_SUBFIELD_SUBSET and   *)
(* GALOIS_PRIME_DEGREE_SUBFIELDS_EQ are in FLT/infgalois.ml, which this      *)
(* file loads.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

needs "ANT/sunits.ml";;
needs "FLT/maxunramified.ml";;
needs "FLT/cyclochar.ml";;

(* ------------------------------------------------------------------------- *)
(* Unramified extensions: monotonicity in S, descent to intermediate fields. *)
(* ------------------------------------------------------------------------- *)

let UNRAMIFIED_OUTSIDE_MONO = prove
 (`!(h:A->B) k l S S' e.
        S SUBSET S' /\ unramified_outside (k,l) h S e
        ==> unramified_outside (k,l) h S' e`,
  REWRITE_TAC[unramified_outside; SUBSET] THEN MESON_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_MONO = prove
 (`!(h:A->B) k l S S'.
        S SUBSET S'
        ==> maximal_unramified_outside (k,l) h S SUBSET
            maximal_unramified_outside (k,l) h S'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maximal_unramified_outside] THEN
  MATCH_MP_TAC SUBSET_UNIONS THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_MESON_TAC[UNRAMIFIED_OUTSIDE_MONO]);;

let UNRAMIFIED_OUTSIDE_RELATIVE = prove
 (`!(h:A->B) k l S e m Q.
        number_field k /\ field l /\ e subfield_of l /\ m subfield_of l /\
        IMAGE h (ring_carrier k) SUBSET e /\ e SUBSET m /\
        finite_extension(k,subfield_generated l m) h /\
        unramified_outside (k,l) h S m /\
        prime_ideal (ring_of_integers(subfield_generated l e)) Q /\
        ~(Q = {ring_0 l}) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             IMAGE h P SUBSET Q ==> ~(P IN S))
        ==> weakly_unramified (ring_of_integers(subfield_generated l e),
                        ring_of_integers(subfield_generated l m)) I Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                 `e:B->bool`] FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l m) e =
    subfield_generated l (e:B->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:B->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated l e,subfield_generated l m) (I:B->B)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o check
     (fun th -> concl th =
       `finite_extension(subfield_generated l e,subfield_generated l m)
                        (I:B->B)`)) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[weakly_unramified] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (e:B->bool)`; `h:A->B`;
                 `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers k,
                        ring_of_integers(subfield_generated l m)) (h:A->B) Q' =
    1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `unramified_outside (k,l) (h:A->B) S m` THEN
    REWRITE_TAC[unramified_outside] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED) THEN
    REWRITE_TAC[weakly_unramified] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (I:B->B) Q SUBSET Q'` THEN
    UNDISCH_TAC `IMAGE (h:A->B) P SUBSET Q` THEN
    REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (e:B->bool)`;
                 `subfield_generated l (m:B->bool)`; `h:A->B`; `I:B->B`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CONJUNCT2 SUBFIELD_GENERATED];
    REWRITE_TAC[I_O_ID] THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[MULT_EQ_1] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Adjoining a root of unity: unramified away from its order, of degree less *)
(* than its order. In a Galois extension qb of Q of characteristic 0, a root *)
(* of unity of p-power order lies in the maximal extension unramified        *)
(* outside S when S contains the prime over p                                *)
(* (ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE); when the n-th roots of unity  *)
(* lie there, the cyclotomic character of an element depends only on its     *)
(* restriction there (CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION).  *)
(* Kummer extensions by roots of units are unramified away from p: if each   *)
(* radicand c has v_P(c) = 0 at a nonzero prime P with p NOTIN P, every      *)
(* prime above P has trivial inertia group                                   *)
(* (NUMBER_FIELD_KUMMER_INERTIA_GROUP), using that an element with a nonzero *)
(* power in the ring of integers is in it.                                   *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ROOT_OF_UNITY_INERTIA_GROUP = prove
 (`!(h:A->B) k l z n P Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        z IN ring_carrier l /\ ring_pow l z n = ring_1 l /\ ~(n = 0) /\
        subfield_generated l (z INSERT IMAGE h (ring_carrier k)) = l /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(ring_of_num k n IN P) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num l n IN (Q:B->bool))` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num k n IN (P:A->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P:A->bool`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
     [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS;
                DECOMPOSITION_GROUP_RING_OF_INTEGERS];
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:B->B` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->B) z = z` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `n:num`;
                     `(f:B->B) z`; `z:B`] ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   PRIME_IMP_RING_IDEAL] THEN
      CONJ_TAC THENL
       [MP_TAC(MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS (ASSUME
         `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
        UNDISCH_TAC `(z:B) IN ring_carrier(ring_of_integers l)` THEN
        SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(l,l) (f:B->B)`))] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `k:A ring`; `l:B ring`; `{z:B}`] THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_I; IN_SING; I_THM] THEN
    ASM_SIMP_TAC[SET_RULE `s UNION {z:B} = z INSERT s`] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GALOIS_GROUP_I; IMAGE_I; I_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL]]);;

let RING_OF_INTEGERS_POW_IMP = prove
 (`!(k:A ring) x n.
        x IN ring_carrier k /\ ~(n = 0) /\
        ring_pow k x n IN ring_carrier(ring_of_integers k)
        ==> x IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(ring_of_integers k) subring_of (k:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS_SUBRING]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; GSYM ring_of_integers] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i:num. if i = 0 then ring_neg k (ring_pow k (x:A) n) else ring_0 k`] THEN
  ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
   [MESON_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k {i | i < n}
      (\i. ring_mul k (if i = 0 then ring_neg k (ring_pow k (x:A) n)
                       else ring_0 k)
                      (ring_pow k x i)) =
    ring_sum k {i | i < n}
      (\i. if i = 0 then ring_neg k (ring_pow k x n) else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LZERO; RING_NEG; RING_POW];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LT_NZ; RING_NEG; RING_POW; RING_ADD_RNEG]]);;

let NUMBER_FIELD_KUMMER_INERTIA_GROUP = prove
 (`!(h:A->B) k l s p P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        s SUBSET ring_carrier l /\ ~(ring_0 l IN s) /\
        (!a. a IN s
             ==> ?c. c IN ring_carrier k /\ ring_pow l a p = h c /\
                     dedekind_valuation (ring_of_integers k,k) I P c = &0) /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(ring_of_num k p IN P) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "rad" o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l /\ h(ring_1 k) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers k) subring_of (k:A ring) /\
    ring_carrier(ring_of_integers l) subring_of (l:B ring) /\
    ring_carrier(ring_of_integers k) SUBSET ring_carrier k /\
    ring_carrier(ring_of_integers l) SUBSET ring_carrier l /\
    ring_ideal (ring_of_integers k) (P:A->bool) /\
    ring_ideal (ring_of_integers l) (Q:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; RING_OF_INTEGERS_SUBSET;
                 PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (P:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num k 0 IN (P:A->bool))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num l p IN (Q:B->bool))` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num k p IN (P:A->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P:A->bool`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers k)
        ==> (h:A->B) x IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)) THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
     [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS;
                DECOMPOSITION_GROUP_RING_OF_INTEGERS]; ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:B->B` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GALOIS_GROUP_I; IMAGE_I; I_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "in"))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    !x. x IN ring_carrier k ==> f((h:A->B) x) = h x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`] THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_I; I_THM] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  USE_THEN "rad" (MP_TAC o SPEC `a:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l /\ ~(a = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((h:A->B) c) /\ ~(c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow l (a:B) p = (h:A->B) c`)) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow l (a:B) p = (h:A->B)(ring_0 k)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* c = a1 / b1 with a1, b1 in O_k \ P *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `c:A`] DEDEKIND_VALUATION_POS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; RING_OF_INTEGERS;
               INT_LE_REFL; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ (b1:A) IN ring_carrier k /\
    ~(b1 = ring_0 k) /\ ~(a1 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q /\ r ==> s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM SET_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[];
      STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul k (b1:A) c = a1`)) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a1:A) IN P)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`; `c:A`]
      NUMBER_FIELD_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* m = b1^p c is in O_k \ P *)
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (b1:A) p) c IN ring_carrier(ring_of_integers k) /\
    ~(ring_mul k (ring_pow k b1 p) c IN P)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_pow k (b1:A) p) c =
      ring_mul k (ring_pow k b1 (p - 1)) a1`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_pow k (b1:A) p = ring_mul k (ring_pow k b1 (p - 1)) b1`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `b1:A`; `p - 1`; `1`] RING_POW_ADD) THEN
        ASM_SIMP_TAC[RING_POW_1; ARITH_RULE `~(p = 0) ==> p - 1 + 1 = p`];
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW]];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow k (b1:A) (p - 1) IN P)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `b1:A`;
                     `p - 1`] RING_POW_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
    REWRITE_TAC[prime_ideal; RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow k (b1:A) (p - 1)`; `a1:A`] o
      CONJUNCT2) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  (* x = h(b1) a is in O_l \ Q *)
  SUBGOAL_THEN
   `(h:A->B) b1 IN ring_carrier l /\ (f:B->B) a IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_mul l ((h:A->B) b1) a) p =
    h(ring_mul k (ring_pow k b1 p) c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) b1) a IN ring_carrier(ring_of_integers l) /\
    ~(ring_mul l (h b1) a IN Q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_POW_IMP THEN
      EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                     `ring_mul l ((h:A->B) b1) a`; `p:num`]
        RING_POW_IN_IDEAL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
      UNDISCH_TAC `~(ring_mul k (ring_pow k (b1:A) p) c IN P)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `P:A->bool`)) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; RING_POW]];
    ALL_TAC] THEN
  (* z = f(a) / a is a p-th root of unity with f x = z x *)
  SUBGOAL_THEN `ring_unit l (a:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l ((f:B->B) a) p = (h:A->B) c` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:B`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(l,l) (f:B->B)`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((f:B->B) a) (ring_inv l a) IN ring_carrier l /\
    ring_pow l (ring_mul l (f a) (ring_inv l a)) p = ring_1 l /\
    f a = ring_mul l (ring_mul l (f a) (ring_inv l a)) a`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
      ASM_SIMP_TAC[RING_MUL_RINV];
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   RING_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul l ((f:B->B) a) (ring_inv l a)` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l z (ring_1 l) IN (Q:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l (ring_sub l z (ring_1 l)) (ring_mul l ((h:A->B) b1) a) IN Q`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul l (ring_sub l z (ring_1 l)) (ring_mul l ((h:A->B) b1) a) =
        ring_sub l ((f:B->B)(ring_mul l (h b1) a)) (ring_mul l (h b1) a)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                      (ASSUME `ring_homomorphism(l,l) (f:B->B)`)] THEN
        ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL_LID; RING_1; RING_MUL] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[RING_MUL_SYM];
        USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `prime_ideal (ring_of_integers l) (Q:B->bool)` THEN
    REWRITE_TAC[prime_ideal; RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_sub l z (ring_1 l):B`;
                               `ring_mul l ((h:A->B) b1) a`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `z = ring_1(l:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `p:num`]
      ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
                 IN_SUBRING_1; RING_POW_ONE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LID]);;

let ROOT_OF_UNITY_SUBFIELD_UNRAMIFIED_OUTSIDE = prove
 (`!(h:A->B) k l S z n.
        number_field k /\ field_extension(k,l) h /\
        z IN ring_carrier l /\ ring_pow l z n = ring_1 l /\ ~(n = 0) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k n IN P ==> P IN S)
        ==> ring_carrier(subfield_generated l
                          (z INSERT IMAGE h (ring_carrier k))) IN
            finite_galois_subfields(k,l) h /\
            unramified_outside (k,l) h S
             (ring_carrier(subfield_generated l
                            (z INSERT IMAGE h (ring_carrier k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l
      (z INSERT IMAGE (h:A->B) (ring_carrier k))) subfield_of l /\
    IMAGE h (ring_carrier k) SUBSET
    ring_carrier(subfield_generated l (z INSERT IMAGE h (ring_carrier k))) /\
    z IN
    ring_carrier(subfield_generated l (z INSERT IMAGE h (ring_carrier k))) /\
    subfield_generated l (z INSERT IMAGE h (ring_carrier k)) =
    subfield_generated l
     (ring_carrier(subfield_generated l (z INSERT IMAGE h (ring_carrier k))))`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      DISJ2_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    SPEC_TAC(`ring_carrier(subfield_generated l
                (z INSERT IMAGE (h:A->B) (ring_carrier k)))`, `e:B->bool`) THEN
    X_GEN_TAC `e:B->bool` THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(k,subfield_generated l e) (h:A->B) /\
    galois_extension(k,subfield_generated l e) h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`;
                   `z:B`; `n:num`] CYCLOTOMIC_EXTENSION_ABELIAN) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_INTO_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_POW_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
    TRANS_TAC EQ_TRANS
     `subfield_generated l (z INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; INSERT_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[unramified_outside] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (e:B->bool)`; `h:A->B`;
                 `P:A->bool`] NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_RING_IDEAL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[weakly_unramified] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`;
                 `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_ROOT_OF_UNITY_INERTIA_GROUP THEN
  MAP_EVERY EXISTS_TAC [`z:B`; `n:num`; `P:A->bool`] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_POW_SUBFIELD_GENERATED;
               CONJUNCT2 SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `subfield_generated l (z INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; INSERT_SUBSET]);;

let ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) S p z n.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   prime p /\ ~(n = 0) /\
   ideal_generated (ring_of_integers(subfield_generated (qb:A ring) {})) {ring_of_num qb p} IN S /\
   z IN ring_carrier qb /\ ring_pow qb z (p EXP n) = ring_1 qb
   ==> z IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`; `z:A`;
                 `p EXP n`] ROOT_OF_UNITY_SUBFIELD_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `P = ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
       {})) {ring_of_num qb p}`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers(subfield_generated (qb:A ring)
      {})) = ring_of_num qb`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                  RING_OF_NUM_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num (qb:A ring) p IN
       ring_carrier(ring_of_integers(subfield_generated (qb:A ring) {})) /\
      ring_of_num (subfield_generated (qb:A ring) {}) (p EXP n) =
      ring_pow (ring_of_integers(subfield_generated (qb:A ring) {}))
        (ring_of_num qb p) n`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[RING_OF_NUM; GSYM RING_OF_NUM_EXP] THEN
      ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num (qb:A ring) p IN P` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(subfield_generated (qb:A ring) {})`; `P:A->bool`;
                     `ring_of_num (qb:A ring) p`; `n:num`]
        RING_POW_IN_PRIME_IDEAL) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`;
                   `ideal_generated (ring_of_integers(subfield_generated (qb:A
                     ring) {}))
                      {ring_of_num (qb:A ring) p}`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `r /\ (p ==> q) ==> (p <=> r) ==> q`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated (qb:A ring) {})`;
                   `ideal_generated (ring_of_integers(subfield_generated (qb:A
                     ring) {}))
                      {ring_of_num (qb:A ring) p}`]
      DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[maximal_ideal] THEN
    MATCH_MP_TAC(MESON[PSUBSET]
     `((a:A->bool) SUBSET b /\ proper_ideal (r:A ring) b)
      ==> (proper_ideal r a /\ ~(?j. proper_ideal r j /\ a PSUBSET j))
          ==> b = a`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET; EMPTY_SUBSET];
      UNDISCH_TAC `prime_ideal (ring_of_integers(subfield_generated (qb:A ring)
        {})) (P:A->bool)` THEN
      SIMP_TAC[prime_ideal]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`;
                 `ring_carrier(subfield_generated qb
                    ((z:A) INSERT IMAGE (I:A->A)
                      (ring_carrier(subfield_generated (qb:A ring) {}))))`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT]);;

let CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION = prove
 (`!(qb:A ring) S n (g:A->A).
   (!x. x IN ring_carrier qb /\ ring_pow qb x n = ring_1 qb ==>
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool))
   ==> cyclotomic_character qb n ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x)) = cyclotomic_character qb n g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclotomic_character] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:int` THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `x IN ring_carrier(qb:A ring) /\
                 ring_pow qb x n = ring_1 qb` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kummer theory: the cyclic extensions of degree p unramified outside a     *)
(* finite set of primes are finitely many.                                   *)
(* ------------------------------------------------------------------------- *)

let FIELD_POW_EQ_FINITE = prove
 (`!(l:A ring) c n.
        field l /\ ~(n = 0)
        ==> FINITE {d | d IN ring_carrier l /\ ring_pow l d n = c}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `{d | d IN ring_carrier l /\ ring_pow l (d:A) n = c} = {}` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d0:A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `d0 = ring_0(l:A ring)` THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{ring_0(l:A ring)}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `d:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `d:A`; `n:num`] FIELD_POW_EQ_0) THEN
    MP_TAC(ISPECL [`l:A ring`; `d0:A`; `n:num`] FIELD_POW_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0(l:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `d0:A`; `n:num`] FIELD_POW_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\x. ring_mul l x (d0:A))
                {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    MP_TAC(ISPECL [`l:A ring`; `n:num`] ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  EXISTS_TAC `ring_mul l d (ring_inv l (d0:A))` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW; RING_POW_INV] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID];
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `c:A` &&
      lhand(concl th) = `ring_pow l (d:A) n`)) THEN
    ASM_SIMP_TAC[RING_POW]]);;

let KUMMER_SUBFIELD_GENERATOR = prove
 (`!(l:A ring) L M z p.
        field l /\ L subfield_of l /\ M subfield_of l /\ L SUBSET M /\
        z IN L /\ ring_order l z = p /\ prime p /\
        finite_extension(subfield_generated l L,subfield_generated l M) I /\
        galois_extension(subfield_generated l L,subfield_generated l M) I /\
        extension_degree(subfield_generated l L,subfield_generated l M) I = p
        ==> ?b. b IN M /\ ~(b = ring_0 l) /\ ring_pow l b p IN L /\
                subfield_generated l (b INSERT L) = subfield_generated l M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (L:A->bool)`;
                 `subfield_generated l (M:A->bool)`; `p:num`]
    KUMMER_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (L:A->bool)`;
                   `subfield_generated l (M:A->bool)`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[CARD_GALOIS_GROUP_LE];
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   RING_POW_SUBFIELD_GENERATED; CONJUNCT2
                     SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`l:A ring`; `L:A->bool`; `z:A`; `p:num`; `p:num`]
        ROOTS_OF_UNITY_RING_ORDER_DIVISOR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; SUBFIELD_IMP_SUBRING_OF;
                   DIVIDES_REFL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_POW_SUBFIELD_GENERATED;
               IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `subfield_generated l ((b:A) INSERT L) = subfield_generated l M`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `subfield_generated (subfield_generated l M) ((b:A) INSERT L)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; INSERT_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ring_0 (l:A ring) INSERT L = L` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> x INSERT s = s`) THEN
    ASM_MESON_TAC[IN_SUBFIELD_0];
    ALL_TAC] THEN
  UNDISCH_TAC
   `extension_degree(subfield_generated l L,subfield_generated l M) (I:A->A) =
    p` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) =
      `subfield_generated l (L:A->bool)`)) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_REFL; FIELD_SUBFIELD_GENERATED] THEN
  ASM_ARITH_TAC);;

let KUMMER_VALUATION_DIVISIBLE = prove
 (`!(l:A ring) L M b p Q.
        field l /\ L subfield_of l /\ M subfield_of l /\ L SUBSET M /\
        number_field(subfield_generated l L) /\
        finite_extension(subfield_generated l L,subfield_generated l M) I /\
        ~(p = 0) /\ b IN M /\ ~(b = ring_0 l) /\ ring_pow l b p IN L /\
        prime_ideal (ring_of_integers(subfield_generated l L)) Q /\
        ~(Q = {ring_0 l}) /\
        weakly_unramified (ring_of_integers(subfield_generated l L),
                    ring_of_integers(subfield_generated l M)) I Q
        ==> &p divides
            dedekind_valuation (ring_of_integers(subfield_generated l L),
                                subfield_generated l L) I Q
                               (ring_pow l b p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (L:A->bool)`; `l:A ring`;
                 `M:A->bool`] FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l (L:A->bool)) = L /\
    field(subfield_generated l L) /\
    ring_monomorphism(subfield_generated l L,subfield_generated l M) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 NUMBER_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier l INTER (M:A->bool) = M /\ (b:A) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF o
      check (fun th -> concl th = `(M:A->bool) subfield_of l`)) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated l (L:A->bool)`;
                 `subfield_generated l (M:A->bool)`; `I:A->A`; `Q:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q':A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (L:A->bool)`;
                 `subfield_generated l (M:A->bool)`; `Q:A->bool`; `Q':A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated l L),
                        ring_of_integers(subfield_generated l M)) (I:A->A) Q' =
    1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weakly_unramified] o
    check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "weakly_unramified"
                               with Failure _ -> false)) (concl th))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(ring_of_integers(subfield_generated l L)) /\
         (a:A) IN Q'} = Q`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `subfield_generated l (L:A->bool)`
           RING_OF_INTEGERS_SUBSET) THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated l (L:A->bool))`;
                   `Q:A->bool`] PRIME_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow l (b:A) p = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[I_THM; RING_OF_INTEGERS]
   (ISPECL [`ring_of_integers(subfield_generated l (L:A->bool))`;
            `ring_of_integers(subfield_generated l (M:A->bool))`;
            `subfield_generated l (L:A->bool)`;
            `subfield_generated l (M:A->bool)`;
            `I:A->A`; `I:A->A`; `I:A->A`; `I:A->A`; `Q':A->bool`;
            `ring_pow l (b:A) p`] DEDEKIND_VALUATION_RAMIFICATION_INDEX)) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_MONOMORPHISM_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FRACTION_FIELD; CONJUNCT2 SUBFIELD_GENERATED;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM; INT_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[I_THM; RING_OF_INTEGERS]
   (ISPECL [`ring_of_integers(subfield_generated l (M:A->bool))`;
            `subfield_generated l (M:A->bool)`; `I:A->A`; `Q':A->bool`;
            `b:A`; `p:num`] DEDEKIND_VALUATION_POW)) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
               CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_divides] THEN MESON_TAC[]);;

let KUMMER_UNRAMIFIED_EXTENSIONS_FINITE = prove
 (`!(l:A ring) L U p z.
        field l /\ L subfield_of l /\ number_field(subfield_generated l L) /\
        FINITE U /\ prime p /\ z IN L /\ ring_order l z = p
        ==> ?fs. FINITE fs /\
                !M. M subfield_of l /\ L SUBSET M /\
                    finite_extension(subfield_generated l L,
                                     subfield_generated l M) I /\
                    galois_extension(subfield_generated l L,
                                     subfield_generated l M) I /\
                    extension_degree(subfield_generated l L,
                                     subfield_generated l M) I = p /\
                    (!Q. prime_ideal (ring_of_integers(subfield_generated l L))
                                     Q /\
                         ~(Q = {ring_0 l}) /\ ~(Q IN U)
                         ==> weakly_unramified
                              (ring_of_integers(subfield_generated l L),
                               ring_of_integers(subfield_generated l M)) I Q)
                    ==> M IN fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated l (L:A->bool)`; `U:(A->bool)->bool`;
                 `p:num`] NUMBER_FIELD_KSM_FINITE) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `IMAGE (\d. ring_carrier(subfield_generated l (d INSERT L)))
          {d | d IN ring_carrier l /\ ?c. c IN C /\ ring_pow l (d:A) p =
           c}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\c. {d | d IN ring_carrier l /\ ring_pow l (d:A) p = c})
                    C)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FIELD_POW_EQ_FINITE];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `M:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `L:A->bool`; `M:A->bool`; `z:A`; `p:num`]
    KUMMER_SUBFIELD_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
    `ring_carrier l INTER (M:A->bool) = M /\ (b:A) IN ring_carrier l /\
                L SUBSET ring_carrier(l:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `M:A->bool`] SUBFIELD_IMP_SUBRING_OF) THEN
    MP_TAC(ISPECL [`l:A ring`; `L:A->bool`] SUBFIELD_IMP_SUBRING_OF) THEN
    ASM_REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow l (b:A) p` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_mul:(A)ring->A->A->A`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN X_GEN_TAC `Q:A->bool` THEN
    STRIP_TAC THEN MATCH_MP_TAC KUMMER_VALUATION_DIVISIBLE THEN
    EXISTS_TAC `M:A->bool` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_mul l b (ring_inv l (y:A))` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:A` THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; RING_POW_INV] THEN
    SUBGOAL_THEN `~(ring_pow l (y:A) p = ring_0 l)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_RID]] THEN
  SUBGOAL_THEN `M = ring_carrier(subfield_generated l ((b:A) INSERT L))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) =
        `subfield_generated l (M:A->bool)`)) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN
  (CONJ_TAC THENL
    [ALL_TAC;
     MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
     ASM_REWRITE_TAC[] THEN SET_TAC[]]) THENL
   [SUBGOAL_THEN
     `(b:A) = ring_mul l (ring_mul l b (ring_inv l y)) y`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; RING_MUL; RING_INV];
    MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT] THEN ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Mazur's p-finiteness condition for G_{K,S}.                               *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_UNRAMIFIED_OUTSIDE_CYCLIC_FINITE_LEMMA = prove
 (`!(h:A->B) k l S p z e.
        number_field k /\ field_extension(k,l) h /\ FINITE S /\ prime p /\
        z IN ring_carrier l /\ ring_order l z = p /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        e subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e /\
        e SUBSET maximal_unramified_outside (k,l) h S /\
        finite_extension(k,subfield_generated l e) h
        ==> FINITE {m | m subfield_of l /\ e SUBSET m /\
                        m SUBSET maximal_unramified_outside (k,l) h S /\
                        galois_extension(subfield_generated l e,
                                         subfield_generated l m) I /\
                        extension_degree(subfield_generated l e,
                                         subfield_generated l m) I = p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (z:B) p = ring_1 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  ABBREV_TAC `Ks = maximal_unramified_outside (k,l) (h:A->B) S` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                 `z:B`; `p:num`] ROOT_OF_UNITY_SUBFIELD_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                 `ring_carrier(subfield_generated l
                    (z INSERT IMAGE (h:A->B) (ring_carrier k)))`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:B) IN Ks` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) && rand(concl th) = `Ks:B->bool`)) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l ((z:B) INSERT e)) subfield_of l /\
    e SUBSET ring_carrier(subfield_generated l (z INSERT e)) /\
    z IN ring_carrier(subfield_generated l (z INSERT e)) /\
    ring_carrier(subfield_generated l (z INSERT e)) SUBSET Ks /\
    finite_extension(subfield_generated l e,
      subfield_generated l (ring_carrier(subfield_generated l (z INSERT e))))
      I /\
    extension_degree(subfield_generated l e,
      subfield_generated l (ring_carrier(subfield_generated l (z INSERT e))))
      I < p`
  MP_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 EXTENSION_DEGREE_ROOT_OF_UNITY_LT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF o check (fun th ->
        concl th = `(e:B->bool) subfield_of l`)) THEN
      SIMP_TAC[subring_of];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT];
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[INSERT_SUBSET]];
    SPEC_TAC(`ring_carrier(subfield_generated l ((z:B) INSERT e))`,
             `L:B->bool`) THEN
    X_GEN_TAC `L:B->bool` THEN STRIP_TAC] THEN
  SUBGOAL_THEN `finite_extension(k,subfield_generated l L) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                   `subfield_generated l (e:B->bool)`;
                   `subfield_generated l (L:B->bool)`]
                     FINITE_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `L:B->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `U = UNIONS (IMAGE (\P. {Q | prime_ideal (ring_of_integers
                                             (subfield_generated l L)) Q /\
                                IMAGE (h:A->B) P SUBSET Q})
                     {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})})` THEN
  SUBGOAL_THEN `FINITE(U:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_RESTRICT];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (L:B->bool)`;
                     `h:A->B`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `L:B->bool`; `U:(B->bool)->bool`; `p:num`;
                 `z:B`] KUMMER_UNRAMIFIED_EXTENSIONS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `FF:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(p divides
      extension_degree(subfield_generated l e,subfield_generated l L)
        (I:B->B))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (e:B->bool)`;
                   `subfield_generated l (L:B->bool)`]
                     EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m subfield_of l /\ e SUBSET m /\ m SUBSET Ks /\
        galois_extension(subfield_generated l e,subfield_generated l m)
          (I:B->B) /\
        extension_degree(subfield_generated l e,subfield_generated l m) I = p
        ==> ring_carrier(subfield_generated l (m UNION L)) IN FF /\
            m SUBSET ring_carrier(subfield_generated l (m UNION L)) /\
            ring_carrier(subfield_generated l (m UNION L)) subfield_of l /\
            finite_extension(subfield_generated l e,
                             subfield_generated l (m UNION L)) I /\
            ~(p EXP 2 divides
              extension_degree(subfield_generated l e,
                               subfield_generated l (m UNION L)) I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `m:B->bool`; `L:B->bool`; `p:num`]
      GALOIS_COMPOSITUM_PRIME_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m SUBSET ring_carrier(l:B ring) /\ L SUBSET ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated (l:B ring) (m UNION L)) subfield_of l /\
      (m:B->bool) SUBSET ring_carrier(subfield_generated l (m UNION L)) /\
      L SUBSET ring_carrier(subfield_generated l (m UNION L)) /\
      ring_carrier(subfield_generated l (m UNION L)) SUBSET Ks`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[SUBSET_UNION];
        MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[SUBSET_UNION];
        MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[UNION_SUBSET]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `finite_extension(subfield_generated l e,
                       subfield_generated l (m UNION L)) (I:B->B) /\
      extension_degree(subfield_generated l e,
                       subfield_generated l (m UNION L)) I =
      extension_degree(subfield_generated l e,subfield_generated l L) I * p`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated l (e:B->bool)`;
                       `subfield_generated l (L:B->bool)`;
                       `subfield_generated l (m UNION L:B->bool)`]
          FINITE_EXTENSION_TRANS) THEN
        ASM_REWRITE_TAC[I_O_ID];
        MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated l (e:B->bool)`;
                       `subfield_generated l (L:B->bool)`;
                       `subfield_generated l (m UNION L:B->bool)`]
          EXTENSION_DEGREE_TOWER_LAW) THEN
        ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; I_O_ID]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[EXP_2; DIVIDES_RMUL2_EQ]] THEN
    SUBGOAL_THEN
     `finite_extension(k,subfield_generated l (m UNION L:B->bool)) (h:A->B)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                     `subfield_generated l (L:B->bool)`;
                     `subfield_generated l (m UNION L:B->bool)`]
        FINITE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                   `L:B->bool`;
                   `ring_carrier(subfield_generated l (m UNION L:B->bool))`;
                   `Q:B->bool`] UNRAMIFIED_OUTSIDE_RELATIVE) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                     `ring_carrier(subfield_generated l (m UNION L:B->bool))`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_SUBEXTENSION) THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~((Q:B->bool) IN U)` THEN EXPAND_TAC "U" THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m:B->bool. ring_carrier(subfield_generated l (m UNION L))`;
    `{m | m subfield_of l /\ e SUBSET m /\ m SUBSET Ks /\
          galois_extension(subfield_generated l e,subfield_generated l m)
            (I:B->B) /\
          extension_degree(subfield_generated l e,subfield_generated l m) I =
          p}`] FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`m1:B->bool`; `m2:B->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_PRIME_DEGREE_SUBFIELDS_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `e:B->bool`;
      `ring_carrier(subfield_generated l (m1 UNION L:B->bool))`; `p:num`] THEN
    FIRST_ASSUM(MP_TAC o SPEC `m1:B->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m2:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `FF:(B->bool)->bool` THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `m:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_CYCLIC_FINITE = prove
 (`!(h:A->B) k l S p z.
        number_field k /\ field_extension(k,l) h /\ FINITE S /\ prime p /\
        z IN ring_carrier l /\ ring_order l z = p
        ==> !e. e subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e /\
                e SUBSET maximal_unramified_outside (k,l) h S /\
                finite_extension(k,subfield_generated l e) h
                ==> FINITE {m | m subfield_of l /\ e SUBSET m /\
                                m SUBSET maximal_unramified_outside (k,l) h S /\
                                galois_extension(subfield_generated l e,
                                                 subfield_generated l m) I /\
                                extension_degree(subfield_generated l e,
                                                 subfield_generated l m) I =
                                p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:B->bool` THEN STRIP_TAC THEN
  ABBREV_TAC
   `S' = (S:(A->bool)->bool) UNION
         {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\ ring_of_num k p IN P}` THEN
  SUBGOAL_THEN `S SUBSET (S':(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S'" THEN REWRITE_TAC[SUBSET_UNION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                 `S':(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{m | m subfield_of l /\ e SUBSET m /\
         m SUBSET maximal_unramified_outside (k,l) (h:A->B) S' /\
         galois_extension(subfield_generated l e,subfield_generated l m)
           (I:B->B) /\
         extension_degree(subfield_generated l e,subfield_generated l m) I =
         p}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_CYCLIC_FINITE_LEMMA THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S'" THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (ring_of_integers k) P /\
             ring_of_num (k:A ring) p IN P}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      EXPAND_TAC "S'" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `maximal_unramified_outside (k,l) (h:A->B) S` THEN
      ASM_REWRITE_TAC[]];
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `m:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `maximal_unramified_outside (k,l) (h:A->B) S` THEN
    ASM_REWRITE_TAC[]]);;

let P_FINITENESS_CONDITION_MAXIMAL_UNRAMIFIED_OUTSIDE = prove
 (`!(h:A->B) k l S p z.
        number_field k /\ galois_extension(k,l) h /\ FINITE S /\ prime p /\
        z IN ring_carrier l /\ ring_order l z = p
        ==> p_finiteness_condition p
             (galois_group
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)
             (krull_topology
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_CYCLIC_FINITE THEN
  EXISTS_TAC `z:B` THEN ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]);;
