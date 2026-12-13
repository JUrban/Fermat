(* ========================================================================= *)
(* Integral eigenvalues at a maximal ideal of the Hecke algebra: for a       *)
(* maximal ideal m of gamma0_hecke_algebra N S there are a normalized        *)
(* eigenform and a maximal ideal M of the algebraic integers (ring of        *)
(* integers of complex_ring) such that every Hecke operator has an           *)
(* integral eigenvalue that lies in M when the operator lies in m; at        *)
(* S = {d | d divides N} with p IN m, M contains p and the eigenvalue of     *)
(* each T_l (l prime, not dividing N) is congruent mod M to every integer    *)
(* b with T_l - b IN m.                                                      *)
(*                                                                           *)
(*   GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_INTEGRAL_EIGENFORM                   *)
(*   GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_CONGRUENT_EIGENFORM                  *)
(*                                                                           *)
(* Proof: an eigenform whose annihilator lies in m                           *)
(* (GAMMA0_HECKE_ALGEBRA_PRIME_IDEAL_EIGENFORM); its eigen homomorphism      *)
(* lands in the algebraic integers (GAMMA0_HECKE_ALGEBRA_INTEGRAL), which    *)
(* are integral over the Hecke algebra; lying over                           *)
(* (INTEGRAL_EXTENSION_LYING_OVER) and a maximal ideal above the prime.      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/mf_heckealgeigen.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/integral_primes.ml";;

(* ------------------------------------------------------------------------- *)
(* A maximal ideal m of the Hecke algebra: a normalized eigenform with       *)
(* algebraic integer eigenvalues lying in a maximal ideal M of the algebraic *)
(* integers for the operators in m, and the congruence form at the primes    *)
(* not dividing N.                                                           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_INTEGRAL_EIGENFORM =
  let lrel = prove
 (`!r:A ring x.
        x IN ring_carrier r /\
        (?n c. ring_pow r x (SUC n) =
               ring_sum r (0..n)
                 (\k. ring_mul r (ring_of_int r (c k)) (ring_pow r x k)))
        ==> integral_element (integer_ring,r) (ring_of_int r) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_TAC `c:num->int`))) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`SUC n`; `\i. --((c:num->int) i)`] THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  SUBGOAL_THEN `{i | i < SUC n} = 0..n` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_NEG] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_OF_INT; RING_POW] THEN
  ASM_SIMP_TAC[RING_SUM_NEG; FINITE_NUMSEG; RING_MUL; RING_OF_INT;
      RING_POW] THEN
  ASM_SIMP_TAC[RING_ADD_RNEG; RING_SUM]) in
  let lint = prove
   (`!N:num S:num->bool
      (ev:((complex->complex)->complex->complex)->complex) x.
        ~(N = 0) /\
        ring_homomorphism (gamma0_hecke_algebra N S,complex_ring) ev /\
        x IN ring_carrier(gamma0_hecke_algebra N S)
        ==> integral_element (integer_ring,complex_ring)
              (ring_of_int complex_ring) (ev x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_int complex_ring =
      (ev:((complex->complex)->complex->complex)->complex) o
      ring_of_int (gamma0_hecke_algebra N S)`
     SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
          th]);
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `gamma0_hecke_algebra N S` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    MATCH_MP_TAC lrel THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGRAL THEN
    ASM_REWRITE_TAC[]) in
  prove
 (`!N:num S:num->bool (m:((complex->complex)->complex->complex)->bool).
        ~(N = 0) /\ maximal_ideal (gamma0_hecke_algebra N S) m
        ==> ?(g:complex->complex) (M:complex->bool).
                gamma0_normalized_eigenform N 2 g /\
                maximal_ideal (ring_of_integers complex_ring) M /\
                !t. t IN ring_carrier(gamma0_hecke_algebra N S)
                    ==> ?a:complex.
                          a IN ring_carrier(ring_of_integers complex_ring) /\
                          (!z:complex. z IN upper_halfplane
                           ==> t g z = a * g z) /\
                          (t IN m ==> a IN M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `complex_ring = complex_ring` SUBST1_TAC THENL
   [REWRITE_TAC[complex_ring; complex_ring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `S:num->bool`;
                 `m:((complex->complex)->complex->complex)->bool`]
    GAMMA0_HECKE_ALGEBRA_PRIME_IDEAL_EIGENFORM) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ann"))) THEN
  MP_TAC(ISPECL [`N:num`; `S:num->bool`; `g:complex->complex`]
    GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ev:((complex->complex)->complex->complex)->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eig") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `{x:complex | integral_element (integer_ring,complex_ring)
                   (ring_of_int complex_ring) x}
    subring_of complex_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ev:((complex->complex)->complex->complex)->complex)
      (ring_carrier(gamma0_hecke_algebra N S)) SUBSET
    {x:complex | integral_element (integer_ring,complex_ring)
                   (ring_of_int complex_ring) x}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC lint THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `S:num->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(gamma0_hecke_algebra N S,
                      ring_of_integers complex_ring)
                     (ev:((complex->complex)->complex->complex)->complex)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_of_integers; RING_HOMOMORPHISM_INTO_SUBRING_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:complex.
        y IN ring_carrier(ring_of_integers complex_ring)
        ==> integral_element (gamma0_hecke_algebra N S,
                              ring_of_integers complex_ring)
              (ev:((complex->complex)->complex->complex)->complex) y`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ring_of_integers; INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 IN_ELIM_THM] THEN
    MATCH_MP_TAC(ISPEC `integer_ring` INTEGRAL_ELEMENT_INTERMEDIATE) THEN
    EXISTS_TAC `ring_of_int (gamma0_hecke_algebra N S)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    SUBGOAL_THEN
     `(ev:((complex->complex)->complex->complex)->complex) o
      ring_of_int (gamma0_hecke_algebra N S) =
      ring_of_int complex_ring`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(gamma0_hecke_algebra N S,complex_ring)
        (ev:((complex->complex)->complex->complex)->complex)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gamma0_hecke_algebra N S`;
                 `ring_of_integers complex_ring`;
                 `ev:((complex->complex)->complex->complex)->complex`;
                 `m:((complex->complex)->complex->complex)->bool`]
    INTEGRAL_EXTENSION_LYING_OVER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
    REWRITE_TAC[ring_of_integers; CONJUNCT1(CONJUNCT2 SUBRING_GENERATED);
                COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `x:(complex->complex)->complex->complex` THEN STRIP_TAC THEN
    USE_THEN "ann" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers complex_ring`; `q:complex->bool`]
    MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:complex->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `M:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
  EXISTS_TAC `(ev:((complex->complex)->complex->complex)->complex) t` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
    MATCH_MP_TAC lint THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `S:num->bool`] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    UNDISCH_TAC `(q:complex->bool) SUBSET M` THEN
    UNDISCH_TAC
     `{x | x IN ring_carrier(gamma0_hecke_algebra N S) /\
           (ev:((complex->complex)->complex->complex)->complex) x IN q} =
      m` THEN
    SET_TAC[]]);;
