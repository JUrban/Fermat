(* ========================================================================= *)
(* The mod-q cyclotomic character on the decomposition and inertia groups at *)
(* a place over q (for the diamond operators at the Taylor-Wiles primes). In *)
(* the setting of QBAR_TAME_LOCAL_STRUCTURE (qb of characteristic 0, Galois  *)
(* over its prime field Q, a valuation subring v with maximal ideal m over   *)
(* the prime q, and z of order q), cyclotomic_character qb q is a            *)
(* homomorphism from the decomposition group D_V into (Z/q)^x, continuous    *)
(* from the subspace Krull topology into the discrete topology, and its      *)
(* image on the inertia group I_V is all of (Z/q)^x                          *)
(* (QBAR_CYCLOTOMIC_CHARACTER_DECOMPOSITION_INERTIA). In particular          *)
(* Q(zeta_q)/Q is totally ramified at q; this is the input for writing the   *)
(* tame character at q through cyc_q (omega_i = chi o cyc_q). The pieces are *)
(* CYCLOTOMIC_CHARACTER_HOMOMORPHISM and                                     *)
(* CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL (cyclochar.ml), restricted to D_V,  *)
(* and QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM (localfield_l2g.ml). Two later    *)
(* sections extend the surjectivity on inertia to prime-power levels and     *)
(* give inertia elements with nontrivial image under a representation whose  *)
(* determinant is cyclotomic, or under a nontrivial function of the          *)
(* cyclotomic character.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "FLT/localfield_l2g.ml";;
needs "FLT/galrep.ml";;

let QBAR_CYCLOTOMIC_CHARACTER_DECOMPOSITION_INERTIA = prove
 (`!(k:A ring) v m q z.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        z IN ring_carrier k /\ ring_order k z = q
        ==> group_homomorphism
             (decomposition_group(subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k)),
              unit_group(integer_mod_ring q))
             (cyclotomic_character k q) /\
            continuous_map
             (subtopology
               (krull_topology(subfield_generated k {},k) I)
               (group_carrier
                 (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k)))),
              discrete_topology
               (group_carrier(unit_group(integer_mod_ring q))))
             (cyclotomic_character k q) /\
            IMAGE (cyclotomic_character k q)
              (group_carrier
                (inertia_group(subfield_generated k {},k) I
                  (ring_of_integers k)
                  (m INTER ring_carrier(ring_of_integers k)))) =
            group_carrier(unit_group(integer_mod_ring q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0:num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_HOMOMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `z:A`]
      QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM) THEN
    ASM_SIMP_TAC[group_epimorphism]]);;

(* ------------------------------------------------------------------------- *)
(* Prime-power levels. If j is a prime ideal of a ring containing the prime  *)
(* p, every root of unity of order dividing p^n is 1 modulo j                *)
(* (PRIME_IDEAL_ROOT_OF_UNITY_PRIME_POWER: the quotient has characteristic   *)
(* p, where x |-> x^(p^n) is injective). So the inertia group at any prime   *)
(* over p of the cyclotomic field Q(z), z of order p^n, is the whole Galois  *)
(* group (CYCLOTOMIC_FIELD_PRIME_POWER_INERTIA_GROUP), and the cyclotomic    *)
(* character modulo p^n maps the inertia group at a place over p onto        *)
(* (Z/p^n)^x (QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM_PRIME_POWER). These are    *)
(* localfield_l2g.ml's CYCLOTOMIC_FIELD_PRIME_INERTIA_GROUP and              *)
(* QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM with order p^n in place of p, by the  *)
(* same proofs. When k is algebraically closed and (v,m) lies over p, for    *)
(* each unit c modulo p^n some g in the inertia group of the valuation ring  *)
(* has cyclotomic character c modulo p^n and acts on the p^n-th roots of     *)
(* unity as x |-> x^c (QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER; the two      *)
(* forms of the inertia group agree by                                       *)
(* ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA). In particular some g  *)
(* in that inertia group acts on the p^2-th roots of unity as x |-> x^c,     *)
(* where c = p + 1 is not 1 modulo p^2                                       *)
(* (QBAR_INERTIA_EXISTS_ROOT_OF_UNITY_POW_NE_1).                             *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_ROOT_OF_UNITY_PRIME_POWER = prove
 (`!r j p n (w:A).
        prime_ideal r j /\ prime p /\ ring_of_num r p IN j /\
        w IN ring_carrier r /\ ring_pow r w (p EXP n) = ring_1 r
        ==> ring_sub r w (ring_1 r) IN j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] INTEGRAL_DOMAIN_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_char(quotient_ring r (j:A->bool)) = p` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_char(quotient_ring r (j:A->bool)) divides p`
    MP_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPEC `quotient_ring r (j:A->bool)` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset r j (w:A) IN ring_carrier(quotient_ring r j) /\
    ring_pow (quotient_ring r j) (ring_coset r j w) (p EXP n) =
    ring_1(quotient_ring r (j:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); QUOTIENT_RING_1]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`; `n:num`]
    RING_MONOMORPHISM_FROBENIUS_ITERATE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_coset r j (w:A)`; `ring_1(quotient_ring r (j:A->bool))`] o
   CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_1; RING_POW_ONE] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 QUOTIENT_RING))] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_1; RING_COSET_EQ; RING_1]);;

let CYCLOTOMIC_FIELD_PRIME_POWER_INERTIA_GROUP = prove
 (`!(k:A ring) z p n P.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p EXP n /\
        subfield_generated k {z} = k /\ prime p /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P
        ==> group_carrier(inertia_group(subfield_generated k {},k) I
                           (ring_of_integers k) P) =
            group_carrier(galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(P:A->bool) SUBSET ring_carrier(ring_of_integers k) /\
    ring_carrier(ring_of_integers k) SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  (* Every p^n-th root of unity in O_k is 1 modulo P *)
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier(ring_of_integers k) /\
          ring_pow k w (p EXP n) = ring_1 k
          ==> ring_sub k w (ring_1 k) IN P`
  (LABEL_TAC "one") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `p:num`; `n:num`;
                   `w:A`] PRIME_IDEAL_ROOT_OF_UNITY_PRIME_POWER) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  (* Every element of the Galois group is trivial on O_k modulo P *)
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> !x. x IN ring_carrier(ring_of_integers k)
                ==> ring_sub k ((f:A->A) x) x IN P`
  (LABEL_TAC "triv") THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p EXP n`]
      CYCLOTOMIC_FIELD_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_TAC THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier(ring_of_integers k) /\ y IN P
            ==> ring_mul k x y IN (P:A->bool)`
    (LABEL_TAC "pmul") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul k = ring_mul(ring_of_integers(k:A ring))`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x y. x IN P /\ y IN P ==> ring_add k x y IN (P:A->bool)) /\
      (!x y. x IN P /\ y IN P ==> ring_sub k x y IN (P:A->bool)) /\
      (!x. x IN P ==> ring_neg k x IN (P:A->bool))`
    (CONJUNCTS_THEN2 (LABEL_TAC "padd")
      (CONJUNCTS_THEN2 (LABEL_TAC "psub") (LABEL_TAC "pneg"))) THENL
     [SUBGOAL_THEN
       `ring_add k = ring_add(ring_of_integers(k:A ring)) /\
        ring_sub k = ring_sub(ring_of_integers k) /\
        ring_neg k = ring_neg(ring_of_integers k)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_ADD; IN_RING_IDEAL_SUB; IN_RING_IDEAL_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(subring_generated k {z:A})
          ==> x IN ring_carrier(ring_of_integers k) /\
              ring_sub k ((f:A->A) x) x IN P`
    (fun th -> UNDISCH_TAC `ring_of_integers k = subring_generated k {z:A}` THEN
               DISCH_THEN SUBST1_TAC THEN MESON_TAC[th]) THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier(ring_of_integers k)
            ==> x IN ring_carrier k /\
                f x IN ring_carrier(ring_of_integers k) /\
                f x IN ring_carrier k`
    (LABEL_TAC "car") THENL
     [MP_TAC(ASSUME
       `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring)`) THEN
      MP_TAC(ASSUME
       `IMAGE (f:A->A) (ring_carrier(ring_of_integers k)) SUBSET
        ring_carrier(ring_of_integers k)`) THEN
      SET_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [(* the generator z *)
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `x:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
        ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "car" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `ring_pow k (z:A) (p EXP n) = ring_1 k` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `ring_order k (z:A) = p EXP n`)) THEN
        ASM_SIMP_TAC[RING_POW_RING_ORDER];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow k ((f:A->A) z) (p EXP n) = ring_1 k`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
        FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub k ((f:A->A) z) z =
        ring_sub k (ring_sub k (f z) (ring_1 k)) (ring_sub k z (ring_1 k))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r (a:A) x =
          ring_sub r (ring_sub r a (ring_1 r)) (ring_sub r x (ring_1 r))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "psub" MATCH_MP_TAC THEN
      CONJ_TAC THEN USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      (* 0 is in O_k *)
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` RING_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      (* f 0 - 0 = 0 *)
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(k:A ring,k) f`)] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      (* 1 is in O_k *)
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` RING_1) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      (* f 1 - 1 = 0 *)
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(k:A ring,k) f`)] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      (* negation *)
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      USE_THEN "car" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `x:A`] RING_NEG) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
        (ASSUME `ring_homomorphism(k:A ring,k) f`)] THEN
      SUBGOAL_THEN
       `ring_sub k (ring_neg k ((f:A->A) x)) (ring_neg k x) =
        ring_neg k (ring_sub k (f x) x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r (ring_neg r a) (ring_neg r x) =
          ring_neg r (ring_sub r a (x:A))`) THEN ASM_REWRITE_TAC[];
        USE_THEN "pneg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      (* addition *)
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      USE_THEN "car" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "car" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `x:A`; `y:A`]
          RING_ADD) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(k:A ring,k) f`)] THEN
      SUBGOAL_THEN
       `ring_sub k (ring_add k ((f:A->A) x) (f y)) (ring_add k x y) =
        ring_add k (ring_sub k (f x) x) (ring_sub k (f y) y)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r (ring_add r a b) (ring_add r x y) =
          ring_add r (ring_sub r a x) (ring_sub r b (y:A))`) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "padd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      (* multiplication *)
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      USE_THEN "car" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "car" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `x:A`; `y:A`]
          RING_MUL) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(k:A ring,k) f`)] THEN
      SUBGOAL_THEN
       `ring_sub k (ring_mul k ((f:A->A) x) (f y)) (ring_mul k x y) =
        ring_add k (ring_mul k (f x) (ring_sub k (f y) y))
                   (ring_mul k y (ring_sub k (f x) x))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r (ring_mul r a b) (ring_mul r x y) =
          ring_add r (ring_mul r a (ring_sub r b y))
                     (ring_mul r y (ring_sub r a (x:A)))`) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "padd" MATCH_MP_TAC THEN
        CONJ_TAC THEN USE_THEN "pmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* The inertia group is the whole Galois group *)
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
                 `ring_of_integers k:A ring`; `P:A->bool`]
    (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                DECOMPOSITION_GROUP_RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> IMAGE (g:A->A) P SUBSET P`
  (LABEL_TAC "imsub") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(P:A->bool) SUBSET ring_carrier(ring_of_integers k)`) THEN
      MP_TAC(ASSUME `(x:A) IN P`) THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (g:A->A) x IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
      MP_TAC(ASSUME
       `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring)`) THEN
      MP_TAC(ASSUME `(x:A) IN ring_carrier(ring_of_integers k)`) THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:A->A) x = ring_add k (ring_sub k (g x) x) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `(a:A) = ring_add r (ring_sub r a x) x`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k = ring_add(ring_of_integers(k:A ring))` SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "triv" (MP_TAC o SPEC `g:A->A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "imsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  EXISTS_TAC `inverse (f:A->A) y` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]) THEN
  USE_THEN "imsub" (MP_TAC o SPEC `inverse (f:A->A)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
  MP_TAC(ASSUME `(y:A) IN P`) THEN SET_TAC[]);;

let QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM_PRIME_POWER = prove
 (`!(k:A ring) v m p n z.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        z IN ring_carrier k /\ ring_order k z = p EXP n
        ==> group_epimorphism
             (inertia_group(subfield_generated k {},k) I
                (ring_of_integers k)
                (m INTER ring_carrier(ring_of_integers k)),
              unit_group(integer_mod_ring (p EXP n)))
             (cyclotomic_character k (p EXP n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP n = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; EXP_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_HOMOMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; SUBSET; IN_IMAGE] THEN
  X_GEN_TAC `c:int` THEN DISCH_TAC THEN
  (* a global g with chi(g) = c *)
  MP_TAC(ISPECL [`k:A ring`; `p EXP n`; `z:A`]
    CYCLOTOMIC_CHARACTER_EPIMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_EPIMORPHISM_ALT; group_image; SUBSET; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `c:int` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  (* the level e = Q(z), where p is totally ramified *)
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p EXP n`] QBAR_CYCLOTOMIC_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `ring_carrier(subfield_generated k {z:A})`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL o CONJUNCT1) THEN
  MP_TAC(ISPECL [`subfield_generated k {z:A}`; `z:A`; `p:num`; `n:num`;
                 `m INTER ring_carrier
                   (ring_of_integers(subfield_generated k {z:A}))`]
    CYCLOTOMIC_FIELD_PRIME_POWER_INERTIA_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER; RING_OF_NUM_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&p:int`) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated k {z:A})`; `p:num`]
        RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED]];
    REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_TAC] THEN
  (* rho g is in I_e, which is the image of I_V *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ring_carrier(subfield_generated k {z:A})`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(subfield_generated k {z:A})`]
    QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[GROUP_EPIMORPHISM; group_image] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A` o MATCH_MP (SET_RULE
   `IMAGE (f:A->B) s = t ==> !x. x IN s ==> f x IN t`) o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?s. s IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (ring_of_integers k)
                (m INTER ring_carrier(ring_of_integers k))) /\
        (\x. if x IN ring_carrier(subfield_generated k {z:A}) then s x else x) =
        (\x. if x IN ring_carrier(subfield_generated k {z}) then g x else x)`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `s:A->A` THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  (* chi(s) = chi(g), since s z = g z *)
  SUBGOAL_THEN `(s:A->A) z = g z` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C AP_THM `z:A` o check (fun th ->
      is_eq(concl th) && is_abs(lhand(concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(s:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (ring_of_integers k) (m INTER ring_carrier(ring_of_integers k)))` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP n`; `z:A`; `s:A->A`;
                 `cyclotomic_character k (p EXP n) (g:A->A)`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM o
      check (fun th -> concl th =
        `(s:A->A) IN
         group_carrier(galois_group(subfield_generated k {},k) I)`));
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP n`; `z:A`; `g:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM o
      check (fun th -> concl th =
        `(g:A->A) IN
         group_carrier(galois_group(subfield_generated k {},k) I)`));
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT2)] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `ring_order k (z:A) = p EXP n`)) THEN
  ASM_SIMP_TAC[RING_POW_RING_ORDER]);;

let QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER = prove
 (`!(k:A ring) v m p n c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        c IN group_carrier(unit_group(integer_mod_ring (p EXP n)))
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                cyclotomic_character k (p EXP n) g = c /\
                !x. x IN ring_carrier k /\ ring_pow k x (p EXP n) = ring_1 k
                    ==> g x = ring_pow k x (num_of_int c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP n`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`;
                 `z:A`] QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM_PRIME_POWER) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `c:int` o MATCH_MP (SET_RULE
   `IMAGE (f:A->B) s = t ==> !y. y IN t ==> ?x. x IN s /\ f x = y`) o
   CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP n`; `z:A`; `g:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`I:A->A`; `subfield_generated k {}:A ring`] THEN
  UNDISCH_TAC
   `(g:A->A) IN group_carrier
      (inertia_group(subfield_generated k {},k) I
        (subring_generated k v) m)` THEN
  REWRITE_TAC[inertia_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Inertia elements with nontrivial image. Let k be an algebraic closure of  *)
(* Q, (v,m) a place over the prime p and r a representation of Gal(k/Q) over *)
(* a whose determinant is cyclotomic at p with respect to the ideal J. For p *)
(* odd, an inertia element g acting on the p-th roots of unity as x |-> x^2  *)
(* has det r(g) == 2 modulo J, so r(g) is not 1 modulo J                     *)
(* (GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1, for any proper ideal    *)
(* J). If a is local and p is nonzero in a, some inertia element has r(g) <> *)
(* 1 (GALOIS_REP_DET_CYCLOTOMIC_INERTIA_NE_1): for p = 2 take g acting on    *)
(* the 4th roots of unity as x |-> x^3, where r(g) = 1 would give -2 = 4 t   *)
(* and so 2 (1 + 2 t) = 0 with 1 + 2 t a unit. A map chi from (Z/q^n)^x to a *)
(* group that is not constantly the identity is not the identity at the      *)
(* cyclotomic character modulo q^n of some inertia element at a place over q *)
(* (QBAR_CYCLOTOMIC_INERTIA_CHARACTER_NE_1).                                 *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1 = prove
 (`!(k:A ring) (a:R ring) J (r:(A->A)->R^N^N) p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        proper_ideal a J /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        prime p /\ ~(p = 2) /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          a J r p /\
        valuation_lies_over k (v,m) p
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                ~(ring_matrix_map (ring_coset a J) (r g) =
                  ring_matrix_1 (quotient_ring a J))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[proper_ideal]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `1`;
                 `&2:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[EXP_1; NUM_OF_INT_OF_NUM] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; GSYM num_coprime] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    SUBGOAL_THEN `2 < p` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ARITH_LE]] THEN
    MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
      (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a ((r:(A->A)->R^N^N) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `galois_rep_det_cyclotomic (subfield_generated k {},k) I
      (a:R ring) J (r:(A->A)->R^N^N) p` THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
   [`1`; `g:A->A`; `2`])) THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub a (ring_1 a) (ring_matrix_det a ((r:(A->A)->R^N^N) g)) IN J`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `quotient_ring a (J:R->bool)`;
                   `ring_coset a (J:R->bool)`; `(r:(A->A)->R^N^N) g`]
      RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_MATRIX_DET_1] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_1; RING_COSET_EQ; RING_1; RING_MATRIX_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) g)) (ring_of_num a 2)
    IN J`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `J:R->bool`; `{ring_of_num (a:R ring) p}`]
      IDEAL_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 a IN (J:R->bool)` MP_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `ring_matrix_det a ((r:(A->A)->R^N^N) g)`]
     (RING_RULE
       `!r d:R. d IN ring_carrier r
                ==> ring_neg r (ring_add r (ring_sub r (ring_1 r) d)
                                  (ring_sub r d (ring_of_num r 2))) =
                    ring_1 r`)) THEN
    REWRITE_TAC[RING_MATRIX_DET] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD];
    ASM_MESON_TAC[PROPER_IDEAL]]);;

let GALOIS_REP_DET_CYCLOTOMIC_INERTIA_NE_1 = prove
 (`!(k:A ring) (a:R ring) J (r:(A->A)->R^N^N) p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        local_ring a /\ proper_ideal a J /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        prime p /\ ~(ring_of_num a p = ring_0 a) /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          a J r p /\
        valuation_lies_over k (v,m) p
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                ~(r g = ring_matrix_1 a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[proper_ideal]) THEN
  ASM_CASES_TAC `p = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC;
    MP_TAC(SPEC_ALL GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `g:A->A` THEN MATCH_MP_TAC(TAUT
     `(q ==> p) ==> (a /\ ~p ==> a /\ ~q)`) THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `2`; `2`;
                 `&3:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; GSYM num_coprime] THEN
    SIMP_TAC[COPRIME_PRIMEPOW; PRIME_2; ARITH_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
      (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC
   `galois_rep_det_cyclotomic (subfield_generated k {},k) I
      (a:R ring) J (r:(A->A)->R^N^N) 2` THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
   [`2`; `g:A->A`; `3`])) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
  SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_NUM; ring_divides;
           RING_SUB; RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_unit a
     (ring_add a (ring_1 a) (ring_mul a (ring_of_num a 2) (t:R)))`
  MP_TAC THENL
   [MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul a (ring_of_num a 2) (t:R) IN J` MP_TAC THENL
     [ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]; ALL_TAC] THEN
    ASM_SMT_TAC[PROPER_IDEAL_UNIT; IN_DISJOINT; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `~(ring_of_num a 2 = ring_0 (a:R ring))` THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_mul a (ring_add a (ring_1 a) (ring_mul a (ring_of_num a 2) t)) w =
    ring_1 (a:R ring)` THEN
  UNDISCH_TAC
   `ring_sub a (ring_1 a) (ring_of_num a 3) =
    ring_mul a (ring_of_num a (2 EXP 2)) (t:R)` THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPECL [`a:R ring`; `t:R`; `w:R`] (RING_RULE
   `!r t w:R.
      t IN ring_carrier r /\ w IN ring_carrier r
      ==> ring_sub r (ring_1 r) (ring_of_num r 3) =
          ring_mul r (ring_of_num r 4) t
          ==> ring_mul r (ring_add r (ring_1 r)
                            (ring_mul r (ring_of_num r 2) t)) w =
              ring_1 r
          ==> ring_of_num r 2 = ring_0 r`)) THEN
  ASM_REWRITE_TAC[]);;
