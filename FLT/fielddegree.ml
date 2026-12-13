(* ========================================================================= *)
(* Degree facts for finite field extensions.                                 *)
(* An extension of prime degree with a non-identity automorphism is Galois,  *)
(* and that automorphism has order the degree and generates the Galois       *)
(* group (PRIME_DEGREE_GALOIS_GENERATOR); an extension whose degree is       *)
(* coprime to the exponential characteristic q (q = 1 in characteristic 0,   *)
(* q = p in characteristic p) is separable                                   *)
(* (COPRIME_DEGREE_SEPARABLE_EXTENSION). If b is a finite type algebra over  *)
(* a, m is a maximal ideal of a with finite residue ring and p is a maximal  *)
(* ideal of b over m, then b/p is finite: by the Zariski lemma it is a       *)
(* finite extension of the finite field a/m                                  *)
(* (FINITE_TYPE_MAXIMAL_QUOTIENT_FINITE).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Library/galois.ml";;
needs "Algebra/nullstellensatz.ml";;


let FINITE_TYPE_MAXIMAL_QUOTIENT_FINITE =
  let rfac = prove
   (`!r s t (h:A->B) (k:B->C).
          ring_homomorphism (r,s) h /\ ring_homomorphism (s,t) k /\
          finite_type_algebra (r,t) (k o h)
          ==> finite_type_algebra (s,t) k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:C->bool`
        STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:C->bool` THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_SUPERSET] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `(s:C->bool) SUBSET t ==> s UNION b SUBSET t UNION b`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER])
  and feq = prove
   (`!r s (h:A->B) h'.
          finite_type_algebra (r,s) h /\
          (!x. x IN ring_carrier r ==> h' x = h x)
          ==> finite_type_algebra (r,s) h'`,
    REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_EQ]; ALL_TAC] THEN
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `IMAGE (h':A->B) (ring_carrier r) = IMAGE h (ring_carrier r)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_REWRITE_TAC[]) in
  prove
 (`!(a:A ring) (b:B ring) (h:A->B) (m:A->bool) (p:B->bool).
        maximal_ideal a m /\ FINITE(ring_carrier(quotient_ring a m)) /\
        finite_type_algebra (a,b) h /\ maximal_ideal b p /\
        IMAGE h m SUBSET p
        ==> FINITE(ring_carrier(quotient_ring b p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal a (m:A->bool) /\ ring_ideal b (p:B->bool)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(a,b) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_type_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(a,quotient_ring b p) (ring_coset b p o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `b:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `quotient_ring b (p:B->bool)`; `m:A->bool`;
                 `ring_coset b p o (h:A->B)`] QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier a /\ (h:A->B) x IN p` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; FUN_IN_IMAGE];
           ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier b` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `finite_type_algebra
      (quotient_ring a (m:A->bool),quotient_ring b (p:B->bool))
                        (g:(A->bool)->(B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC rfac THEN EXISTS_TAC `a:A ring` THEN
    EXISTS_TAC `ring_coset a (m:A->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC feq THEN EXISTS_TAC `ring_coset b p o (h:A->B)` THEN
    ASM_SIMP_TAC[FINITE_TYPE_ALGEBRA_QUOTIENT_RING; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(quotient_ring a (m:A->bool)) /\ field(quotient_ring b (p:B->bool))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring a (m:A->bool)`; `quotient_ring b (p:B->bool)`;
                 `g:(A->bool)->(B->bool)`] ZARISKI_LEMMA) THEN
  ASM_REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring a (m:A->bool)`;
                 `algebra_module (quotient_ring a (m:A->bool),
                    quotient_ring b (p:B->bool)) (g:(A->bool)->(B->bool))`]
         CARD_MODULE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;
