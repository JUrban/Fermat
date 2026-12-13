(* ========================================================================= *)
(* The first inequality of global class field theory for a cyclic extension: *)
(* for a Galois extension l/k of number fields with cyclic group G, the norm *)
(* index [I_k : k^x N(I_l)] is finite and divisible by [l:k]                 *)
(* (NUMBER_FIELD_FIRST_INEQUALITY). The index is the order of the quotient   *)
(* of the units of adele_ring k by the product (group_setmul) of             *)
(* principal_ideles k and the image of idelic_norm (k,l) h of                *)
(* FLT/adele_basechange.ml. The route is the Herbrand quotient. The idele    *)
(* class group C_l = I_l/l^x has h(C_l) = [l:k]                              *)
(* (IDELE_CLASS_GROUP_TATE_COHOMOLOGY of FLT/sidele_cohomology.ml), and      *)
(* H^0_T(G, C_l) is isomorphic to I_k/k^x N(I_l). The ideles of k map to     *)
(* those of l by adele_transport (k,l) h of FLT/adele_galois.ml, and the     *)
(* file adds no constants.                                                   *)
(*                                                                           *)
(* Section 1 has the base change of adeles. For a ring homomorphism h : k -> *)
(* l of number fields, adele_transport (k,l) h sends z at the infinite       *)
(* places to g |-> z(g o h), and at a nonzero prime Q of O_l it takes the    *)
(* component at the contraction p = h^-1(Q), a nonzero prime with h(p) in Q, *)
(* into L_Q by the monomorphism K_p -> L_Q of the completions, which extends *)
(* the map of the completed integers (FINITE_ADELE_BASECHANGE_LOCAL). It is  *)
(* a ring homomorphism of the finite adeles                                  *)
(* (RING_HOMOMORPHISM_FINITE_ADELE_BASECHANGE, by                            *)
(* RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE: only finitely many    *)
(* primes lie above the primes where an adele is not integral). Both         *)
(* transports are monomorphisms with images fixed by galois_group(k,l) h     *)
(* (INFINITE_ADELE_BASECHANGE, as every complex embedding of k extends to l; *)
(* FINITE_ADELE_BASECHANGE, as there are primes above every p and the Galois *)
(* group permutes the completions compatibly,                                *)
(* ADIC_COMPLETION_FIELD_HOM_GALOIS). So adele_transport (k,l) h is a ring   *)
(* monomorphism A_k -> A_l compatible with the diagonal maps, with           *)
(* Galois-fixed image (ADELE_BASECHANGE).                                    *)
(* With the topologies, adele_transport (k,l) h is a closed embedding of the *)
(* idele groups (IDELE_BASECHANGE_CLOSED_EMBEDDING). At the infinite places  *)
(* this is INFINITE_IDELE_BASECHANGE_CLOSED_EMBEDDING; on the finite ideles  *)
(* it is the restricted product of the closed embeddings K_p -> L_Q of the   *)
(* completions (ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING) on the units,    *)
(* reindexed along the contraction Q |-> p, with finitely many Q above each  *)
(* p (FINITE_IDELE_BASECHANGE_CLOSED_EMBEDDING).                             *)
(*                                                                           *)
(* Section 2 is Galois descent, for l/k Galois. A Galois-fixed infinite      *)
(* adele of l is constant on the extensions of each embedding of k, on which *)
(* G acts transitively                                                       *)
(* (GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL), so it is a base   *)
(* change (INFINITE_ADELE_BASECHANGE_FIXED). At a prime Q above p the        *)
(* decomposition group is the Galois group of L_Q/K_p                        *)
(* (NUMBER_FIELD_COMPLETION_GALOIS of FLT/sidele_cohomology.ml), so a fixed  *)
(* component lies in K_p (FIXED_FIELD_GALOIS_GROUP), and G permutes the      *)
(* primes above p transitively (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE). An    *)
(* element of K_p whose image in L_Q is an integral unit is an integral unit *)
(* (ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT, by                              *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION). So every Galois-fixed      *)
(* finite idele of l is the base change of a finite idele of k               *)
(* (FINITE_IDELE_BASECHANGE_FIXED), and likewise for ideles                  *)
(* (IDELE_BASECHANGE_FIXED). An adele of k whose base change is principal is *)
(* principal (PRINCIPAL_IDELES_BASECHANGE: if the base change is adele_map l *)
(* y then y is fixed by G, so it comes from k), so the base change of b is   *)
(* principal iff b is (PRINCIPAL_IDELES_BASECHANGE_EQ).                      *)
(*                                                                           *)
(* Section 3 identifies the idelic norm with the Galois norm. At a prime P   *)
(* of O_l above p, the product of the conjugates of u in L_P under the       *)
(* decomposition group is the image of the local norm of u from L_P to K_p   *)
(* (NUMBER_FIELD_COMPLETION_NORM_PRODUCT, from the Library's                 *)
(* ALGEBRA_TRACE_NORM_GALOIS). G is the disjoint union of the sets {f | f(P) *)
(* = Q} over the primes P above p, each a coset of the decomposition group   *)
(* of P, so the product over G of the components at Q of the conjugates of a *)
(* finite adele w is the image in L_Q of the component at p of               *)
(* finite_idelic_norm (k,l) h w (FINITE_IDELE_GALOIS_NORM_COMPONENT). At an  *)
(* embedding g of l the products over G and over the extensions of g o h to  *)
(* l agree (INFINITE_IDELE_GALOIS_NORM_COMPONENT). So the norm of the        *)
(* G-module of ideles, the product of the conjugates (group_module_norm of   *)
(* Library/group_cohomology.ml), is the base change of the idelic norm       *)
(* (IDELE_GALOIS_NORM).                                                      *)
(*                                                                           *)
(* Section 4 has the invariant idele classes, for G cyclic with generator s. *)
(* If the class of an idele x is fixed, then s(x)/x is a principal idele     *)
(* adele_map l c. The product of the conjugates of s(x)/x telescopes         *)
(* (RING_PRODUCT_GROUP_TRANSLATION), so c has norm 1 and c = b/s(b) for a    *)
(* unit b of l by Hilbert 90 (the Library's HILBERT_90_CYCLIC). Then the     *)
(* product of x and the principal idele of b is fixed, hence a base change,  *)
(* so x is the base change of an idele of k times a principal idele          *)
(* (IDELE_CLASS_INVARIANT). So the G-invariants of the quotient module C_l   *)
(* are the classes of the base changes of the ideles of k                    *)
(* (IDELE_CLASS_INVARIANTS).                                                 *)
(*                                                                           *)
(* Section 5 computes H^0_T(G, C_l). The norm of the module C_l sends the    *)
(* class of y to the class of the base change of its idelic norm, so its     *)
(* image is the set of these classes (IDELE_CLASS_NORMS, by                  *)
(* IDELE_GALOIS_NORM and GROUP_MODULE_HOMOMORPHISM_NORM for the quotient     *)
(* map), and the class of the base change of an idele a of k is such a norm  *)
(* class iff a lies in k^x N(I_l) (IDELE_CLASS_NORM_KERNEL, by               *)
(* PRINCIPAL_IDELES_BASECHANGE_EQ and the injectivity of base change). So a  *)
(* |-> the class of its base change maps I_k onto the invariants, the norm   *)
(* classes pull back to k^x N(I_l), and the first isomorphism theorem gives  *)
(* H^0_T(G, C_l) isomorphic to I_k/k^x N(I_l)                                *)
(* (IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT). Section 6 combines this    *)
(* with |H^0_T(G, C_l)| = [l:k] |H^-1_T(G, C_l)|                             *)
(* (NUMBER_FIELD_FIRST_INEQUALITY).                                          *)
(*                                                                           *)
(* The file loads FLT/sidele_cohomology.ml.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

needs "FLT/sidele_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Base change of adeles. For a homomorphism h : k -> l of number fields,    *)
(* adele_transport (k,l) h is a ring monomorphism of the adeles, compatible  *)
(* with the diagonal maps, with image fixed by the Galois group              *)
(* (ADELE_BASECHANGE).                                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_BASECHANGE_LOCAL = prove
 (`!k l (h:A->B) Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> prime_ideal (ring_of_integers k)
             {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} /\
            ~({a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} =
              {ring_0 k}) /\
            IMAGE h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}
            SUBSET Q /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k)
               {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q) /\
            !y. y IN ring_carrier(adic_completion_ring (ring_of_integers k)
                      {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q})
                ==> adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h
                     {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k)
                         {a | a IN ring_carrier(ring_of_integers k) /\
                              h a IN Q})
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k)
                               {a | a IN ring_carrier(ring_of_integers k) /\
                                    h a IN Q}) a} y) =
                    ring_fractionate
                      (adic_completion_ring (ring_of_integers l) Q)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) Q) a}
                     (adic_completion_ring_hom (ring_of_integers l) Q h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->
      B) a IN Q}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers k:A ring) p)`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers l:B ring) Q)`;
                 `adic_completion_field_hom
                   (ring_of_integers k:A ring,ring_of_integers l:B ring)
                   h p Q`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  REWRITE_TAC[adic_completion_field_hom] THEN SIMP_TAC[]);;

let RING_HOMOMORPHISM_FINITE_ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_homomorphism
             (finite_adele_ring(ring_of_integers k),
              finite_adele_ring(ring_of_integers l))
             (finite_adele_transport
               (ring_of_integers k,ring_of_integers l) h)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [finite_adele_ring] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE o snd) THEN
  REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; finite_adele_transport;
                RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o
       MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1)))) THEN
    MP_TAC(ISPECL
     [`\P. fraction_ring(adic_completion_ring (ring_of_integers k)
                          (P:A->bool))`;
      `{P | prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0(ring_of_integers k):A})}`;
      `\P. IMAGE (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) (P:A->bool))
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) a})
                 (ring_carrier(adic_completion_ring (ring_of_integers k) P))`;
      `p:A->bool`] RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM finite_adele_ring; RING_OF_INTEGERS] THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
    REWRITE_TAC[o_THM; finite_adele_transport; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\p. {Q | prime_ideal (ring_of_integers l) Q /\
                              IMAGE (h:A->B) p SUBSET Q})
                    {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k}) /\
                         ~(x p IN
                           IMAGE (ring_fractionate
                                   (adic_completion_ring
                                     (ring_of_integers k) p)
                                   {a | ring_regular
                                         (adic_completion_ring
                                           (ring_of_integers k) p) a})
                                 (ring_carrier(adic_completion_ring
                                   (ring_of_integers k) p)))})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    STRIP_TAC THEN EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(finite_adele_transport (ring_of_integers k,ring_of_integers l)
         (h:A->B) x Q IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                      a})
              (ring_carrier(adic_completion_ring (ring_of_integers l) Q)))` THEN
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers k) (p:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `p:A->bool`; `Q:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_HOMOMORPHISM_RING_OF_INTEGERS]]);;

let INFINITE_ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism(infinite_adele_ring k,infinite_adele_ring l)
                             (infinite_adele_transport (k,l) h) /\
            !f z. f IN group_carrier(galois_group(k,l) h)
                  ==> infinite_adele_transport (l,l) f
                       (infinite_adele_transport (k,l) h z) =
                      infinite_adele_transport (k,l) h z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_monomorphism; RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
                 INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:(A->complex)->complex`; `w:(A->complex)->complex`]
    THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(z:(A->complex)->complex) IN
       cartesian_product (complex_embeddings k) (\g. (:complex))`;
      `(w:(A->complex)->complex) IN
       cartesian_product (complex_embeddings k) (\g. (:complex))`] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_UNIV] THEN
    REPEAT DISCH_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `e:A->complex` THEN
    ASM_CASES_TAC `(e:A->complex) IN complex_embeddings k` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `e:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                  IN_ELIM_THM]] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:B->complex) IN complex_embeddings l /\
                  RESTRICTION (ring_carrier k) (g o (h:A->B)) = e`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `a:A` THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:B->complex`) THEN
    ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_COMPOSE] THEN AP_THM_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_TRANSPORT_EQ THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [IN_GALOIS_GROUP])]);;

let FINITE_ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism
             (finite_adele_ring(ring_of_integers k),
              finite_adele_ring(ring_of_integers l))
             (finite_adele_transport (ring_of_integers k,ring_of_integers l)
                                     h) /\
            (!x. x IN ring_carrier k
                 ==> finite_adele_transport
                      (ring_of_integers k,ring_of_integers l) h
                      (finite_adele_map (ring_of_integers k,k) I x) =
                     finite_adele_map (ring_of_integers l,l) I (h x)) /\
            (!f x. f IN group_carrier(galois_group(k,l) h) /\
                   x IN ring_carrier(finite_adele_ring(ring_of_integers k))
                   ==> finite_adele_transport
                        (ring_of_integers l,ring_of_integers l) f
                        (finite_adele_transport
                          (ring_of_integers k,ring_of_integers l) h x) =
                       finite_adele_transport
                        (ring_of_integers k,ring_of_integers l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
          ==> finite_adele_transport (ring_of_integers k,ring_of_integers l)
               h x Q =
              adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}
               Q (x {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q})`
  (LABEL_TAC "comp") THENL
   [SIMP_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
             RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_monomorphism; RING_HOMOMORPHISM_FINITE_ADELE_BASECHANGE]
    THEN
    MAP_EVERY X_GEN_TAC
     [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k:A})`
    THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `finite_adele_transport (ring_of_integers k,ring_of_integers l)
       (h:A->B) x =
      finite_adele_transport (ring_of_integers k,ring_of_integers l) h y` THEN
    DISCH_THEN(MP_TAC o C AP_THM `Q:B->bool`) THEN
    USE_THEN "comp" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_monomorphism")) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
    THEN ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                         RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f:B->B`; `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_isomorphism(ring_of_integers l,ring_of_integers l) (f:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `P = {b | b IN ring_carrier(ring_of_integers l) /\
                       (f:B->B) b IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
                 `finite_adele_transport (ring_of_integers k,ring_of_integers l)
                   (h:A->B) x`; `P:B->bool`; `Q:B->bool`]
    FINITE_ADELE_GALOIS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "comp" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN P} =
    {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}`
  SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier(ring_of_integers k)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:B->B)((h:A->B) a) = h a /\
                  h a IN ring_carrier(ring_of_integers l)`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_HOMOMORPHISM_RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_GALOIS THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "P" THEN EXPAND_TAC "p" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_HOMOMORPHISM_RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:B->B)((h:A->B) a) = h a` (fun th -> ASM_REWRITE_TAC[th])
    THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    UNDISCH_TAC
     `x IN ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[]]);;

let ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism(adele_ring k,adele_ring l)
                             (adele_transport (k,l) h) /\
            (!x. x IN ring_carrier k
                 ==> adele_transport (k,l) h (adele_map k x) =
                     adele_map l (h x)) /\
            (!f x. f IN group_carrier(galois_group(k,l) h) /\
                   x IN ring_carrier(adele_ring k)
                   ==> adele_transport (l,l) f (adele_transport (k,l) h x) =
                       adele_transport (k,l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INFINITE_ADELE_BASECHANGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; ADELE_TRANSPORT_PAIRED;
                    RING_HOMOMORPHISM_PAIRED2; ETA_AX];
    REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS;
                adele_transport; PAIR_EQ] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[adele_map; adele_transport; PAIR_EQ;
                 INFINITE_ADELE_TRANSPORT_MAP];
    REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[adele_transport; PAIR_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Base change of ideles as a closed embedding. For a homomorphism h : k ->  *)
(* l of number fields, adele_transport (k,l) h is a closed embedding of the  *)
(* idele groups (IDELE_BASECHANGE_CLOSED_EMBEDDING). On the finite ideles it *)
(* is a map of restricted products that reindexes along the contraction of   *)
(* primes; three generic facts on such maps come first. A map of restricted  *)
(* products that reindexes along p, with the component f j at j, is          *)
(* continuous when p has finite fibres, each f j is continuous and maps      *)
(* u(p j) into u' j: CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX with          *)
(* injectivity and onto replaced by finite fibres.                           *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE = prove
 (`!k (tops:K->A topology) u k' (tops':L->B topology) u' (p:L->K) (f:L->A->B).
        (!j. j IN k' ==> p j IN k) /\
        (!i. i IN k ==> FINITE {j | j IN k' /\ p j = i}) /\
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        (!j. j IN k'
             ==> open_in (tops' j) (u' j) /\
                 continuous_map (tops(p j),tops' j) (f j) /\
                 (!x. x IN u(p j) ==> f j x IN u' j))
        ==> continuous_map (restricted_product_topology k tops u,
                            restricted_product_topology k' tops' u')
                           (\x. RESTRICTION k' (\j. f j (x(p j))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r /\ s) <=>
                   (p ==> q) /\ (p ==> r) /\ (p ==> s)`;
              FORALL_AND_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN k'
        ==> continuous_map
             (restricted_product_topology k (tops:K->A topology) u,
              (tops':L->B topology) j)
             (\x. (f:L->A->B) j (x((p:L->K) j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. (f:L->A->B) j (x((p:L->K) j))) = f j o (\x:K->A. x(p j))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(tops:K->A topology) ((p:L->K) j)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x j. x IN topspace(restricted_product_topology k (tops:K->A topology) u) /\
          j IN k'
          ==> (f:L->A->B) j (x((p:L->K) j)) IN
              topspace((tops':L->B topology) j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (restricted_product_topology k (tops:K->A topology) u,
                      (tops':L->B topology) j)
                     (\x. (f:L->A->B) j (x((p:L->K) j)))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[continuous_map] THEN
    DISCH_THEN(MP_TAC o SPEC `x:K->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_TOPOLOGY_SUBBASE THEN
  EXISTS_TAC
   `{cartesian_product k' v | v |
     (!j. j IN k' ==> open_in ((tops':L->B topology) j) (v j)) /\
     FINITE {j | j IN k' /\ ~(v j = (u':L->B->bool) j)}}` THEN
  EXISTS_TAC
   `{y | y IN cartesian_product k' (\j. topspace((tops':L->B topology) j)) /\
         FINITE {j | j IN k' /\ ~((y:L->B) j IN (u':L->B->bool) j)}}` THEN
  CONJ_TAC THENL [REWRITE_TAC[restricted_product_topology]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{j | j IN k' /\
           (p:L->K) j IN {i | i IN k /\ ~((x:K->A) i IN u i)}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(x:K->A) IN topspace(restricted_product_topology k tops u)` THEN
        SIMP_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `j:L` THEN
      ASM_CASES_TAC `(j:L) IN k'` THEN ASM_SIMP_TAC[RESTRICTION] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `v:L->B->bool` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:K->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN k' ==> (f:L->A->B) j ((a:K->A)((p:L->K) j)) IN (v:L->B->bool) j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `RESTRICTION k' (\j. (f:L->A->B) j ((a:K->A)((p:L->K) j))) IN
      cartesian_product k' (v:L->B->bool)` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `j:L` o CONJUNCT2) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                       cartesian_product] (ASSUME
   `(a:K->A) IN topspace(restricted_product_topology k tops u)`)) THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `iset = IMAGE (p:L->K) {j | j IN k' /\ ~((v:L->B->bool) j = u' j)} UNION
           {i | i IN k /\ ~((a:K->A) i IN u i)}` THEN
  ABBREV_TAC `jset = {j | j IN k' /\ (p:L->K) j IN iset}` THEN
  SUBGOAL_THEN `FINITE(iset:K->bool) /\ iset SUBSET k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "iset" THEN
    REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(jset:L->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "jset" THEN MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(iset:K->bool) SUBSET k` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (restricted_product_topology k (tops:K->A topology) u)
     (cartesian_product k
       (\i. if i IN iset then topspace(tops i) else u i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `iset:K->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `INTERS
     (cartesian_product k
       (\i. if i IN iset then topspace((tops:K->A topology) i) else u i) INSERT
      IMAGE (\j. {x | x IN topspace(restricted_product_topology k tops u) /\
                      (f:L->A->B) j (x((p:L->K) j)) IN (v:L->B->bool) j})
            jset)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTERS THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:L) IN k'` ASSUME_TAC THENL
     [UNDISCH_TAC `(j:L) IN jset` THEN EXPAND_TAC "jset" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `(tops':L->B topology) j` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~((i:K) IN iset)` THEN EXPAND_TAC "iset" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      X_GEN_TAC `j:L` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(j:L) IN k'` ASSUME_TAC THENL
       [UNDISCH_TAC `(j:L) IN jset` THEN EXPAND_TAC "jset" THEN
        SIMP_TAC[IN_ELIM_THM];
        ASM_SIMP_TAC[]]];
    REWRITE_TAC[SUBSET; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:K->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:K->A) IN topspace(restricted_product_topology k tops u)`
    ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `(j:L) IN jset` THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((p:L->K) j IN iset)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((j:L) IN jset)` THEN EXPAND_TAC "jset" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:L->B->bool) j = u' j` SUBST1_TAC THENL
     [UNDISCH_TAC `~((p:L->K) j IN iset)` THEN EXPAND_TAC "iset" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:K->A)((p:L->K) j) IN u(p j)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:K->A) IN cartesian_product k
          (\i. if i IN iset then topspace((tops:K->A topology) i)
               else u i)` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(p:L->K) j` o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The reindexing map of restricted products along an onto p with finite     *)
(* fibres, with an embedding f j at j that maps exactly u(p j) into u' j, is *)
(* an embedding.                                                             *)
(* ------------------------------------------------------------------------- *)

let EMBEDDING_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE = prove
 (`!k (tops:K->A topology) u k' (tops':L->B topology) u'
          (p:L->K) (f:L->A->B).
        (!j. j IN k' ==> p j IN k) /\
        (!i. i IN k ==> ?j. j IN k' /\ p j = i) /\
        (!i. i IN k ==> FINITE {j | j IN k' /\ p j = i}) /\
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        (!j. j IN k'
             ==> open_in (tops' j) (u' j) /\
                 embedding_map (tops(p j),tops' j) (f j) /\
                 (!x. x IN topspace(tops(p j))
                      ==> (f j x IN u' j <=> x IN u(p j))))
        ==> embedding_map (restricted_product_topology k tops u,
                           restricted_product_topology k' tops' u')
                          (\x. RESTRICTION k' (\j. f j (x(p j))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r /\ s) <=>
                   (p ==> q) /\ (p ==> r) /\ (p ==> s)`;
              FORALL_AND_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
 `!x i. x IN topspace(restricted_product_topology k (tops:K->A topology) u)
        ==> (i IN k ==> (x:K->A) i IN topspace(tops i)) /\
            (~(i IN k) ==> x i = ARB)`
 ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
                IN_ELIM_THM; EXTENSIONAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
 `!j U. j IN k' /\ open_in ((tops:K->A topology) ((p:L->K) j)) U
        ==> ?W. open_in ((tops':L->B topology) j) W /\
                !z. z IN topspace(tops(p j))
                    ==> ((f:L->A->B) j z IN W <=> z IN U)`
 ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `homeomorphic_map ((tops:K->A topology) ((p:L->K) j),
        subtopology ((tops':L->B topology) j)
         (IMAGE ((f:L->A->B) j) (topspace(tops(p j))))) (f j)`
    ASSUME_TAC THENL [ASM_SMT_TAC[embedding_map]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_INJECTIVE_MAP) THEN
    FIRST_ASSUM(MP_TAC o SPEC `U:A->bool` o
      MATCH_MP HOMEOMORPHIC_MAP_OPENNESS_EQ) THEN
    ASM_REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `(f:L->A->B) j z IN IMAGE (f j) U` MP_TAC THENL
       [ASM_REWRITE_TAC[IN_INTER] THEN REWRITE_TAC[IN_IMAGE] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET]];
      SUBGOAL_THEN `(f:L->A->B) j z IN IMAGE (f j) U` MP_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE];
        ASM_REWRITE_TAC[IN_INTER] THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
 `embedding_map
   (restricted_product_topology k (tops:K->A topology) u,
    subtopology (restricted_product_topology k' (tops':L->B topology) u')
     (IMAGE (\x. RESTRICTION k' (\j. (f:L->A->B) j (x((p:L->K) j))))
            (topspace(restricted_product_topology k tops u))))
   (\x. RESTRICTION k' (\j. f j (x(p j))))`
 MP_TAC THENL [ALL_TAC; SIMP_TAC[EMBEDDING_MAP_IN_SUBTOPOLOGY]] THEN
 MATCH_MP_TAC INJECTIVE_OPEN_IMP_EMBEDDING_MAP THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET_REFL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE THEN
    ASM_SIMP_TAC[EMBEDDING_IMP_CONTINUOUS_MAP] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET];
    REWRITE_TAC[open_map] THEN
    X_GEN_TAC `U:(K->A)->bool` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`;
                   `U:(K->A)->bool`] OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:K->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(x:K->A) IN topspace(restricted_product_topology k tops u)`
    ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN k ==> (x:K->A) i IN (v:K->A->bool) i`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(x:K->A) IN cartesian_product k (v:K->A->bool)` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?W. !j. j IN k'
              ==> open_in ((tops':L->B topology) j) (W j) /\
                  ((v:K->A->bool) ((p:L->K) j) = u(p j) ==> W j = u' j) /\
                  !z. z IN topspace((tops:K->A topology) (p j))
                      ==> ((f:L->A->B) j z IN W j <=> z IN v(p j))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(v:K->A->bool) ((p:L->K) j) = u(p j)` THENL
       [EXISTS_TAC `(u':L->B->bool) j` THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o SPECL [`j:L`; `(v:K->A->bool) ((p:L->K) j)`]) THEN
        ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `cartesian_product k' (W:L->B->bool) INTER
      IMAGE (\x. RESTRICTION k' (\j. (f:L->A->B) j (x((p:L->K) j))))
            (topspace(restricted_product_topology k (tops:K->A topology) u))`
    THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      EXISTS_TAC `cartesian_product k' (W:L->B->bool)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `UNIONS {{j | j IN k' /\ (p:L->K) j = i} |
                i IN {i | i IN k /\ ~((v:K->A->bool) i = u i)}}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNIONS] THEN
        ASM_SIMP_TAC[FORALL_IN_GSPEC; SIMPLE_IMAGE; FORALL_IN_IMAGE;
                     FINITE_IMAGE; IN_ELIM_THM];
        REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        X_GEN_TAC `j:L` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(p:L->K) j IN k` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:K->A` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_INTER] THEN
      ONCE_REWRITE_TAC[IMP_CONJ_ALT] THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:K->A` THEN DISCH_TAC THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z:K->A` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `cartesian_product k (v:K->A->bool) SUBSET U` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN `RESTRICTION k (z:K->A) = z` (SUBST1_TAC o SYM) THENL
       [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[RESTRICTION] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT]] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?j. j IN k' /\ (p:L->K) j = i` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      SUBGOAL_THEN
       `(z:K->A) ((p:L->K) j) IN topspace((tops:K->A topology) (p j))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SMT_TAC[]]];
    (let rpa = ASSUME
    `!x i. x IN topspace(restricted_product_topology k (tops:K->A topology) u)
           ==> (i IN k ==> (x:K->A) i IN topspace(tops i)) /\
               (~(i IN k) ==> x i = ARB)`
   and rpx = ASSUME
    `(x:K->A) IN topspace(restricted_product_topology k (tops:K->A topology) u)`
   and rpy = ASSUME
    `(y:K->A) IN topspace(restricted_product_topology k (tops:K->A topology) u)`
   in
     MAP_EVERY X_GEN_TAC [`x:K->A`; `y:K->A`] THEN STRIP_TAC THEN
     BETA_TAC THEN EQ_TAC THENL
      [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
     GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
     ASM_CASES_TAC `(i:K) IN k` THENL
      [ALL_TAC;
       REWRITE_TAC[MP (CONJUNCT2 (MP (SPECL [`x:K->A`; `i:K`] rpa) rpx))
                      (ASSUME `~((i:K) IN k)`);
                   MP (CONJUNCT2 (MP (SPECL [`y:K->A`; `i:K`] rpa) rpy))
                      (ASSUME `~((i:K) IN k)`)]] THEN
     X_CHOOSE_THEN `j:L`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))
     (MP (SPEC `i:K` (ASSUME `!i. i IN k ==> ?j. j IN k' /\ (p:L->K) j = i`))
         (ASSUME `(i:K) IN k`)) THEN
     ASSUME_TAC(MATCH_MP HOMEOMORPHIC_IMP_INJECTIVE_MAP
     (REWRITE_RULE[embedding_map]
       (MP (SPEC `j:L` (ASSUME
             `!j. j IN k'
                  ==> embedding_map ((tops:K->A topology) ((p:L->K) j),
                                     (tops':L->B topology) j) ((f:L->A->B) j)`))
           (ASSUME `(j:L) IN k'`)))) THEN
     FIRST_X_ASSUM(MP_TAC o C AP_THM `j:L`) THEN
     REWRITE_TAC[RESTRICTION; ASSUME `(j:L) IN k'`] THEN
     MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
      [ACCEPT_TAC(MP (CONJUNCT1 (MP (SPECL [`x:K->A`; `(p:L->K) j`] rpa)
                                    rpx)) (ASSUME `(p:L->K) j IN k`));
       ACCEPT_TAC(MP (CONJUNCT1 (MP (SPECL [`y:K->A`; `(p:L->K) j`] rpa)
                                    rpy)) (ASSUME `(p:L->K) j IN k`))])]);;

(* ------------------------------------------------------------------------- *)
(* The reindexing map of restricted products of the lemma above has a closed *)
(* image when the factors tops i are Hausdorff and each f j has a closed     *)
(* image.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CLOSED_IN_RESTRICTED_PRODUCT_REINDEX_FINITE = prove
 (`!k (tops:K->A topology) u k' (tops':L->B topology) u'
          (p:L->K) (f:L->A->B).
        (!j. j IN k' ==> p j IN k) /\
        (!i. i IN k ==> ?j. j IN k' /\ p j = i) /\
        (!i. i IN k ==> FINITE {j | j IN k' /\ p j = i}) /\
        (!i. i IN k ==> open_in (tops i) (u i) /\ hausdorff_space (tops i)) /\
        (!j. j IN k'
             ==> open_in (tops' j) (u' j) /\
                 embedding_map (tops(p j),tops' j) (f j) /\
                 closed_in (tops' j) (IMAGE (f j) (topspace(tops(p j)))) /\
                 (!x. x IN topspace(tops(p j))
                      ==> (f j x IN u' j <=> x IN u(p j))))
        ==> closed_in (restricted_product_topology k' tops' u')
             (IMAGE (\x. RESTRICTION k' (\j. f j (x(p j))))
                    (topspace(restricted_product_topology k tops u)))`,
  let rcsk = ASSUME
   `!j. j IN k'
        ==> (a:L->A) j IN topspace((tops:K->A topology) ((p:L->K) j)) /\
            (y:L->B) j = (f:L->A->B) j (a j)` in
  let rcp1 = ASSUME `!j. j IN k' ==> (p:L->K) j IN k` in
  let rchk = ASSUME `!i. i IN k ==> hausdorff_space((tops:K->A topology) i)` in
  let rcem = ASSUME
   `!j U. j IN k' /\ open_in ((tops:K->A topology) ((p:L->K) j)) U
          ==> ?W. open_in ((tops':L->B topology) j) W /\
                  !z. z IN topspace(tops(p j))
                      ==> ((f:L->A->B) j z IN W <=> z IN U)` in
  let rcrk = ASSUME
   `!x i. x IN topspace(restricted_product_topology k (tops:K->A topology) u)
          ==> (i IN k ==> (x:K->A) i IN topspace(tops i)) /\
              (~(i IN k) ==> x i = ARB)` in
  let rcrk2 = ASSUME
   `!z j. z IN topspace(restricted_product_topology k' (tops':L->B topology) u')
          ==> (j IN k' ==> (z:L->B) j IN topspace(tops' j)) /\
              (~(j IN k') ==> z j = ARB)` in
  let rcsec = ASSUME
   `!i. i IN k ==> (s:K->L) i IN k' /\ (p:L->K) (s i) = i` in
  let rca5 = ASSUME
   `!j. j IN k'
        ==> !x. x IN topspace((tops:K->A topology) ((p:L->K) j))
                ==> ((f:L->A->B) j x IN (u':L->B->bool) j <=> x IN u(p j))` in
  let rcj1 = ASSUME `(j1:L) IN k'` and rcj2 = ASSUME `(j2:L) IN k'` in
  let rcpp = ASSUME `(p:L->K) j1 = p j2` in
  let rch1 = CONJUNCT1(MP (SPEC `j1:L` rcsk) rcj1) in
  let rch2a = CONJUNCT1(MP (SPEC `j2:L` rcsk) rcj2) in
  let rch2 = REWRITE_RULE[SYM rcpp] rch2a in
  let rcw1 = ASSUME
   `!z. z IN topspace((tops:K->A topology) ((p:L->K) j1))
        ==> ((f:L->A->B) j1 z IN W1 <=> z IN U1)` in
  let rcw2 = ASSUME
   `!z. z IN topspace((tops:K->A topology) ((p:L->K) j2))
        ==> ((f:L->A->B) j2 z IN W2 <=> z IN U2)` in
  let rchx = ASSUME
   `(x:K->A) IN
    topspace(restricted_product_topology k (tops:K->A topology) u)` in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
 `!j U. j IN k' /\ open_in ((tops:K->A topology) ((p:L->K) j)) U
        ==> ?W. open_in ((tops':L->B topology) j) W /\
                !z. z IN topspace(tops(p j))
                    ==> ((f:L->A->B) j z IN W <=> z IN U)`
 ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `homeomorphic_map ((tops:K->A topology) ((p:L->K) j),
        subtopology ((tops':L->B topology) j)
         (IMAGE ((f:L->A->B) j) (topspace(tops(p j))))) (f j)`
    ASSUME_TAC THENL [ASM_SMT_TAC[embedding_map]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_INJECTIVE_MAP) THEN
    FIRST_ASSUM(MP_TAC o SPEC `U:A->bool` o
      MATCH_MP HOMEOMORPHIC_MAP_OPENNESS_EQ) THEN
    ASM_REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `(f:L->A->B) j z IN IMAGE (f j) U` MP_TAC THENL
       [ASM_REWRITE_TAC[IN_INTER] THEN REWRITE_TAC[IN_IMAGE] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET]];
      SUBGOAL_THEN `(f:L->A->B) j z IN IMAGE (f j) U` MP_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE];
        ASM_REWRITE_TAC[IN_INTER] THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`;
    `k':L->bool`; `tops':L->B topology`; `u':L->B->bool`; `p:L->K`;
    `f:L->A->B`] EMBEDDING_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
 `!x i. x IN topspace(restricted_product_topology k (tops:K->A topology) u)
        ==> (i IN k ==> (x:K->A) i IN topspace(tops i)) /\
            (~(i IN k) ==> x i = ARB)`
 ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
              IN_ELIM_THM; EXTENSIONAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z j. z IN topspace(restricted_product_topology k' (tops':L->B topology) u')
          ==> (j IN k' ==> (z:L->B) j IN topspace(tops' j)) /\
              (~(j IN k') ==> z j = ARB)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
                IN_ELIM_THM; EXTENSIONAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN topspace(restricted_product_topology k (tops:K->A topology) u)
        ==> RESTRICTION k' (\j. (f:L->A->B) j ((x:K->A) ((p:L->K) j))) IN
            topspace(restricted_product_topology k' (tops':L->B topology)
                    u')`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
      MATCH_MP EMBEDDING_IMP_CONTINUOUS_MAP) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CLOSURE_OF_SUBSET_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP EMBEDDING_IMP_CONTINUOUS_MAP);
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:L->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CLOSURE_OF])] THEN
  SUBGOAL_THEN
   `!j c. j IN k' /\ closed_in ((tops':L->B topology) j) c
          ==> closed_in (restricted_product_topology k' tops' u')
               {z | z IN topspace(restricted_product_topology k' tops' u') /\
                    (z:L->B) j IN c}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[]
     (ISPEC `\z:L->B. z j` CLOSED_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    EXISTS_TAC `(tops':L->B topology) j` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j w. j IN k' /\ open_in ((tops':L->B topology) j) w
          ==> open_in (restricted_product_topology k' tops' u')
               {z | z IN topspace(restricted_product_topology k' tops' u') /\
                    (z:L->B) j IN w}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[]
     (ISPEC `\z:L->B. z j` OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    EXISTS_TAC `(tops':L->B topology) j` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN k'
        ==> (y:L->B) j IN
            IMAGE ((f:L->A->B) j) (topspace((tops:K->A topology) ((p:L->K) j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`restricted_product_topology k' (tops':L->B topology) u'`;
      `IMAGE (\x. RESTRICTION k' (\j. (f:L->A->B) j (x((p:L->K) j))))
             (topspace(restricted_product_topology k (tops:K->A topology) u))`;
      `{z | z IN topspace(restricted_product_topology k' (tops':L->B topology)
                           u') /\
            (z:L->B) j IN IMAGE ((f:L->A->B) j)
                             (topspace((tops:K->A topology) ((p:L->K) j)))}`]
     CLOSURE_OF_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[RESTRICTION] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_SIMP_TAC[]];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:L->B`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !j. j IN k'
            ==> (a:L->A) j IN topspace((tops:K->A topology) ((p:L->K) j)) /\
                (y:L->B) j = (f:L->A->B) j (a j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:L`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. !i. i IN k ==> (s:K->L) i IN k' /\ (p:L->K) (s i) = i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j1 j2. j1 IN k' /\ j2 IN k' /\ (p:L->K) j1 = p j2
            ==> (a:L->A) j1 = a j2`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j1:L`; `j2:L`] THEN STRIP_TAC THEN
    REFUTE_THEN ASSUME_TAC THEN
    MP_TAC(MP (SPECL [`(a:L->A) j1`; `(a:L->A) j2`]
      (REWRITE_RULE[hausdorff_space]
        (MP (SPEC `(p:L->K) j1` rchk) (MP (SPEC `j1:L` rcp1) rcj1))))
      (CONJ rch1 (CONJ rch2 (ASSUME `~((a:L->A) j1 = a j2)`)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `U1:A->bool`
     (X_CHOOSE_THEN `U2:A->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(MP (SPECL [`j1:L`; `U1:A->bool`] rcem)
      (CONJ rcj1
        (ASSUME `open_in ((tops:K->A topology) ((p:L->K) j1)) U1`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `W1:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(MP (SPECL [`j2:L`; `U2:A->bool`] rcem)
      (CONJ rcj2 (REWRITE_RULE[rcpp]
        (ASSUME `open_in ((tops:K->A topology) ((p:L->K) j1)) U2`)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `W2:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `{z | z IN
         topspace(restricted_product_topology k' (tops':L->B topology) u')
           /\ (z:L->B) j1 IN W1} INTER
      {z | z IN
         topspace(restricted_product_topology k' (tops':L->B topology) u')
           /\ (z:L->B) j2 IN W2}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
        REWRITE_TAC[CONJUNCT2(MP (SPEC `j1:L` rcsk) rcj1);
                    CONJUNCT2(MP (SPEC `j2:L` rcsk) rcj2)] THEN
        REWRITE_TAC[MP (SPEC `(a:L->A) j1` rcw1) rch1;
                    MP (SPEC `(a:L->A) j2` rcw2) rch2a] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:L->B`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:K->A` STRIP_ASSUME_TAC)
                      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    (let hx1 = MP (CONJUNCT1(MP (SPECL [`x:K->A`; `(p:L->K) j1`] rcrk)
                     rchx)) (MP (SPEC `j1:L` rcp1) rcj1)
    and hx2 = MP (CONJUNCT1(MP (SPECL [`x:K->A`; `(p:L->K) j2`] rcrk)
                     rchx)) (MP (SPEC `j2:L` rcp1) rcj2)
    and r1 = REWRITE_RULE[RESTRICTION; rcj1] (ASSUME
      `RESTRICTION k' (\j. (f:L->A->B) j ((x:K->A) ((p:L->K) j))) j1 IN W1`)
    and r2 = REWRITE_RULE[RESTRICTION; rcj2] (ASSUME
      `RESTRICTION k' (\j. (f:L->A->B) j ((x:K->A) ((p:L->K) j))) j2 IN W2`) in
    let u1 = EQ_MP (MP (SPEC `(x:K->A) ((p:L->K) j1)` rcw1) hx1) r1
    and u2 = EQ_MP (MP (SPEC `(x:K->A) ((p:L->K) j2)` rcw2) hx2) r2 in
    MP_TAC(ISPECL [`U1:A->bool`; `U2:A->bool`; `(x:K->A) ((p:L->K) j2)`]
      (SET_RULE `!s t x:A. DISJOINT s t ==> ~(x IN s /\ x IN t)`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REWRITE_RULE[rcpp] u1; u2]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (s:K->L) i IN k' /\ (p:L->K) (s i) = i /\
            (a:L->A) (s i) IN topspace((tops:K->A topology) i) /\
            ((y:L->B) (s i) IN u' (s i) <=> a (s i) IN u i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    (let hs = MP (SPEC `i:K` rcsec) (ASSUME `(i:K) IN k`) in
     let hk = MP (SPEC `(s:K->L) i` rcsk) (CONJUNCT1 hs) in
     let hu = MP (SPEC `(a:L->A) ((s:K->L) i)`
                   (MP (SPEC `(s:K->L) i` rca5) (CONJUNCT1 hs)))
                 (CONJUNCT1 hk) in
     REWRITE_TAC[hs; CONJUNCT2 hk; hu;
                 REWRITE_RULE[CONJUNCT2 hs] (CONJUNCT1 hk)]);
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `RESTRICTION k (\i. (a:L->A) ((s:K->L) i))` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:L` THEN
    REWRITE_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `(j:L) IN k'` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[MP (SPEC `j:L` rcp1) (ASSUME `(j:L) IN k'`);
                  CONJUNCT2(MP (SPEC `j:L` rcsk) (ASSUME `(j:L) IN k'`))] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC(ASSUME
       `!j1 j2. j1 IN k' /\ j2 IN k' /\ (p:L->K) j1 = p j2
                ==> (a:L->A) j1 = a j2`) THEN
      MP_TAC(MP (SPEC `(p:L->K) j` rcsec)
                (MP (SPEC `j:L` rcp1) (ASSUME `(j:L) IN k'`))) THEN
      SIMP_TAC[ASSUME `(j:L) IN k'`];
      ACCEPT_TAC(MP (CONJUNCT2(MP (SPECL [`y:L->B`; `j:L`] rcrk2)
        (ASSUME `(y:L->B) IN
           topspace(restricted_product_topology k' (tops':L->B topology)
                    u')`)))
        (ASSUME `~((j:L) IN k')`))];
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (p:L->K) {j | j IN k' /\ ~((y:L->B) j IN u' j)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN
        UNDISCH_TAC `(y:L->B) IN
           topspace(restricted_product_topology k' (tops':L->B topology)
                    u')` THEN
        REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `i:K` THEN
        REWRITE_TAC[RESTRICTION] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN EXISTS_TAC `(s:K->L) i` THEN ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The completion map K_p -> L_Q of an extension of number fields is a       *)
(* closed embedding: it scales the absolute values by the power e(Q|p) and   *)
(* K_p is complete. The two generic facts used are local lemmas.             *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING =
  let lemma_pw = prove
   (`!m1 m2 (f:A->B) n.
        mcomplete m1 /\
        continuous_map (mtopology m1,mtopology m2) f /\
        (!x y. x IN mspace m1 /\ y IN mspace m1
               ==> mdist m2 (f x,f y) = mdist m1 (x,y) pow n)
        ==> closed_map (mtopology m1,mtopology m2) f`,
(REPEAT STRIP_TAC THEN REWRITE_TAC[closed_map] THEN
  X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET mspace m1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CLOSED_IN_SUBSET) THEN
    REWRITE_TAC[TOPSPACE_MTOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) c SUBSET mspace m2` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_MTOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A metric`; `c:A->bool`]
    CLOSED_IN_MCOMPLETE_IMP_MCOMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MCOMPLETE_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[mcomplete; CAUCHY_IN_SUBMETRIC] THEN
  X_GEN_TAC `y:num->B` THEN STRIP_TAC) THEN
(SUBGOAL_THEN `?x. !k. (x:num->A) k IN c /\ (f:A->B) (x k) = y k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `y = (f:A->B) o (x:num->A)` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (x:num->A) k IN mspace m1` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC]) THEN
(UNDISCH_TAC `mcomplete(submetric m1 (c:A->bool))` THEN
  REWRITE_TAC[mcomplete] THEN DISCH_THEN(MP_TAC o SPEC `x:num->A`) THEN
  REWRITE_TAC[CAUCHY_IN_SUBMETRIC] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[cauchy_in] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    UNDISCH_TAC `cauchy_in m2 ((f:A->B) o (x:num->A))` THEN
    REWRITE_TAC[cauchy_in; o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(e:real) pow n` o CONJUNCT2) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `n:num` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`]) THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
(DISCH_THEN(X_CHOOSE_THEN `l:A` MP_TAC) THEN
  REWRITE_TAC[MTOPOLOGY_SUBMETRIC; LIMIT_SUBTOPOLOGY] THEN STRIP_TAC THEN
  EXISTS_TAC `(f:A->B) l` THEN
  REWRITE_TAC[MTOPOLOGY_SUBMETRIC; LIMIT_SUBTOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[o_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_LIMIT THEN
    EXISTS_TAC `mtopology m1:A topology` THEN ASM_REWRITE_TAC[]]))
  and lemma_pi = prove
   (`!k1 l1 (j:C->D) fk fl e.
        field k1 /\ field l1 /\ absolute_value k1 fk /\ absolute_value l1 fl /\
        ring_monomorphism (k1,l1) j /\ ~(e = 0) /\
        (!a. a IN ring_carrier k1 /\ ~(a = ring_0 k1)
             ==> fl (j a) = fk a pow e)
        ==> !x y. x IN mspace(absolute_value_metric k1 fk) /\
                  y IN mspace(absolute_value_metric k1 fk)
                  ==> mdist (absolute_value_metric l1 fl) (j x,j y) =
                      mdist (absolute_value_metric k1 fk) (x,y) pow e`,
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_sub l1 ((j:C->D) x) (j y) = j(ring_sub k1 x y)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC]) THEN
(ASM_CASES_TAC `ring_sub k1 x (y:C) = ring_0 k1` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POW_ZERO];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB]])) in
  let avf r q =
    rand(rand(rhs(concl(ISPECL [r; q] adic_completion_field_topology)))) in
  let isc s th =
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false in
  prove
   (`!k l (h:A->B) p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> embedding_map
             (adic_completion_field_topology (ring_of_integers k) p,
              adic_completion_field_topology (ring_of_integers l) Q)
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h p Q) /\
            closed_in (adic_completion_field_topology (ring_of_integers l) Q)
             (IMAGE (adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p Q)
                    (topspace(adic_completion_field_topology
                               (ring_of_integers k) p)))`,
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
(MP_TAC(ISPECL
   [`ring_of_integers k:A ring`; `p:A->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k) p)
      {a | ring_regular (adic_completion_ring (ring_of_integers k)
                          (p:A->bool)) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) (p:A->bool))`;
    `&2:real`; avf `ring_of_integers k:A ring` `p:A->bool`]
   DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL
   [`ring_of_integers l:B ring`; `Q:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
      {a | ring_regular (adic_completion_ring (ring_of_integers l)
                          (Q:B->bool)) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers l) Q)
      (IMAGE (adic_completion_ring_map (ring_of_integers l) Q) (Q:B->bool))`;
    `&2:real`; avf `ring_of_integers l:B ring` `Q:B->bool`]
   DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
(SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers k)
                          (p:A->bool))) /\
    field(fraction_ring(adic_completion_ring (ring_of_integers l)
                          (Q:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPEC `adic_completion_ring (ring_of_integers k) (p:A->bool)`
        FIELD_OF_FRACTIONS_FRACTION_RING);
      MP_TAC(ISPEC `adic_completion_ring (ring_of_integers l) (Q:B->bool)`
        FIELD_OF_FRACTIONS_FRACTION_RING)] THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN;
                 field_of_fractions];
    ALL_TAC]) THEN
SUBGOAL_THEN
   `closed_map
     (adic_completion_field_topology (ring_of_integers k) (p:A->bool),
      adic_completion_field_topology (ring_of_integers l) (Q:B->bool))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p Q)`
  ASSUME_TAC THENL
 [(RULE_ASSUM_TAC(REWRITE_RULE[adic_completion_field_topology;
                                         nonarchimedean_absolute_value]) THEN
  REWRITE_TAC[adic_completion_field_topology] THEN
  MATCH_MP_TAC lemma_pw THEN
  EXISTS_TAC `ramification_index (ring_of_integers k,ring_of_integers l)
                (h:A->B) Q` THEN
  ASM_REWRITE_TAC[]) THEN
(MATCH_MP_TAC lemma_pi THEN ASM_REWRITE_TAC[]) THEN
(REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]) THEN
(W(fun (_,w) ->
    let a = fst(dest_forall w) in
    X_GEN_TAC a THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `Q:B->bool`; `p:A->bool`; a]
           DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
    MP_TAC(ISPECL
      [`fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
       `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
       `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) p Q`; a]
      RING_MONOMORPHISM_EQ_0)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) THEN
(REWRITE_TAC[GSYM(CONJUNCT1 REAL_ZPOW_POW); REAL_ZPOW_ZPOW] THEN
  AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC(INT_ARITH `!(i:int) (j:int). --(i * j) = --j * i`));
  ALL_TAC] THEN
CONJ_TAC THENL
 [(MATCH_MP_TAC INJECTIVE_CLOSED_IMP_EMBEDDING_MAP THEN
  ASM_REWRITE_TAC[]) THEN
(REWRITE_TAC[adic_completion_field_topology; TOPSPACE_MTOPOLOGY] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    avf `ring_of_integers k:A ring` `p:A->bool`]
   ABSOLUTE_VALUE_METRIC_FIELD) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[nonarchimedean_absolute_value]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])]) THEN
(REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism] o
                check (isc "ring_monomorphism")) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);
  (FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[closed_map] o
                         check (isc "closed_map")) THEN
  REWRITE_TAC[CLOSED_IN_TOPSPACE])]);;

let ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT = prove
 (`!k l (h:A->B) p Q t.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        t IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers k) p)) /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (IMAGE (ring_fractionate
             (adic_completion_ring (ring_of_integers l) Q)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers l) Q) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers l) Q))))
         (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           h p Q t)
        ==> ring_unit
             (subring_generated
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))
               (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) p)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) p) a})
                      (ring_carrier(adic_completion_ring
                        (ring_of_integers k) p))))
             t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers (l:B ring)) (h:A->
                        B) p Q
                    (t:(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) Q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                 `adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers (l:B ring)) (h:A->
                        B) p Q
                    (t:(num->A->bool)#(num->A->bool)->bool)`]
    FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~((t:(num->A->bool)#(num->A->bool)->bool) =
      ring_0(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                                (p:A->bool))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers (l:B ring)) (h:A->
                        B) p Q
                    (t:(num->A->bool)#(num->A->bool)->bool) =
        ring_0(fraction_ring(adic_completion_ring
          (ring_of_integers l) Q)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`]
    DEDEKIND_RAMIFICATION_INDEX_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The infinite part: the base change of the infinite ideles is an embedding *)
(* with closed image. Left inverse on the image: a section s of the          *)
(* restriction of complex embeddings (every embedding of k extends to l);    *)
(* image = units of l constant on the fibres of the restriction.             *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_BASECHANGE_CLOSED_EMBEDDING = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> embedding_map (infinite_idele_topology k,infinite_idele_topology l)
                          (infinite_adele_transport (k,l) h) /\
            closed_in (infinite_idele_topology l)
                      (IMAGE (infinite_adele_transport (k,l) h)
                             (topspace(infinite_idele_topology k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:B->complex.
      RESTRICTION (ring_carrier k)
       (RESTRICTION (ring_carrier l) (cnj o g) o (h:A->B)) =
      RESTRICTION (ring_carrier k)
       (cnj o RESTRICTION (ring_carrier k) (g o h))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->complex` THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `a:A` THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> ?g. g IN complex_embeddings l /\
                RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B)) = e`
  MP_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:A->B`; `e:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                  IN_ELIM_THM]] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g:B->complex` THEN
    ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `a:A` THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:(A->complex)->(B->complex)`) THEN
  SUBGOAL_THEN
   `!z g. (g:B->complex) IN complex_embeddings l
          ==> infinite_adele_transport (k,l) (h:A->B) z g =
              z (RESTRICTION (ring_carrier k) (g o h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[infinite_adele_transport; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings l
        ==> RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B)) IN
            complex_embeddings k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ring_unit (infinite_adele_ring k) z
        ==> ring_unit (infinite_adele_ring l)
                      (infinite_adele_transport (k,l) (h:A->B) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_homomorphism(infinite_adele_ring k,infinite_adele_ring l)
                         (infinite_adele_transport (k,l) (h:A->B))`
      MP_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT];
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring k)
        ==> RESTRICTION (complex_embeddings k)
             (\e. infinite_adele_transport (k,l) (h:A->B) z
                   ((s:(A->complex)->(B->complex)) e)) = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL; IN_UNIV] THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `e:A->complex` THEN REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(infinite_adele_ring l)
        ==> y IN topspace(product_topology (complex_embeddings l)
                           (\g:B->complex. (euclidean:complex topology)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_EUCLIDEAN; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN IMAGE (infinite_adele_transport (k,l) (h:A->B))
                   {z | ring_unit (infinite_adele_ring k) z}
        ==> RESTRICTION (complex_embeddings k)
             (\e. (y:(B->complex)->complex)
                   ((s:(A->complex)->(B->complex)) e))
            IN ring_carrier(infinite_adele_ring k) /\
            ring_unit (infinite_adele_ring k)
             (RESTRICTION (complex_embeddings k) (\e. y (s e))) /\
            infinite_adele_transport (k,l) h
             (RESTRICTION (complex_embeddings k) (\e. y (s e))) = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC
     `\y. RESTRICTION (complex_embeddings k)
           (\e. (y:(B->complex)->complex)
                 ((s:(A->complex)->(B->complex)) e))` THEN
    REWRITE_TAC[homeomorphic_maps; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY;
                  TOPSPACE_INFINITE_IDELE_TOPOLOGY; SUBSET_REFL] THEN
      REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT];
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER;
                    IN_ELIM_THM] THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[infinite_idele_topology; infinite_adele_topology;
                  SUBTOPOLOGY_SUBTOPOLOGY; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SIMP_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                 RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION] THEN
        MP_TAC(ISPECL [`\g:B->complex. (euclidean:complex topology)`;
                       `complex_embeddings(l:B ring)`;
                       `(s:(A->complex)->(B->complex)) e`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                    IN_INTER] THEN
        ASM_SIMP_TAC[IN_ELIM_THM]];
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING]; ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY] THEN
  REWRITE_TAC[infinite_idele_topology; infinite_adele_topology;
              SUBTOPOLOGY_SUBTOPOLOGY; CLOSED_IN_SUBTOPOLOGY] THEN
  EXISTS_TAC
   `{y | y IN topspace(product_topology (complex_embeddings l)
                        (\g:B->complex. (euclidean:complex topology))) /\
         !g1 g2. g1 IN complex_embeddings l /\ g2 IN complex_embeddings l /\
                 RESTRICTION (ring_carrier k) (g1 o (h:A->B)) =
                 RESTRICTION (ring_carrier k) (g2 o h)
                 ==> (y:(B->complex)->complex) g1 = y g2}` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{y | y IN topspace(product_topology (complex_embeddings l)
                          (\g:B->complex. (euclidean:complex topology))) /\
           !g1 g2. g1 IN complex_embeddings l /\ g2 IN complex_embeddings l /\
                   RESTRICTION (ring_carrier k) (g1 o (h:A->B)) =
                   RESTRICTION (ring_carrier k) (g2 o h)
                   ==> (y:(B->complex)->complex) g1 = y g2} =
      INTERS
       (topspace(product_topology (complex_embeddings l)
                  (\g:B->complex. (euclidean:complex topology))) INSERT
        {{y | y IN topspace(product_topology (complex_embeddings l)
                             (\g:B->complex. (euclidean:complex topology))) /\
              (\y:(B->complex)->complex. y (FST d)) y =
              (\y:(B->complex)->complex. y (SND d)) y} | d |
         FST d IN complex_embeddings l /\ SND d IN complex_embeddings l /\
         RESTRICTION (ring_carrier k) (FST d o h) =
         RESTRICTION (ring_carrier k) (SND d o h)})`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTERS_INSERT; INTERS_GSPEC] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER; FORALL_PAIR_THM; FST; SND] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CLOSED_IN_TOPSPACE] THEN
    REWRITE_TAC[FORALL_IN_GSPEC; FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`g1:B->complex`; `g2:B->complex`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\y:(B->complex)->complex. y (g1:B->complex)`;
      `\y:(B->complex)->complex. y (g2:B->complex)`;
      `product_topology (complex_embeddings (l:B ring))
         (\g:B->complex. (euclidean:complex topology))`;
      `euclidean:complex topology`] CLOSED_IN_CONTINUOUS_MAPS_EQ) THEN
    REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\g:B->complex. (euclidean:complex topology)`;
                     `complex_embeddings(l:B ring)`; `g1:B->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`\g:B->complex. (euclidean:complex topology)`;
                     `complex_embeddings(l:B ring)`; `g2:B->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `y:(B->complex)->complex` THEN EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(A->complex)->complex`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_unit (infinite_adele_ring l)
                (infinite_adele_transport (k,l) (h:A->B) z)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `infinite_adele_transport (k,l) (h:A->B) z IN
      ring_carrier(infinite_adele_ring l)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings k)
     (\e. (y:(B->complex)->complex) ((s:(A->complex)->(B->complex)) e))` THEN
  SUBGOAL_THEN
   `(!g. g IN complex_embeddings l
         ==> ~((y:(B->complex)->complex) g = Cx(&0))) /\
    (!g. ~(g IN complex_embeddings l) ==> (y:(B->complex)->complex) g = ARB) /\
    (!g. g IN complex_embeddings l
         ==> y (RESTRICTION (ring_carrier l) (cnj o g)) = cnj(y g))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (infinite_adele_ring l) (y:(B->complex)->complex)` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; cartesian_product; EXTENSIONAL; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> RESTRICTION (complex_embeddings k)
             (\e. (y:(B->complex)->complex)
                   ((s:(A->complex)->(B->complex)) e)) e = y (s e)`
  ASSUME_TAC THENL [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
    ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THENL
     [ASM_SIMP_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[infinite_adele_transport; RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM; cartesian_product; EXTENSIONAL; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(y:(B->complex)->complex)
                 (RESTRICTION (ring_carrier l)
                   (cnj o (s:(A->complex)->(B->complex)) e))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The finite idele map of an extension of number fields is a closed         *)
(* embedding: it is the restricted product of the closed embeddings          *)
(* K_P^* -> L_Q^* of ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING, reindexed   *)
(* by Q |-> P = Q INTER O_k (finitely many Q over each P). The generic       *)
(* facts used are local lemmas.                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_BASECHANGE_CLOSED_EMBEDDING =
  let lemma_er = prove
   (`!top top' (f:A->B) s t.
        embedding_map(top,top') f /\ IMAGE f (topspace top INTER s) SUBSET t
        ==> embedding_map(subtopology top s,subtopology top' t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EMBEDDING_MAP_IN_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
  UNDISCH_TAC `embedding_map(top,top') (f:A->B)` THEN
  REWRITE_TAC[embedding_map; TOPSPACE_SUBTOPOLOGY] THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) (topspace top) SUBSET topspace top'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
      MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`;
                 `subtopology top' (IMAGE (f:A->B) (topspace top))`;
                 `f:A->B`; `s:A->bool`;
                 `IMAGE (f:A->B) (topspace top INTER s)`]
    HOMEOMORPHIC_MAP_SUBTOPOLOGIES) THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBTOPOLOGY_SUBTOPOLOGY] THEN
  REWRITE_TAC[SET_RULE
   `IMAGE (f:A->B) u INTER IMAGE f (u INTER s) = IMAGE f (u INTER s)`] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]])
  and lemma_fu = prove
   (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> field(fraction_ring(adic_completion_ring r P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[field_of_fractions])
  and lemma_p = prove
   (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> open_in (subtopology (adic_completion_field_topology r P)
                      {x | ring_unit (fraction_ring(adic_completion_ring r P))
                                     x})
             {y | ring_unit
                   (subring_generated (fraction_ring(adic_completion_ring r P))
                     (IMAGE (ring_fractionate (adic_completion_ring r P)
                              {a | ring_regular (adic_completion_ring r P) a})
                            (ring_carrier(adic_completion_ring r P))))
                   y} /\
            hausdorff_space
             (subtopology (adic_completion_field_topology r P)
               {x | ring_unit (fraction_ring(adic_completion_ring r P)) x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_INTEGRAL_UNITS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]])
  and lemma_iu = prove
   (`!k l (h:A->B) p Q t.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        t IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers k) p))
        ==> (ring_unit
              (subring_generated
                (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                (IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers l) Q)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers l) Q)
                               a})
                       (ring_carrier(adic_completion_ring
                                      (ring_of_integers l) Q))))
              (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
                h p Q t) <=>
             ring_unit
              (subring_generated
                (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) p)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers k) p)
                               a})
                       (ring_carrier(adic_completion_ring
                                      (ring_of_integers k) p))))
              t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
                   `t:(num->A->bool)#(num->A->bool)->bool`]
      ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l) (h:A->B)
      p Q (t:(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) Q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                 `adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p Q
                   (t:(num->A->bool)#(num->A->bool)->bool)`]
    FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO])
  and lemma_ce = prove
   (`!k (tops:K->A topology) u k' (tops':L->B topology) u'
          (p:L->K) (f:L->A->B).
        (!j. j IN k' ==> p j IN k) /\
        (!i. i IN k ==> ?j. j IN k' /\ p j = i) /\
        (!i. i IN k ==> FINITE {j | j IN k' /\ p j = i}) /\
        (!i. i IN k ==> open_in (tops i) (u i) /\ hausdorff_space (tops i)) /\
        (!j. j IN k'
             ==> open_in (tops' j) (u' j) /\
                 embedding_map (tops(p j),tops' j) (f j) /\
                 closed_in (tops' j) (IMAGE (f j) (topspace(tops(p j)))) /\
                 (!x. x IN topspace(tops(p j))
                      ==> (f j x IN u' j <=> x IN u(p j))))
        ==> embedding_map (restricted_product_topology k tops u,
                           restricted_product_topology k' tops' u')
                          (\x. RESTRICTION k' (\j. f j (x(p j)))) /\
            closed_in (restricted_product_topology k' tops' u')
             (IMAGE (\x. RESTRICTION k' (\j. f j (x(p j))))
                    (topspace(restricted_product_topology k tops u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EMBEDDING_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CLOSED_IN_RESTRICTED_PRODUCT_REINDEX_FINITE THEN
    ASM_REWRITE_TAC[]]) in
  prove
   (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> embedding_map
             (finite_idele_topology (ring_of_integers k),
              finite_idele_topology (ring_of_integers l))
             (finite_adele_transport
               (ring_of_integers k,ring_of_integers l) h) /\
            closed_in (finite_idele_topology (ring_of_integers l))
             (IMAGE (finite_adele_transport
                      (ring_of_integers k,ring_of_integers l) h)
                    (topspace(finite_idele_topology (ring_of_integers k))))`,
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[finite_idele_topology] THEN
  SUBGOAL_THEN
   `finite_adele_transport (ring_of_integers k,ring_of_integers l) (h:A->B) =
    \x. RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                         ~(Q = {ring_0(ring_of_integers l)})}
        (\Q. (\Q. adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h
                    {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}
                    Q) Q
             (x ((\Q. {a | a IN ring_carrier(ring_of_integers k) /\
                           h a IN Q}) Q)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; finite_adele_transport]; ALL_TAC]) THEN
(MATCH_MP_TAC lemma_ce THEN REWRITE_TAC[IN_ELIM_THM]) THEN
(CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
(CONJ_TAC THENL
   [X_GEN_TAC `i:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i = {ring_0(k:A ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(i = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `i:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `i:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
(CONJ_TAC THENL
   [X_GEN_TAC `i:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `i:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    SET_TAC[];
    ALL_TAC]) THEN
(CONJ_TAC THENL
   [X_GEN_TAC `i:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC lemma_p THEN ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC]) THEN
(X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  ABBREV_TAC `P = {a | a IN ring_carrier(ring_of_integers k) /\
                       (h:A->B) a IN Q}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
(SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(P = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC) THEN
(SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers k)
                         (P:A->bool))) /\
    field(fraction_ring(adic_completion_ring (ring_of_integers l)
                         (Q:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC lemma_fu THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(adic_completion_field_topology (ring_of_integers k)
              (P:A->bool)) =
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN SIMP_TAC[topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers k) (P:A->bool)))
        ==> (ring_unit (fraction_ring(adic_completion_ring
                         (ring_of_integers l) (Q:B->bool)))
              (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
                (h:A->B) P Q x) <=>
             ring_unit (fraction_ring(adic_completion_ring
                         (ring_of_integers k) P)) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) P Q (x:(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) Q))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC]) THEN
(REPEAT CONJ_TAC) THENL
 [(MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    lemma_p) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]);
  (MATCH_MP_TAC lemma_er THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);
  (REWRITE_TAC[CLOSED_IN_SUBTOPOLOGY] THEN
  EXISTS_TAC `IMAGE (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) (h:A->B) P Q)
                (topspace(adic_completion_field_topology
                           (ring_of_integers k) (P:A->bool)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
  REWRITE_TAC[IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN
    EXISTS_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN
      `x:(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[]]);
  (X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC lemma_iu THEN ASM_REWRITE_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The idele map of an extension of number fields is a closed embedding:     *)
(* it is the product of the infinite part and the finite part. The           *)
(* product of two embeddings is an embedding (local lemma).                  *)
(* ------------------------------------------------------------------------- *)

let IDELE_BASECHANGE_CLOSED_EMBEDDING =
  let lemma_pe = prove
   (`!top1 top2 top3 top4 (f:A->B) (g:C->D).
        embedding_map (top1,top3) f /\ embedding_map (top2,top4) g
        ==> embedding_map (prod_topology top1 top2,prod_topology top3 top4)
                          (\(x,y). f x,g y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[embedding_map; TOPSPACE_PROD_TOPOLOGY; IMAGE_PAIRED_CROSS;
              SUBTOPOLOGY_CROSS; HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `f':B->A`)
    (X_CHOOSE_TAC `g':D->C`)) THEN
  EXISTS_TAC `(\(x,y). (f':B->A) x,(g':D->C) y)` THEN
  ASM_REWRITE_TAC[HOMEOMORPHIC_MAPS_PROD]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> embedding_map (idele_topology k,idele_topology l)
                          (adele_transport (k,l) h) /\
            closed_in (idele_topology l)
                      (IMAGE (adele_transport (k,l) h)
                             (topspace(idele_topology k)))`,
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[idele_topology; ADELE_TRANSPORT_PAIRED] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INFINITE_IDELE_BASECHANGE_CLOSED_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_IDELE_BASECHANGE_CLOSED_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC) THENL
 [(MATCH_MP_TAC lemma_pe THEN ASM_REWRITE_TAC[]) THEN
  (REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]);
  (ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IMAGE_PAIRED_CROSS;
                             CLOSED_IN_CROSS]) THEN
  (REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The base change of adeles along a homomorphism of number fields is        *)
(* continuous. It is the product of the infinite part and the finite part.   *)
(* The finite part is a reindexing of restricted products: each prime of l   *)
(* lies over one prime of k, each prime of k has finitely many primes above  *)
(* it, and the maps of completions are continuous and send integers to       *)
(* integers (local lemmas).                                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_ADELE_BASECHANGE =
  let lemma_int = prove
   (`!k l (h:A->B) P Q x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) Q /\
        ~(Q = {ring_0(ring_of_integers l)}) /\
        {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} = P /\
        x IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers k) P))
        ==> adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P Q x IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers l) Q)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers l) Q) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers l) Q))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(P = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring)) /\
                  dedekind_domain(ring_of_integers(l:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
      MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers l) (Q:B->bool)`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
      `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
        {a | ring_regular (adic_completion_ring (ring_of_integers l)
                            (Q:B->bool)) a}`;
      `ideal_generated (adic_completion_ring (ring_of_integers l) Q)
        (IMAGE (adic_completion_ring_map (ring_of_integers l) Q) (Q:B->bool))`]
     DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
      `ring_fractionate (adic_completion_ring (ring_of_integers k) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers k)
                            (P:A->bool)) a}`;
      `ideal_generated (adic_completion_ring (ring_of_integers k) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (P:A->bool))`]
     DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      FIRST_X_ASSUM(MP_TAC o check (free_in
       `x:(num->A->bool)#(num->A->bool)->bool` o concl)) THEN
      REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `x = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                                (P:A->bool)))` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISJ2_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `Q:B->bool`; `P:A->bool`;
                   `x:(num->A->bool)#(num->A->bool)->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS]) in
  let lemma_fin = prove
   (`!k l (h:A->B).
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (finite_adele_topology (ring_of_integers k),
                              finite_adele_topology (ring_of_integers l))
                             (finite_adele_transport
                               (ring_of_integers k,ring_of_integers l) h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring)) /\
                  dedekind_domain(ring_of_integers(l:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_transport (ring_of_integers k,ring_of_integers l) (h:A->B) =
      \x. RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                           ~(Q = {ring_0(ring_of_integers l)})}
          (\Q. (\Q. adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h
                      {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}
                      Q) Q
               (x ((\Q. {a | a IN ring_carrier(ring_of_integers k) /\
                             h a IN Q}) Q)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; finite_adele_transport]; ALL_TAC] THEN
    REWRITE_TAC[finite_adele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `i:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `i:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      SET_TAC[];
      X_GEN_TAC `i:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      ABBREV_TAC `P = {a | a IN ring_carrier(ring_of_integers k) /\
                           (h:A->B) a IN Q}` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                       `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [UNDISCH_TAC `~(P = {ring_0(ring_of_integers k:A ring)})` THEN
          REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS];
          SIMP_TAC[]];
        X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC lemma_int THEN ASM_REWRITE_TAC[]]]) in
  prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> continuous_map (adele_topology k,adele_topology l)
                           (adele_transport (k,l) h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
              adele_transport] THEN
  CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THENL
   [EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT];
    EXISTS_TAC `finite_adele_topology (ring_of_integers k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_SND; lemma_fin]]);;

(* ------------------------------------------------------------------------- *)
(* Galois descent of ideles. For l/k Galois the Galois-fixed ideles of l are *)
(* the base changes of the ideles of k (IDELE_BASECHANGE_FIXED), and the     *)
(* base change of an adele is principal iff the adele is                     *)
(* (PRINCIPAL_IDELES_BASECHANGE_EQ).                                         *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_BASECHANGE_FIXED = prove
 (`!k l (h:A->B) z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        z IN ring_carrier(infinite_adele_ring l) /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> infinite_adele_transport (l,l) f z = z)
        ==> ?w. w IN ring_carrier(infinite_adele_ring k) /\
                infinite_adele_transport (k,l) h w = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM] o
    check (fun th -> is_comb(concl th) && is_comb(rand(concl th)) &&
      can (find_term (fun t -> try fst(dest_const t) = "infinite_adele_ring"
                               with Failure _ -> false)) (concl th))) THEN
  SUBGOAL_THEN
   `!g g'. g IN complex_embeddings l /\ g' IN complex_embeddings l /\
           (!x. x IN ring_carrier k ==> g'((h:A->B) x) = g(h x))
           ==> (z:(B->complex)->complex) g' = z g`
  (LABEL_TAC "conj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `g:B->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`]
      GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION;
                   FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING] THEN
      UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `g':B->complex` o CONJUNCT2 o
      GEN_REWRITE_RULE I [SURJ] o CONJUNCT2 o GEN_REWRITE_RULE I [BIJ]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(g':B->complex) IN complex_embeddings l` THEN
      REWRITE_TAC[complex_embeddings; ring_homomorphism_extensions;
                  IN_ELIM_THM; o_THM] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `f:B->B` (STRIP_ASSUME_TAC o BETA_RULE))] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:B->complex` o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> ?g. g IN complex_embeddings l /\
                !x. x IN ring_carrier k ==> g((h:A->B) x) = e x`
  MP_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `e:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                  complex_embeddings; IN_ELIM_THM] THEN
      MESON_TAC[]];
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `ext:(A->complex)->(B->complex)` THEN DISCH_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings (k:A ring))
     (\e. (z:(B->complex)->complex) (ext e))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o (e:A->complex)) IN
      complex_embeddings k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier l)
        (cnj o (ext:(A->complex)->(B->complex)) e) IN complex_embeddings l`
    ASSUME_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(z:(B->complex)->complex)
       (RESTRICTION (ring_carrier l)
         (cnj o (ext:(A->complex)->(B->complex)) e))` THEN
    CONJ_TAC THENL
     [USE_THEN "conj" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
  REWRITE_TAC[infinite_adele_transport; RESTRICTION] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(z:(B->complex)->complex) IN
                 cartesian_product (complex_embeddings l) (\g. (:complex))` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B)) IN
    complex_embeddings k`
  ASSUME_TAC THENL [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_COMPOSE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "conj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))`) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;

(* ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT is now in section 1.              *)

let FINITE_IDELE_BASECHANGE_FIXED = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        ring_unit (finite_adele_ring(ring_of_integers l)) y /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> finite_adele_transport (ring_of_integers l,ring_of_integers l)
                  f y = y)
        ==> ?x. ring_unit (finite_adele_ring(ring_of_integers k)) x /\
                finite_adele_transport (ring_of_integers k,ring_of_integers l)
                 h x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [RING_UNIT_FINITE_ADELE_RING]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> ring_unit (fraction_ring(adic_completion_ring
                        (ring_of_integers (l:B ring)) Q))
                      ((y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q)`
  (LABEL_TAC "yu") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      cartesian_product
       {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
       (\Q. {z | ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q)) z})` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> prime_ideal (ring_of_integers l) (a p) /\
                IMAGE (h:A->B) p SUBSET a p`
  (X_CHOOSE_THEN `a:(A->bool)->B->bool` (LABEL_TAC "a")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?t. ring_unit (fraction_ring(adic_completion_ring
                            (ring_of_integers k) p)) t /\
                adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) (h:A->B) p (a p) t =
                y (a p)`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`]
      NUMBER_FIELD_COMPLETION_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p ((a:(A->bool)->B->bool) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
         ((a:(A->bool)->B->bool) p))`]
     FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool)
      ((a:(A->bool)->B->bool) p)` o MATCH_MP (SET_RULE
       `s = t ==> !x:(num->B->bool)#(num->B->bool)->bool. x IN s ==> x IN t`))
    THEN ANTS_TAC THENL
     [REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      X_GEN_TAC
       `g:((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
        check (fun th -> is_comb(concl th) &&
          fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism"))
      THEN
      DISCH_THEN(MP_TAC o SPEC
       `g:((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)` o
       MATCH_MP (SET_RULE `IMAGE (f:C->D) s = t ==> !y. y IN t
         ==> ?x. x IN s /\ f x = y`) o
       CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B->B`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      BETA_TAC THEN
      SUBGOAL_THEN
       `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool)
        ((a:(A->bool)->B->bool) p) IN
        ring_carrier(fraction_ring(adic_completion_ring
          (ring_of_integers l) (a p)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
                     `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                     `(a:(A->bool)->B->bool) p`; `(a:(A->bool)->B->bool) p`]
        FINITE_ADELE_GALOIS_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `field(fraction_ring(adic_completion_ring (ring_of_integers l)
        ((a:(A->bool)->B->bool) p)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`;
                     `(a:(A->bool)->B->bool) p`]
        DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      SIMP_TAC[field_of_fractions];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_monomorphism" &&
        can (find_term (fun t -> try fst(dest_const t) =
          "adic_completion_field_hom" with Failure _ -> false)) (concl th)))
    THEN
    REMOVE_THEN "yu" (MP_TAC o SPEC `(a:(A->bool)->B->bool) p`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_THEN(LABEL_TAC "t") THEN
  EXISTS_TAC
   `RESTRICTION {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
     (t:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      USE_THEN "t" (fun th -> SIMP_TAC[th]);
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\Q. {a | a IN ring_carrier(ring_of_integers k) /\
                      (h:A->B) a IN Q})
            {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                 ~ring_unit
                   (subring_generated
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q))
                     (IMAGE (ring_fractionate
                              (adic_completion_ring (ring_of_integers l) Q)
                              {a | ring_regular
                                    (adic_completion_ring
                                      (ring_of_integers l) Q) a})
                            (ring_carrier
                              (adic_completion_ring (ring_of_integers l) Q))))
                   ((y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q)}`
    THEN CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; RESTRICTION] THEN
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `(a:(A->bool)->B->bool) p` THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~ring_unit
        (subring_generated
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))
          (IMAGE (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) p)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) p) a})
                 (ring_carrier(adic_completion_ring (ring_of_integers k) p))))
        ((t:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p)` THEN
    REWRITE_TAC[] THEN
    USE_THEN "t" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `h:A->B`; `(a:(A->bool)->B->bool) p`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
  THENL
   [ALL_TAC;
    REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      cartesian_product
       {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
       (\Q. {z | ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q)) z})` THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
              RING_OF_INTEGERS] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "t" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `(a:(A->bool)->B->bool) p`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `(a:(A->bool)->B->bool) p`; `Q:B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `finite_adele_transport (ring_of_integers l,ring_of_integers l) f (y:(B->
       bool)->(num->B->bool)#(num->B->bool)->bool) Q`
  THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`; `(y:(B->bool)->
      (num->B->bool)#(num->B->bool)->bool)`;
                 `(a:(A->bool)->B->bool) p`; `Q:B->bool`]
    FINITE_ADELE_GALOIS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(y:(B->bool)->(num->B->bool)#(num->B->
        bool)->bool) ((a:(A->bool)->B->bool) p)`))
  THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_GALOIS THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_UNIT_IN_CARRIER]);;

let IDELE_BASECHANGE_FIXED = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ ring_unit (adele_ring l) y /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> adele_transport (l,l) f y = y)
        ==> ?x. ring_unit (adele_ring k) x /\ adele_transport (k,l) h x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `z:(B->complex)->complex`;
    `w:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; adele_transport; PAIR_EQ;
              FST; SND] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `w:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
    FINITE_IDELE_BASECHANGE_FIXED) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `xf:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> infinite_adele_transport (l,l) f
             (ring_inv (infinite_adele_ring l) z) =
            ring_inv (infinite_adele_ring l) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`infinite_adele_ring(l:B ring)`;
                   `infinite_adele_ring(l:B ring)`;
                   `infinite_adele_transport (l:B ring,l) f`]
      RING_HOMOMORPHISM_INV) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      DISCH_THEN(MP_TAC o SPEC `z:(B->complex)->complex`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `z:(B->complex)->complex`]
    INFINITE_ADELE_BASECHANGE_FIXED) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_inv (infinite_adele_ring l) (z:(B->complex)->complex)`]
    INFINITE_ADELE_BASECHANGE_FIXED) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x1:(A->complex)->complex` THEN
  EXISTS_TAC `xf:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  ASM_REWRITE_TAC[ring_unit] THEN
  EXISTS_TAC `x2:(A->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INFINITE_ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC)
    (K ALL_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1] THEN
  MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`;
                 `infinite_adele_ring(l:B ring)`;
                 `infinite_adele_transport (k:A ring,l:B ring) h`]
    RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`;
                 `infinite_adele_ring(l:B ring)`;
                 `infinite_adele_transport (k:A ring,l:B ring) h`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RINV]);;

let PRINCIPAL_IDELES_BASECHANGE = prove
 (`!k l (h:A->B) z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ z IN ring_carrier(adele_ring k) /\
        adele_transport (k,l) h z IN principal_ideles l
        ==> z IN principal_ideles k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono")
    (CONJUNCTS_THEN2 (LABEL_TAC "map") (LABEL_TAC "fix"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "aut" o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_monomorphism(l,adele_ring l) (adele_map(l:B ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:B) IN fixed_field l (group_carrier(galois_group(k,l) (h:A->B)))`
  MP_TAC THENL
   [REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) c IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o check (fun th ->
        concl th = `ring_monomorphism(l,adele_ring l) (adele_map(l:B ring))`))
    THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "aut" (MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "adele_transport"
                               with Failure _ -> false)) (lhs(concl th)) &&
      not (can (find_term (fun t -> try fst(dest_const t) = "adele_transport"
                               with Failure _ -> false)) (rhs(concl th))))) THEN
    USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->
      B`; `k:A ring`; `l:B ring`] FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c0:A` THEN CONJ_TAC THENL
   [USE_THEN "mono" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_ADELE_MAP];
      USE_THEN "map" (fun th -> ASM_SIMP_TAC[th])];
    SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_unit l (c:B)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[RING_UNIT_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL]]);;

let PRINCIPAL_IDELES_BASECHANGE_EQ = prove
 (`!k l (h:A->B) b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ b IN ring_carrier(adele_ring k)
        ==> (adele_transport (k,l) h b IN principal_ideles l <=>
             b IN principal_ideles k)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC PRINCIPAL_IDELES_BASECHANGE THEN
    EXISTS_TAC `l:B ring` THEN EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(h:A->B) c` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm as the Galois norm. The local norm is the product of the  *)
(* conjugates under the decomposition group, and the norm of the G-module of *)
(* ideles is the base change of the idelic norm (IDELE_GALOIS_NORM).         *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_NORM_PRODUCT = prove
 (`!k l (h:A->B) p P u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        u IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers l) P))
        ==> ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (group_carrier(decomposition_group(k,l) h P))
             (\f. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f P P u) =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             h p P
             (algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `u:(num->B->bool)#(num->B->bool)->bool`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[o_THM]);;

let FINITE_IDELE_GALOIS_NORM_COMPONENT = prove
 (`!k l (h:A->B) w Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        w IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (group_carrier(galois_group(k,l) h))
             (\f. finite_adele_transport
                   (ring_of_integers l,ring_of_integers l) f w Q) =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q
             (finite_idelic_norm (k,l) h w
               {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
              RING_OF_INTEGERS] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
        (ASSUME `ring_monomorphism
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
            (h:A->B) p Q)`))) o rand o snd) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPECL [`fraction_ring(adic_completion_ring
              (ring_of_integers (l:B ring)) (Q:B->bool))`;
             `\f:B->B. {b | b IN ring_carrier(ring_of_integers l) /\ f b IN Q}`]
      RING_PRODUCT_IMAGE_GEN) o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!x P. x IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
          prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
        ==> (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P IN
            ring_carrier(fraction_ring(adic_completion_ring
                           (ring_of_integers l) P))`
  (LABEL_TAC "wc") THENL
   [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                RING_OF_INTEGERS] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f. {b | b IN ring_carrier(ring_of_integers l) /\ f b IN Q})
          (group_carrier(galois_group(k,l) (h:A->B))) =
    {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      EXPAND_TAC "p" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                      RING_HOMOMORPHISM_RING_OF_INTEGERS];
        SUBGOAL_THEN `(f:B->B)((h:A->B) a) = h a` (fun th ->
            ASM_REWRITE_TAC[th])
        THEN FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
        ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                     `P:B->bool`; `Q:B->bool`]
        NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `P:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
    MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      concl th = `(f0:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(galois_group(k,l) (h:A->B)) /\
         {b | b IN ring_carrier(ring_of_integers l) /\ x b IN Q} = P} =
    IMAGE (\d. (f0:B->B) o d) (group_carrier(decomposition_group(k,l) h P))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
    X_GEN_TAC `f:B->B` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `inverse(f0:B->B) o (f:B->B)` THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE] THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; IMAGE_o] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (f0:B->B) P = Q` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; IMAGE_ID];
      DISCH_THEN(X_CHOOSE_THEN `d:B->B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `(f0:B->B) o (d:B->
                         B)`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; IMAGE_o]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:B->B`; `e:B->B`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN REWRITE_TAC[o_THM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `inverse(f0:B->B)`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(decomposition_group(k,l) (h:A->B) P)
        ==> d IN group_carrier(galois_group(k,l) h) /\ IMAGE d P = P /\
            ring_isomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers l) P),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) d P P)`
  (LABEL_TAC "dp") THENL
   [X_GEN_TAC `d:B->B` THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                   `d:B->B`; `P:B->bool`; `P:B->bool`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers l) P),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
       (f0:B->B) P Q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                   `f0:B->B`; `P:B->bool`; `Q:B->bool`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (group_carrier(decomposition_group(k,l) (h:A->B) P))
     (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
       (f0:B->B) P Q o
      (\d. adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
            d P P ((w:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN
    X_GEN_TAC `d:B->B` THEN DISCH_TAC THEN
    USE_THEN "dp" (MP_TAC o SPEC `d:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(f0:B->B) o (d:B->B)`;
                   `w:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                   `P:B->bool`; `Q:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; IMAGE_o] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_COMPOSE THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      USE_THEN "wc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT
      (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
        (ASSUME `ring_isomorphism
          (fraction_ring(adic_completion_ring (ring_of_integers l) P),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
            (f0:B->B) P Q)`))) o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k,l) (h:A->B))` THEN
      ASM_REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      X_GEN_TAC `d:B->B` THEN DISCH_TAC THEN
      USE_THEN "dp" (MP_TAC o SPEC `d:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      BETA_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC
       `fraction_ring(adic_completion_ring (ring_of_integers l) (P:B->bool))`
      THEN ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      USE_THEN "wc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                 `(w:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P`]
    NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "wc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_GALOIS THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let INFINITE_IDELE_GALOIS_NORM_COMPONENT = prove
 (`!k l (h:A->B) z g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ g IN complex_embeddings l
        ==> cproduct (group_carrier(galois_group(k,l) h))
             (\f. infinite_adele_transport (l,l) f z g) =
            infinite_adele_transport (k,l) h
             (infinite_idelic_norm (k,l) h z) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B)) IN
    complex_embeddings k`
  ASSUME_TAC THENL [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_COMPOSE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[infinite_adele_transport; infinite_idelic_norm;
                  RESTRICTION] THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->complex`; `k:A ring`; `l:B ring`;
                 `complex_ring`]
    GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING] THEN
    UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism_extensions (k,l,complex_ring)
     (h,RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))) =
    ring_homomorphism_extensions (k,l,complex_ring) (h,g o h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_homomorphism_extensions; EXTENSION; IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(SYM(MATCH_MP (SET_RULE
      `(!x. x IN s ==> (f:A->B) x IN t) /\
       (!y. y IN t ==> ?x. x IN s /\ f x = y) ==> IMAGE f s = t`)
      (CONJUNCT2(REWRITE_RULE[BIJ; SURJ] th)))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT1(REWRITE_RULE[BIJ; INJ] th)))) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[o_THM]);;

let IDELE_GALOIS_NORM = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ ring_unit (adele_ring l) y
        ==> group_module_norm (galois_group(k,l) h)
             (unit_group(adele_ring l),
              \n x. group_zpow (unit_group(adele_ring l)) x n)
             (adele_transport (l,l)) y =
            adele_transport (k,l) h (idelic_norm (k,l) h y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "aut" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
                             (adele_transport (l,l) f)`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_norm; FST] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) UNIT_GROUP_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(l:B ring)` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [adele_transport] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> adele_transport (l,l) f y IN ring_carrier(adele_ring l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`\g:B->B. adele_transport (l:B ring,l) g (y:((B->complex)->
        complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (ISPECL [`infinite_adele_ring(l:B ring)`;
                `finite_adele_ring(ring_of_integers(l:B ring))`] th))) THEN
    REWRITE_TAC[GSYM adele_ring] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC])
   [RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND] THEN
  REWRITE_TAC[idelic_norm; o_DEF; adele_transport; FST; SND] THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring l) (FST (y:((B->complex)->
      complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))) /\
                ring_unit (finite_adele_ring(ring_of_integers l)) (SND y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (adele_ring l) (y:((B->complex)->complex)#((B->
       bool)->(num->B->bool)#(num->B->bool)->bool))` THEN
    SPEC_TAC(`(y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
        bool)->bool))`,`y:((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
    ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THENL
     [SUBGOAL_THEN
       `ring_homomorphism(infinite_adele_ring l,complex_ring)
                         (\z:(B->complex)->complex. z g)`
      ASSUME_TAC THENL
       [REWRITE_TAC[infinite_adele_ring] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        MP_TAC(ISPECL [`\g:B->complex. complex_ring`;
                       `complex_embeddings(l:B ring)`; `g:B->complex`]
          RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\f:B->B. infinite_adele_transport (l:B ring,l) f
                                (FST (y:((B->complex)->complex)#((B->bool)->
                                    (num->B->bool)#(num->B->bool)->bool)))`;
                     `group_carrier(galois_group(k,l) (h:A->B))`]
       (MATCH_MP RING_HOMOMORPHISM_PRODUCT
         (ASSUME `ring_homomorphism(infinite_adele_ring l,complex_ring)
                    (\z:(B->complex)->complex. z g)`))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
        BETA_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
        ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_RING_PRODUCT] THEN
      MATCH_MP_TAC INFINITE_IDELE_GALOIS_NORM_COMPONENT THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`infinite_adele_ring(l:B ring)`;
                     `group_carrier(galois_group(k,l) (h:A->B))`;
                     `\f:B->B. infinite_adele_transport (l:B ring,l) f
                                (FST (y:((B->complex)->complex)#((B->bool)->
                                    (num->B->bool)#(num->B->bool)->
                                        bool)))`] RING_PRODUCT) THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                  EXTENSIONAL] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B->complex` o CONJUNCT1 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
  THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (finite_adele_ring(ring_of_integers l),
        fraction_ring(adic_completion_ring (ring_of_integers l) Q))
       (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x Q)`
    ASSUME_TAC THENL
     [REWRITE_TAC[finite_adele_ring] THEN
      MP_TAC(ISPECL
       [`\Q. fraction_ring(adic_completion_ring (ring_of_integers l)
                            (Q:B->bool))`;
        `{Q | prime_ideal (ring_of_integers l) Q /\
              ~(Q = {ring_0(ring_of_integers (l:B ring))})}`;
        `\Q. IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) (Q:B->bool))
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) Q) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers l) Q))`;
        `Q:B->bool`] RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\f:B->B. finite_adele_transport
                              (ring_of_integers l,ring_of_integers (l:B ring)) f
                              (SND (y:((B->complex)->complex)#((B->bool)->
                                  (num->B->bool)#(num->B->bool)->bool)))`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (ASSUME `ring_homomorphism
                 (finite_adele_ring(ring_of_integers l),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x Q)`)))
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `finite_adele_ring(ring_of_integers(l:B ring))` THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `SND (y:((B->complex)->complex)#((B->bool)->(num->B->
                       bool)#(num->B->bool)->bool))`; `Q:B->bool`]
      FINITE_IDELE_GALOIS_NORM_COMPONENT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(l:B ring))`;
                   `group_carrier(galois_group(k,l) (h:A->B))`;
                   `\f:B->B. finite_adele_transport
                              (ring_of_integers l,ring_of_integers (l:B ring)) f
                              (SND (y:((B->complex)->complex)#((B->bool)->
                                  (num->B->bool)#(num->B->bool)->
                                      bool)))`] RING_PRODUCT) THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL; RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Invariant idele classes. For a cyclic Galois group, by Hilbert 90 the     *)
(* invariant idele classes are the classes of the base changes of the ideles *)
(* of k (IDELE_CLASS_INVARIANTS).                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_INVARIANT = prove
 (`!k l (h:A->B) s x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        x IN group_carrier(unit_group(adele_ring l)) /\
        group_div (unit_group(adele_ring l)) (adele_transport (l,l) s x) x IN
        principal_ideles l
        ==> ?a. a IN group_carrier(unit_group(adele_ring k)) /\
                group_div (unit_group(adele_ring l)) x
                          (adele_transport (k,l) h a) IN
                principal_ideles l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; group_div] THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 (LABEL_TAC "c")
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act") (LABEL_TAC "aut")) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
                             (adele_transport (l,l) f)`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(l,adele_ring l) (adele_map(l:B ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (l,l) s x =
    ring_mul (adele_ring l) (adele_map l c)
     (x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
         bool))`
  ASSUME_TAC THENL
   [REMOVE_THEN "c" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `adele_transport (l,l) s
       (x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool))
      IN ring_carrier(adele_ring l)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_MUL_LINV; RING_MUL_RID];
    REMOVE_THEN "c" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_unit (adele_ring l) (adele_transport (l,l) f (x:((B->
            complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
                bool)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(l:B ring)` THEN
    CONJ_TAC THENL [USE_THEN "hom" MATCH_MP_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product l (group_carrier(galois_group(k,l) (h:A->B)))
     (\f. f (c:B)) = ring_1 l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[RING_PRODUCT; RING_1] THEN
    MP_TAC(ISPECL [`l:B ring`; `adele_ring(l:B ring)`; `adele_map(l:B ring)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\f:B->B. f (c:B)`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
         (ASSUME `ring_monomorphism(l,adele_ring l) (adele_map(l:B ring))`))))
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l) f (adele_map l (c:B)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "aut" (MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP (ASSUME
       `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_RCANCEL THEN EXISTS_TAC `adele_ring(l:B ring)` THEN
    EXISTS_TAC
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l) f (x:((B->complex)->complex)#((B->bool)->
           (num->B->bool)#(num->B->bool)->bool)))` THEN
    REWRITE_TAC[RING_PRODUCT; RING_1] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IMP_REGULAR THEN
      ASM_SIMP_TAC[RING_UNIT_PRODUCT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l) f (x:((B->complex)->complex)#((B->bool)->
           (num->B->bool)#(num->B->bool)->bool))) IN ring_carrier(adele_ring l)`
    ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN
    TRANS_TAC EQ_TRANS
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l)
             (group_mul (galois_group(k,l) h) f s) (x:((B->complex)->
                 complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
                     bool)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
                     `adele_ring(l:B ring)`;
                     `\f:B->B. adele_transport (l:B ring,l) f (x:((B->
                         complex)->complex)#((B->bool)->(num->B->bool)#(num->
                             B->bool)->bool))`;
                     `s:B->B`] RING_PRODUCT_GROUP_TRANSLATION) THEN
      ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "act" (MP_TAC o SPECL [`f:B->B`; `s:B->B`; `(x:((B->complex)->
        complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`] o
      CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [group_action]) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "hom" (MP_TAC o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(MP_TAC o SPECL [`adele_map l (c:B)`; `(x:((B->complex)->
        complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`]) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->B`; `c:B`]
    HILBERT_90_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (s:B->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (b:B) /\ ring_unit l ((s:B->B) b)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT];
      DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (ring_mul (adele_ring l) (x:((B->complex)->
       complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool)) (adele_map l (b:B)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (l,l) s (ring_mul (adele_ring l) (x:((B->complex)->
       complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool)) (adele_map l (b:B))) =
    ring_mul (adele_ring l) x (adele_map l b)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o C MATCH_MP (ASSUME
     `(s:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(MP_TAC o SPECL [`(x:((B->complex)->complex)#((B->bool)->(num->
        B->bool)#(num->B->bool)->bool))`; `adele_map l (b:B)`]) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "aut" (MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP (ASSUME
     `(s:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`l:B ring`; `adele_ring(l:B ring)`; `adele_map(l:B ring)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring l) (adele_map l (ring_inv l ((s:B->B) b)))
               (adele_map l (s b)) = ring_1 (adele_ring l)`
    MP_TAC THENL
     [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
       (CONJ (MATCH_MP RING_INV
               (MATCH_MP RING_UNIT_IN_CARRIER
                 (ASSUME `ring_unit l ((s:B->B) b)`)))
             (MATCH_MP RING_UNIT_IN_CARRIER
               (ASSUME `ring_unit l ((s:B->B) b)`))))]) THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c x:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r /\ x IN ring_carrier r
                    ==> ring_mul r b c = ring_1 r
                        ==> ring_mul r (ring_mul r (ring_mul r a b) x) c =
                            ring_mul r x a`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_INV;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> adele_transport (l,l) f
             (ring_mul (adele_ring l) (x:((B->complex)->complex)#((B->bool)->
                 (num->B->bool)#(num->B->bool)->bool)) (adele_map l (b:B))) =
            ring_mul (adele_ring l) x (adele_map l b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(k,l) (h:A->B)`;
      `group_stabilizer (galois_group(k,l) (h:A->B)) (adele_transport (l,l))
        (ring_mul (adele_ring l) (x:((B->complex)->complex)#((B->bool)->(num->
            B->bool)#(num->B->bool)->bool)) (adele_map l (b:B)))`;
      `{s:B->B}`] SUBGROUP_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[SING_SUBSET; group_stabilizer; IN_ELIM_THM];
        MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
        EXISTS_TAC `ring_carrier(adele_ring(l:B ring))` THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
      ASM_REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_mul (adele_ring l) (x:((B->complex)->complex)#((B->
                     bool)->(num->B->bool)#(num->B->bool)->
                         bool)) (adele_map l (b:B))`]
    IDELE_BASECHANGE_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_inv l (b:B)` THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
  MP_TAC(ISPECL [`l:B ring`; `adele_ring(l:B ring)`; `adele_map(l:B ring)`]
    RING_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `ring_unit (adele_ring l) (adele_map l (b:B))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_UNIT_IN_CARRIER] THEN
  MATCH_MP_TAC(RING_RULE
   `!r x y u:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                u IN ring_carrier r /\ ring_mul r x y = ring_1 r
                ==> ring_mul r x (ring_mul r y u) = u`) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_RINV]);;

let IDELE_CLASS_INVARIANTS = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> group_invariants (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l))) =
            IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
                   adele_transport (k,l) h)
                  (group_carrier(unit_group(adele_ring k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(unit_group(adele_ring k))
        ==> adele_transport (k,l) (h:A->B) a IN
            group_carrier(unit_group(adele_ring l))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(k:A ring)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_invariants; QUOTIENT_MODULE_ALT; FST] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
               ABELIAN_UNIT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; o_THM] THEN
  X_GEN_TAC `c:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:((B->complex)->complex)#((B->bool)->(num->B->
         bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC) (MP_TAC o SPEC `s:B->
             B`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `galois_group(k,l) (h:A->B)`;
      `(unit_group(adele_ring l),
        \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
      `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`;
      `s:B->B`; `x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
          bool)->bool)`] GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `adele_transport (l,l) s (x:((B->complex)->complex)#((B->bool)->(num->B->
         bool)#(num->B->bool)->bool)) IN
      group_carrier(unit_group(adele_ring l))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "group_module")) THEN
      REWRITE_TAC[group_action; FST] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `x:((B->
        complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
      IDELE_CLASS_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ];
    DISCH_THEN(X_CHOOSE_THEN `a:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `adele_transport (k,l) (h:A->B) a` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`integer_ring`; `galois_group(k,l) (h:A->B)`;
        `(unit_group(adele_ring l),
          \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
        `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`;
        `f:B->B`; `adele_transport (k,l) (h:A->B) a`]
       GROUP_QUOTIENT_MODULE_ACTION) THEN
      ASM_SIMP_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool)) IN group_carrier(unit_group(adele_ring k))` THEN
      SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate group H^0_T(G, C_l). The norm classes of C_l are the classes of  *)
(* the base changes of the idelic norms, and H^0_T(G, C_l) is isomorphic to  *)
(* I_k/k^x N(I_l) (IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT).             *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_NORMS = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> group_image
             (FST(quotient_module
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l)),
              FST(quotient_module
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l)))
             (group_module_norm (galois_group(k,l) h)
               (quotient_module
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l))
               (group_quotient_module_action
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l) (adele_transport (l,l)))) =
            IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
                   adele_transport (k,l) h o idelic_norm (k,l) h)
                  (group_carrier(unit_group(adele_ring l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "rc") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `(quotient_module
       (unit_group(adele_ring (l:B ring)),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l))`;
    `adele_transport (l:B ring,l)`;
    `(group_quotient_module_action
       (unit_group(adele_ring (l:B ring)),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l) (adele_transport (l,l)))`;
    `right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)`]
   GROUP_MODULE_HOMOMORPHISM_NORM) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(ASSUME_TAC o GSYM) THEN
  REWRITE_TAC[group_image] THEN USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FST] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `d:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:((B->complex)->complex)#((B->bool)->(num->B->
       bool)#(num->B->bool)->bool)->bool` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `y:((B->complex)->complex)#((B->bool)->(num->B->
          bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
        bool)->bool)` THEN ASM_SIMP_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC IDELE_GALOIS_NORM THEN
    UNDISCH_TAC `(y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
        B->bool)->bool)) IN group_carrier(unit_group(adele_ring l))` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `y:((B->complex)->complex)#((B->bool)->(num->B->
        bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `right_coset (unit_group(adele_ring l)) (principal_ideles l)
       (y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC IDELE_GALOIS_NORM THEN
      UNDISCH_TAC `(y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
          B->bool)->bool)) IN group_carrier(unit_group(adele_ring l))` THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      EXISTS_TAC `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
          B->bool)->bool)` THEN ASM_REWRITE_TAC[]]]);;

let IDELE_CLASS_NORM_KERNEL = prove
 (`!k l (h:A->B) a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        a IN group_carrier(unit_group(adele_ring k))
        ==> (right_coset (unit_group(adele_ring l)) (principal_ideles l)
              (adele_transport (k,l) h a) IN
             IMAGE (right_coset (unit_group(adele_ring l))
               (principal_ideles l) o
                    adele_transport (k,l) h o idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))) <=>
             a IN group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                   (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "map") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring k),unit_group(adele_ring l))
                       (adele_transport (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier(unit_group(adele_ring k))
         ==> adele_transport (k,l) (h:A->B) a IN
             group_carrier(unit_group(adele_ring l))) /\
    (!y. y IN group_carrier(unit_group(adele_ring l))
         ==> idelic_norm (k,l) (h:A->B) y IN
             group_carrier(unit_group(adele_ring k)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE])
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(k:A ring)`)) THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(unit_group(adele_ring k))
        ==> (adele_transport (k,l) (h:A->B) b IN principal_ideles l <=>
             b IN principal_ideles k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PRINCIPAL_IDELES_BASECHANGE_EQ THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; o_THM; IN_GROUP_SETMUL] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN
     `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
         bool)`
     STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `right_coset (unit_group(adele_ring l)) (principal_ideles l)
       (adele_transport (k,l) (h:A->B) a) =
      right_coset (unit_group(adele_ring l)) (principal_ideles l)
       (adele_transport (k,l) h (idelic_norm (k,l) h y))` THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    MP_TAC(SPECL [`a:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                  `idelic_norm (k,l) (h:A->B) (y:((B->complex)->complex)#((B->
                      bool)->(num->B->bool)#(num->B->bool)->bool))`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV (ASSUME
       `group_homomorphism (unit_group(adele_ring k),unit_group(adele_ring l))
                           (adele_transport (k,l) (h:A->B))`))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_TAC THEN
    EXISTS_TAC `group_div (unit_group(adele_ring k)) a
                 (idelic_norm (k,l) (h:A->B) y)` THEN
    EXISTS_TAC `idelic_norm (k,l) (h:A->B) y` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC
       `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool)`
      THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID]];
    DISCH_THEN(X_CHOOSE_THEN `p:((A->complex)->complex)#
                                ((A->bool)->(num->A->bool)#(num->A->bool)->
                                    bool)`
     (X_CHOOSE_THEN `n:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN
         `y:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
         STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
    EXISTS_TAC
     `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
         bool)`
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))
      IN group_carrier(unit_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `idelic_norm (k,l) (h:A->B) (y:((B->complex)->complex)#((B->bool)->(num->
         B->bool)#(num->B->bool)->bool)) IN
      group_carrier(unit_group(adele_ring k)) /\
      group_mul (unit_group(adele_ring k)) (p:((A->complex)->complex)#((A->
          bool)->(num->A->bool)#(num->A->bool)->bool))
       (idelic_norm (k,l) h y) IN group_carrier(unit_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    MP_TAC(SPECL [`group_mul (unit_group(adele_ring k))
                    (p:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                    (idelic_norm (k,l) (h:A->B) (y:((B->complex)->
                        complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
                            bool)))`;
                  `idelic_norm (k,l) (h:A->B) (y:((B->complex)->complex)#((B->
                      bool)->(num->B->bool)#(num->B->bool)->bool))`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV (ASSUME
       `group_homomorphism (unit_group(adele_ring k),unit_group(adele_ring l))
                           (adele_transport (k,l) (h:A->B))`))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_DIV] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID]]);;

let IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))
            isomorphic_group
            FST(group_tate_cohomology_0 (galois_group(k,l) h)
                 (quotient_module
                   (unit_group(adele_ring l),
                    \n x. group_zpow (unit_group(adele_ring l)) x n)
                   (principal_ideles l))
                 (group_quotient_module_action
                   (unit_group(adele_ring l),
                    \n x. group_zpow (unit_group(adele_ring l)) x n)
                   (principal_ideles l) (adele_transport (l,l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] IDELE_CLASS_INVARIANTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] IDELE_CLASS_NORMS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_tate_cohomology_0; QUOTIENT_MODULE_ALT; FST] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN
   `(principal_ideles l) normal_subgroup_of unit_group(adele_ring(l:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring k),unit_group(adele_ring l))
                       (adele_transport (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `C = quotient_group (unit_group(adele_ring l)) (principal_ideles(l:B ring))`
  THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring k),C)
     (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
      adele_transport (k,l) (h:A->B)) /\
    group_homomorphism(unit_group(adele_ring l),C)
     (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
      adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
           EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
           ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET]) THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (right_coset (unit_group(adele_ring l))
    (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))) subgroup_of C
                /\ (IMAGE
                (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) subgroup_of C`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[group_image] (MATCH_MP SUBGROUP_GROUP_IMAGE (ASSUME
       `group_homomorphism(unit_group(adele_ring k),C)
         (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
          adele_transport (k,l) (h:A->B))`)));
      MP_TAC(REWRITE_RULE[group_image] (MATCH_MP SUBGROUP_GROUP_IMAGE (ASSUME
       `group_homomorphism(unit_group(adele_ring l),C)
         (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
          adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)`)))] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (right_coset (unit_group(adele_ring l))
    (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) SUBSET
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k))))` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    DISCH_TAC THEN EXISTS_TAC `idelic_norm (k,l) (h:A->B) y` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `group_homomorphism
      (unit_group(adele_ring l),unit_group(adele_ring k))
      (idelic_norm (k,l) (h:A->B))`)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(subgroup_generated C
    (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))))` ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN EXPAND_TAC "C" THEN
    MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (right_coset (unit_group(adele_ring l))
    (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) normal_subgroup_of
                subgroup_generated C
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`;
    `quotient_group (subgroup_generated C
      (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))))
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l))))`;
    `right_coset (subgroup_generated C
      (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))))
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) o
     (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
      adele_transport (k,l) (h:A->B))`] FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated C
      (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k))))` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; SUBSET_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!a b c d. a = b /\ c = d
              ==> quotient_group (G:Z group) a isomorphic_group (c:W group)
                  ==> quotient_group G b isomorphic_group d`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN
    ASM_CASES_TAC `(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool)) IN group_carrier(unit_group(adele_ring k))` THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        REWRITE_TAC[IN_IMAGE; o_THM] THEN EXISTS_TAC `a:((A->complex)->
            complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC IDELE_CLASS_NORM_KERNEL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((a:((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->
              bool)) IN group_carrier(unit_group(adele_ring k)))` THEN
      REWRITE_TAC[CONTRAPOS_THM; IN_GROUP_SETMUL] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `(x:((A->complex)->complex)#((A->bool)->(num->A->
           bool)#(num->A->bool)->bool)) IN principal_ideles k` THEN
        MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET (MATCH_MP
          PRINCIPAL_IDELES_SUBGROUP (ASSUME `number_field(k:A ring)`))) THEN
        SET_TAC[];
        UNDISCH_TAC `(y:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool)) IN IMAGE (idelic_norm (k,l) (h:A->B))
                      (group_carrier(unit_group(adele_ring l)))` THEN
        MP_TAC(CONJUNCT1(REWRITE_RULE[group_homomorphism] (ASSUME
         `group_homomorphism
          (unit_group(adele_ring l),unit_group(adele_ring k))
          (idelic_norm (k,l) (h:A->B))`))) THEN
        SET_TAC[]]];
    REWRITE_TAC[group_image] THEN
    MATCH_MP_TAC(MESON[SUBGROUP_GENERATED_GROUP_CARRIER]
     `s = group_carrier G ==> subgroup_generated (G:Z group) s = G`) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SIMPLE_IMAGE;
      GSYM IMAGE_o] THEN REWRITE_TAC[o_ASSOC; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The first inequality. For l/k cyclic the norm index [I_k : k^x N(I_l)] is *)
(* finite and divisible by [l:k] (NUMBER_FIELD_FIRST_INEQUALITY).            *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FIRST_INEQUALITY = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
            extension_degree(k,l) h divides
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_GROUP_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  MATCH_MP_TAC(MESON[CARD_EQ_CARD; NUMBER_RULE
    `!a b x:num. b = a * x ==> a divides b`]
   `!s:Z->bool t:W->bool n m.
        (FINITE s <=> FINITE t) /\ FINITE t /\ CARD t = n * m
        ==> s =_c t ==> FINITE s /\ n divides CARD s`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
