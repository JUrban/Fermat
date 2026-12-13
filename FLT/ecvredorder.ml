(* ========================================================================= *)
(* Reduction of elliptic curves at a place: with good reduction, reduction   *)
(* preserves the order of a point when the order is a unit in the residue    *)
(* field; a curve over the integers with good reduction at p has nonzero     *)
(* discriminant in the residue field of every valuation subring lying over   *)
(* p; an integral model of a curve over Q has Galois-isomorphic n-torsion    *)
(* and the same irreducibility of its mod n representation; a curve over Q   *)
(* with good reduction at q has n-torsion unramified at q for q prime to n;  *)
(* and a Frobenius at q acts on the n-torsion with f(f(y)) + q y = a_q f(y); *)
(* reduction is a Frobenius-equivariant isomorphism of the n-torsion onto    *)
(* the n-torsion of the reduced curve; at a good prime the residue of an     *)
(* integral point is a nonsingular point of the reduced curve; and for a     *)
(* semistable model the mod p representation of an inertia element g at q <> *)
(* p has (rho(g) - 1)^2 = 0; and over an algebraically closed field of       *)
(* characteristic prime to n the n-torsion carries a nondegenerate           *)
(* alternating Galois-equivariant pairing (the Weil pairing ec_weil of       *)
(* Elliptic/ecweil.ml, which with Elliptic/frobtate.ml is in the closure of  *)
(* the needs).                                                               *)
(*                                                                           *)
(* As in FLT/ecvredtors.ml, the valuation ring is a valuation_subring v of   *)
(* the field k with maximal ideal m of subring_generated k v; reduction is   *)
(* ec_vreduce k v m; good reduction is ring_unit (subring_generated k v)     *)
(* (ec_disc ...); n a unit in the residue field is ~(ring_of_num k n IN m);  *)
(* the order of a point is group_element_order of ec_group; lying over a     *)
(* prime is valuation_lies_over (FLT/galrep.ml); good reduction at a prime   *)
(* of a curve over the integers is ec_good_prime_for (FLT/ecnotions.ml). An  *)
(* integral model (A1,...,A6) over Z of a curve (a1,...,a6) over Q is        *)
(* ec_rational_model (a1,...,a6) (real_of_int A1,...,real_of_int A6);        *)
(* torsion and Galois action as in FLT/eccovj.ml; irreducibility of the mod  *)
(* n representation is ec_galois_irreducible of the model over Q and the     *)
(* n-torsion being unramified at a prime is ec_galois_unramified_at          *)
(* (Elliptic/ecgalq.ml).                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 9 theorems of this file is kept.     *)

needs "Elliptic/ecflatgood.ml";;
needs "FLT/ecvredtors.ml";;
needs "FLT/ecnotions.ml";;

(* With good reduction, the reduction ec_vreduce k v m of a point P of order *)
(* N, N a unit in the residue field (~(ring_of_num k n IN m)), has order N.  *)
let EC_VREDUCE_VALUATION_ORDER =
  let lemma = prove
   (`!G H (f:A->B) x n s.
        group_homomorphism(G,H) f /\ x IN group_carrier G /\
        group_element_order G x = n /\
        (!y z. y IN s /\ z IN s /\ f y = f z ==> y = z) /\
        (!y. y IN group_carrier G /\ group_pow G y n = group_id G ==> y IN s)
        ==> group_element_order H (f x) = n`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (is_var o rand o concl)) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
      ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN NUMBER_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID; GROUP_POW_ID];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I
          [group_homomorphism] th))]) THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
      MATCH_MP_TAC GROUP_POW_ELEMENT_ORDER THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN
      ASM SET_TAC[]]) in
  prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 n P.
     field k /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\
     a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
     ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
     ~(ring_of_num k n IN m) /\
     P IN group_carrier(ec_group(k,a1,a2,a3,a4,a6)) /\
     group_element_order (ec_group(k,a1,a2,a3,a4,a6)) P = n
     ==> group_element_order
          (ec_group(quotient_ring (subring_generated k v) m,
                    ring_coset (subring_generated k v) m a1,
                    ring_coset (subring_generated k v) m a2,
                    ring_coset (subring_generated k v) m a3,
                    ring_coset (subring_generated k v) m a4,
                    ring_coset (subring_generated k v) m a6))
          (ec_vreduce k v m P) = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN
  EXISTS_TAC `ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
  EXISTS_TAC `ec_tors(k:A ring,a1,a2,a3,a4,a6) n` THEN
  ASM_SIMP_TAC[EC_VREDUCE_VALUATION_HOM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `n:num`]
      EC_VREDUCE_VALUATION_TORSION_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ (a2:A) IN ring_carrier k /\
    (a3:A) IN ring_carrier k /\ (a4:A) IN ring_carrier k /\
    (a6:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP; ec_tors; IN_ELIM_THM] THEN
  REWRITE_TAC[IN; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_points; ec_curve] THEN
  MESON_TAC[]);;
