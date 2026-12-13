(* ========================================================================= *)
(* Eigenvectors of the Hecke operators on H1 of Gamma_H(M) over an           *)
(* algebraically closed field (cohcarrier_h1, cohcarrier.ml), M =            *)
(* twlevel_level N r t qv. Let O be a principal ideal domain that is local   *)
(* with maximal ideal m and m-adically complete, alg a surjection of O onto  *)
(* the field k with kernel m, h a ring monomorphism of O into an             *)
(* algebraically closed field kf, and lam a ring homomorphism from the Hecke *)
(* ring twlevel_hecke_ring (twheckering.ml) to kf that agrees with h on O.   *)
(* Then there are a character e of the units mod M, a nonzero class c of H1  *)
(* with coefficients kf and values mu j such that c is an eigenvector of     *)
(* every T_l (l a prime outside S and prime to M) with eigenvalue lam of the *)
(* operator of l, of each U-operator at qv j with eigenvalue mu j, and of    *)
(* each diamond operator <u> with eigenvalue e u; e u = lam of the diamond   *)
(* of u on twlevel_hr N r t qv, e is trivial on H, and mu j - h a is a root  *)
(* of a monic polynomial with lower coefficients in h(m) whenever alg a =    *)
(* alpha j (TWLEVEL_HECKE_RING_EXISTS_EIGENVECTOR_H1_OF_ALG_HOM).            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/eigenchar.ml";;
needs "FLT/cohbasechange.ml";;
needs "FLT/heckeopcomm.ml";;
needs "FLT/heckedatamlfree.ml";;
needs "FLT/twringfinite.ml";;
needs "FLT/twcores.ml";;

(* ========================================================================= *)
(* A ring homomorphism from a subring into an algebraically closed field     *)
(* extends to every integral extension                                       *)
(* (RING_HOMOMORPHISM_EXTEND_INTEGRAL_ALGEBRAICALLY_CLOSED).                 *)
(* ========================================================================= *)
let RING_HOMOMORPHISM_EXTEND_INTEGRAL_ALGEBRAICALLY_CLOSED = prove
 (`!(r:A ring) (s:B ring) (k:C ring) (i:A->B) (f:A->C).
        integral_extension (r,s) i /\ ring_monomorphism (r,s) i /\
        algebraically_closed_field k /\ ring_homomorphism (r,k) f
        ==> ?g. ring_homomorphism (s,k) g /\
                !x. x IN ring_carrier r ==> g (i x) = f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `prime_ideal r (ring_kernel(r,k) (f:A->C))` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `i:A->B`;
                 `ring_kernel(r,k) (f:A->C)`] LYING_OVER_INTEGRAL_EXTENSION)
                     THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a = ring_0(r:A ring)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(r,s) (i:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SMT_TAC[RING_0; RING_HOMOMORPHISM_0];
      ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lo")))] THEN
  SUBGOAL_THEN `ring_ideal s (q:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[prime_ideal; proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(l:((B->bool)#(B->bool)->bool) ring)
       (u:(B->bool)->((B->bool)#(B->bool)->bool)).
        field l /\ ring_monomorphism(quotient_ring s q,l) u
        ==> ?g. ring_homomorphism (s,k) g /\
                !x. x IN ring_carrier r ==> g ((i:A->B) x) = (f:A->C) x`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o ISPECL
     [`fraction_ring(quotient_ring s (q:B->bool))`;
      `ring_fractionate (quotient_ring s (q:B->bool))
         {a | ring_regular (quotient_ring s q) a}`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `quotient_ring s (q:B->bool)`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING; field_of_fractions] THEN
    MESON_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `psi = \y:B. (u:(B->bool)->((B->bool)#(B->bool)->bool)) (ring_coset
      s q y)` THEN
  SUBGOAL_THEN `ring_homomorphism(s,l) (psi:B->((B->bool)#(B->bool)->bool))`
      ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN
    SUBGOAL_THEN `(\y:B. (u:(B->bool)->((B->bool)#(B->bool)->bool)) (ring_coset
        s q y)) =
                  u o ring_coset s q` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring s (q:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) (\a:A.
      (psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) a))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\a:A. (psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) a)) =
       psi o i`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  ABBREV_TAC `r0 = ring_image (r,l) (\a:A. (psi:B->((B->bool)#(B->bool)->bool))
      ((i:A->B) a))` THEN
  SUBGOAL_THEN `(r0:((B->bool)#(B->bool)->bool)->bool) subring_of l` ASSUME_TAC
      THENL
   [EXPAND_TAC "r0" THEN MATCH_MP_TAC SUBRING_RING_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism(r,subring_generated l r0)
      (\a:A. (psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) a))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_epimorphism; RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "r0" THEN REWRITE_TAC[ring_image; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r /\ (psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B)
       a) = ring_0 l
          ==> (f:A->C) a = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset s q ((i:A->B) a) = ring_0(quotient_ring s q)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(quotient_ring s q,l)
                     (u:(B->bool)->((B->bool)#(B->bool)->bool))` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
      REWRITE_TAC[RING_0] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:B ring` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
        ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism(quotient_ring s q,l)
                 (u:(B->bool)->((B->bool)#(B->bool)->bool))`)] THEN
      UNDISCH_TAC `(psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) a) = ring_0 l`
          THEN
      EXPAND_TAC "psi" THEN REWRITE_TAC[];
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]] THEN
    DISCH_TAC THEN
    USE_THEN "lo" (MP_TAC o SYM) THEN
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l
      (r0:((B->bool)#(B->bool)->bool)->bool)`; `k:C ring`;
                 `\a:A. (psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) a)`;
                     `f:A->C`]
    RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM;
                CONJUNCT2 SUBRING_GENERATED] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f0:((B->bool)#(B->bool)->bool)->C`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o BETA_RULE)))] THEN
  MP_TAC(ISPECL [`l:((B->bool)#(B->bool)->bool) ring`; `k:C ring`;
      `r0:((B->bool)#(B->bool)->bool)->bool`;
      `f0:((B->bool)#(B->bool)->bool)->C`]
    VALUATION_SUBRING_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:((B->bool)#(B->bool)->bool)->bool` (X_CHOOSE_THEN
      `m:((B->bool)#(B->bool)->bool)->bool`
    (X_CHOOSE_THEN `g:((B->bool)#(B->bool)->bool)->C` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier s ==>
      (psi:B->((B->bool)#(B->bool)->bool)) y IN v`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `l:((B->bool)#(B->bool)->bool) ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `subring_generated l
        (v:((B->bool)#(B->bool)->bool)->bool)`;
                   `l:((B->bool)#(B->bool)->bool) ring`; `i:A->B`;
                       `I:((B->bool)#(B->bool)->bool)->((B->bool)#(B->bool)
                       ->bool)`;
                   `\a:A. (psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) a)`;
                       `psi:B->((B->bool)#(B->bool)->bool)`; `y:B`]
      INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(r0:((B->bool)#(B->bool)->bool)->bool) SUBSET v` THEN
          EXPAND_TAC "r0" THEN
      REWRITE_TAC[ring_image];
      UNDISCH_TAC `integral_extension (r,s) (i:A->B)` THEN
      REWRITE_TAC[integral_extension] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `(g:((B->bool)#(B->bool)->bool)->C) o
      (psi:B->((B->bool)#(B->bool)->bool))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l (v:((B->bool)#(B->bool)->bool)->bool)` THEN
        ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(psi:B->((B->bool)#(B->bool)->bool)) ((i:A->B) x) IN r0`
        ASSUME_TAC THENL
     [EXPAND_TAC "r0" THEN REWRITE_TAC[ring_image; IN_IMAGE] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;
