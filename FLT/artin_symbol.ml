(* ========================================================================= *)
(* Artin symbols on ideles: the norm and Frobenius indices on the ideles     *)
(* congruent to 1. Let l/k be a cyclic Galois extension of number fields     *)
(* through h, unramified outside a finite set S of nonzero primes of O_k,    *)
(* and let m be a nonzero modulus of O_k supported on S. Write J_m for the   *)
(* group of ideles x with idele_adjuster k m x (ring_1 k)                    *)
(* (FLT/idele_adjusters.ml): the unit ideles that are congruent to 1         *)
(* modulo m at the primes containing m and positive at the real places. The  *)
(* idele Frobenius map art_S (idele_frobenius_outside of                     *)
(* FLT/idele_frobenius.ml) maps J_m onto Gal(l/k), so J_m/(J_m INTER ker     *)
(* art_S) has [l:k] elements, and J_m/(J_m INTER k^x N(I_l)) has [l:k]       *)
(* elements too. Moreover a unit idele that is congruent to 1 to the         *)
(* admissible depth at S and positive at the real places is an idelic norm   *)
(* from l (in the adjuster form). FLT/cyclotomic_reciprocity.ml combines     *)
(* these with the cyclotomic case into the reciprocity law.                  *)
(*                                                                           *)
(* The file loads FLT/idele_frobenius.ml, FLT/second_inequality.ml,          *)
(* FLT/ideleclass_cohomology.ml, FLT/localfield_normdepth.ml,                *)
(* FLT/localfield_galois.ml and FLT/idele_adjusters.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "FLT/idele_frobenius.ml";;
needs "FLT/second_inequality.ml";;
needs "FLT/ideleclass_cohomology.ml";;
needs "FLT/localfield_normdepth.ml";;
needs "FLT/localfield_galois.ml";;
needs "FLT/idele_adjusters.ml";;

(* ------------------------------------------------------------------------- *)
(* Prime ideles (PRIME_IDELE_EXISTS, IDELIC_NORM_PRIME_IDELE,                *)
(* IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE).                                     *)
(*                                                                           *)
(* For a nonzero prime P of O_k there is a prime idele: a unit idele with    *)
(* infinite part 1, components exactly 1 at the nonzero primes Q <> P and    *)
(* v_P = 1 (PRIME_IDELE_EXISTS, from FINITE_IDELE_UNIFORMIZER of             *)
(* FLT/ideles.ml). If Q over P has residue degree 1, the idelic norm of a    *)
(* prime idele at Q is a prime idele at P (IDELIC_NORM_PRIME_IDELE): away    *)
(* from P it is a product of norms of 1, and v_P comes from                  *)
(* FINITE_IDELIC_NORM_VALUATION of FLT/adele_basechange.ml. An idele with    *)
(* v_P = 1 at a nonzero prime P outside S and v = 0 at the other nonzero     *)
(* primes has art_S equal to Frob_P (IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE).   *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDELE_EXISTS = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?x. x IN group_carrier(unit_group(adele_ring k)) /\
                FST x = ring_1(infinite_adele_ring k) /\
                (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
                     ~(Q = P)
                     ==> SND x Q =
                         ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q))) /\
                finite_adele_valuation (ring_of_integers k) P (SND x) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    FINITE_IDELE_UNIFORMIZER) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `b = RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0(ring_of_integers k)})}
         (\Q. if Q = P then (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
              else ring_1(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) Q)))` THEN
  EXISTS_TAC `ring_1(infinite_adele_ring (k:A ring)),
              (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0(k:A ring)})
        ==> (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q =
            if Q = P then a P
            else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q))`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING;
                RING_UNIT_1] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING] o
      check (fun th -> can (term_match []
        `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
          (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`) (concl th))) THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "b" THEN ONCE_REWRITE_TAC[GSYM IN] THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      EXPAND_TAC "b" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_UNIT_1] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `Q:A->bool` THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) &&
        can (find_term
          ((=) `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`))
          (concl th))) THEN
      EXPAND_TAC "b" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPEC
       `subring_generated
         (fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) Q))
         (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
                 {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                        a})
                (ring_carrier (adic_completion_ring (ring_of_integers k) Q)))`
       RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P = a P`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `finite_adele_valuation (ring_of_integers k) P
        (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &1`)) THEN
    ASM_REWRITE_TAC[finite_adele_valuation]]);;

let IDELIC_NORM_PRIME_IDELE = prove
 (`!k:A ring l:B ring h P Q y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers l) h Q = 1 /\
        y IN group_carrier(unit_group(adele_ring l)) /\
        FST y = ring_1(infinite_adele_ring l) /\
        (!Q'. prime_ideal (ring_of_integers l) Q' /\ ~(Q' = {ring_0 l}) /\
              ~(Q' = Q)
              ==> SND y Q' =
                  ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q'))) /\
        finite_adele_valuation (ring_of_integers l) Q (SND y) = &1
        ==> idelic_norm (k,l) h y IN group_carrier(unit_group(adele_ring k)) /\
            FST(idelic_norm (k,l) h y) = ring_1(infinite_adele_ring k) /\
            (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
                  ~(P' = P)
                  ==> SND(idelic_norm (k,l) h y) P' =
                      ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P'))) /\
            finite_adele_valuation (ring_of_integers k) P
             (SND(idelic_norm (k,l) h y)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (l:B ring)))
      (SND(y:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    SPEC_TAC(`y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`,
             `y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q'. prime_ideal (ring_of_integers l) Q' /\ IMAGE (h:A->B) P SUBSET Q'
         ==> ~(Q' = {ring_0 l})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q':B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[idelic_norm; infinite_idelic_norm; INFINITE_ADELE_RING] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:A->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; complex_embeddings;
                                          IN_ELIM_THM];
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[idelic_norm; finite_idelic_norm; SND] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q':B->bool = Q)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                     `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q' = {ring_0(l:B ring)})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P':A->bool`;
                     `Q':B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ALGEBRA_NORM_1 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                   `Q':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[idelic_norm; SND] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `SND(y:((B->complex)->complex)#
                          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
                   `P:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `isum {Q' | prime_ideal (ring_of_integers l) Q' /\
                 IMAGE (h:A->B) P SUBSET Q'}
           (\Q'. if Q' = Q then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `Q':B->bool = Q` THEN ASM_REWRITE_TAC[] THENL
       [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN
       `finite_adele_valuation (ring_of_integers l) Q'
         (SND(y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))) = &0`
      (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q':B->bool`]
        FINITE_ADELE_VALUATION_1) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
      REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
      REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]]);;

let IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE = prove
 (`!k:A ring l:B ring h S P
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN S) /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> finite_adele_valuation (ring_of_integers k) Q (SND x) = &0) /\
        finite_adele_valuation (ring_of_integers k) P (SND x) = &1
        ==> idele_frobenius_outside (k,l) h S x =
            frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_frobenius_outside] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B)) {P}
     (\P. group_zpow (galois_group(k,l) h)
           (frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
           (finite_adele_valuation (ring_of_integers k) P
             (SND(x:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; IN_SING; RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_SUM_SING] THEN ASM_REWRITE_TAC[GROUP_ZPOW_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                 `@Q. prime_ideal (ring_of_integers l) Q /\
                      IMAGE (h:A->B) P SUBSET Q`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GROUP_ZPOW_1]);;

(* ------------------------------------------------------------------------- *)
(* The group J_m and admissible moduli (DEDEKIND_VALUATION_INV_CONGRUENT_1,  *)
(* IDELE_MUL_INV_COMPONENTS, IDELE_ADJUSTER_ONE, PRIME_IDELE_ADJUSTER_ONE,   *)
(* IDELE_ADJUSTER_ONE_SUBGROUP, IDELE_ADJUSTER_RATIO_ONE,                    *)
(* ADMISSIBLE_MODULUS_EXISTS).                                               *)
(*                                                                           *)
(* An idele x is an adjuster for m over 1 iff it is a unit idele whose       *)
(* component at each nonzero prime P containing m has valuation 0 and is 1   *)
(* or congruent to 1 to depth v_P(m), and whose real components have         *)
(* positive real part (IDELE_ADJUSTER_ONE). So a prime idele at a nonzero    *)
(* prime P not containing m (1 at infinity and at the primes other than P)   *)
(* is an adjuster for m over 1 (PRIME_IDELE_ADJUSTER_ONE). The finite        *)
(* components of a unit idele are nonzero elements of the completions        *)
(* (IDELE_COMPONENT_NONZERO of FLT/ideles.ml), products and inverses of      *)
(* unit ideles are taken componentwise (IDELE_MUL_INV_COMPONENTS), and       *)
(* congruence to 1 passes to inverses (DEDEKIND_VALUATION_INV_CONGRUENT_1,   *)
(* the companion of DEDEKIND_VALUATION_MUL_CONGRUENT_1 of                    *)
(* FLT/idele_adjusters.ml). Hence J_m is a subgroup of the ideles            *)
(* (IDELE_ADJUSTER_ONE_SUBGROUP), and u/a lies in J_m when u is an adjuster  *)
(* for m over a (IDELE_ADJUSTER_RATIO_ONE). For a finite set S of nonzero    *)
(* primes and any n there is a nonzero ideal m contained in exactly the      *)
(* primes of S with v_P(m) at least the depth 1 + (index p n + 1) v_P(p) at  *)
(* each P in S, where p is the residue characteristic                        *)
(* (ADMISSIBLE_MODULUS_EXISTS, by DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS).     *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_VALUATION_INV_CONGRUENT_1 = prove
 (`!r k (h:A->B) P n x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (r,k) h P x = &0 /\
        (x = ring_1 k \/
         &n <= dedekind_valuation (r,k) h P (ring_sub k x (ring_1 k)))
        ==> ~(ring_inv k x = ring_0 k) /\
            dedekind_valuation (r,k) h P (ring_inv k x) = &0 /\
            (ring_inv k x = ring_1 k \/
             &n <= dedekind_valuation (r,k) h P
                     (ring_sub k (ring_inv k x) (ring_1 k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  SUBGOAL_THEN `ring_unit k (x:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k x IN ring_carrier k /\ ring_mul k x (ring_inv k x) = ring_1 k:B`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k x = ring_0 k:B)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k x (ring_inv k x) = ring_1 k:B` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_INV; INT_NEG_0] THEN
  ASM_CASES_TAC `x = ring_1 k:B` THENL
   [ASM_REWRITE_TAC[RING_INV_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_inv k x) (ring_1 k) =
    ring_mul k (ring_neg k (ring_sub k x (ring_1 k))) (ring_inv k x):B`
  SUBST1_TAC THENL
   [MP_TAC(INST [`ring_inv k x:B`,`y:B`] (RING_RULE
     `ring_mul k x y = ring_1 k
      ==> ring_sub k y (ring_1 k) =
          ring_mul k (ring_neg k (ring_sub k x (ring_1 k))) (y:B)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_neg k (ring_sub k x (ring_1 k)) = ring_0 k:B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL; RING_NEG; RING_SUB; RING_1;
               DEDEKIND_VALUATION_INV] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_NEG; RING_SUB; RING_1;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_REWRITE_TAC[INT_NEG_0; INT_ADD_RID]);;

let IDELE_MUL_INV_COMPONENTS = prove
 (`!k:A ring x y.
        ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
        ==> (!g. g IN complex_embeddings k
                 ==> FST(ring_mul (adele_ring k) x y) g = FST x g * FST y g /\
                     FST(ring_inv (adele_ring k) x) g = inv(FST x g)) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> SND(ring_mul (adele_ring k) x y) P =
                     ring_mul (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                      (SND x P) (SND y P) /\
                     SND(ring_inv (adele_ring k) x) P =
                     ring_inv (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                      (SND x P))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p:(A->complex)->complex`;
    `q:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `p':(A->complex)->complex`;
    `q':(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (prod_ring (infinite_adele_ring k)
                        (finite_adele_ring (ring_of_integers k))) (p,q) =
    (ring_inv (infinite_adele_ring k) (p:(A->complex)->complex),
     ring_inv (finite_adele_ring (ring_of_integers k))
      (q:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REWRITE_TAC[PROD_RING; IN_CROSS; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  REWRITE_TAC[PROD_RING] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_INV_INFINITE_ADELE_RING] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers k):A})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k):A})}`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `\P. IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k)
                 (P:A->bool))
                 {a | ring_regular (adic_completion_ring
                        (ring_of_integers k) P) a})
               (ring_carrier(adic_completion_ring (ring_of_integers k) P))`;
    `q:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   RING_INV_RESTRICTED_PRODUCT_RING) THEN
  REWRITE_TAC[GSYM finite_adele_ring] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]);;

let IDELE_ADJUSTER_ONE = prove
 (`!k:A ring m x.
        number_field k
        ==> (idele_adjuster k m x (ring_1 k) <=>
             ring_unit (adele_ring k) x /\
             (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  m SUBSET P
                  ==> dedekind_valuation
                       (adic_completion_ring (ring_of_integers k) P,
                        fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
                       (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) P)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               a})
                       (ideal_generated
                         (adic_completion_ring (ring_of_integers k) P)
                         (IMAGE (adic_completion_ring_map
                                  (ring_of_integers k) P) P))
                       (SND x P) = &0 /\
                      (SND x P =
                       ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P)) \/
                       &(if m = {ring_0 k} then 0
                         else ideal_valuation (ring_of_integers k) P m) <=
                       dedekind_valuation
                        (adic_completion_ring (ring_of_integers k) P,
                         fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) P)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) P)
                                a})
                        (ideal_generated
                          (adic_completion_ring (ring_of_integers k) P)
                          (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) P) P))
                        (ring_sub (fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) P))
                          (SND x P)
                          (ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k)
                                                 P)))))) /\
             (!g. g IN real_embeddings k ==> &0 < Re(FST x g)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_adjuster; RING_1] THEN
  ASM_CASES_TAC
   `ring_unit (adele_ring k)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  ASM_SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; NUMBER_FIELD_IMP_FIELD;
               FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING_SUB;
              FINITE_ADELE_RING] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]);;

let PRIME_IDELE_ADJUSTER_ONE = prove
 (`!k:A ring m P pv.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(m SUBSET P) /\
        pv IN group_carrier(unit_group(adele_ring k)) /\
        FST pv = ring_1(infinite_adele_ring k) /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> SND pv Q =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q)))
        ==> idele_adjuster k m pv (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE
   (ASSUME `number_field(k:A ring)`)] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `(pv:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      group_carrier(unit_group(adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q:A->bool = P)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 field_of_fractions];
    ASM_REWRITE_TAC[INFINITE_ADELE_RING] THEN
    SIMP_TAC[RESTRICTION; real_embeddings; IN_ELIM_THM; RE_CX;
             REAL_LT_01]]);;

let IDELE_ADJUSTER_ONE_SUBGROUP = prove
 (`!k:A ring m.
        number_field k
        ==> {x | idele_adjuster k m x (ring_1 k)} subgroup_of
            unit_group(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE
   (ASSUME `number_field(k:A ring)`)] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_1] THEN
    REWRITE_TAC[adele_ring; PROD_RING; FST; SND] THEN
  REWRITE_TAC[FINITE_ADELE_RING; INFINITE_ADELE_RING] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS; real_embeddings; RE_CX;
           REAL_LT_01] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
         DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool) g.
      ring_unit (adele_ring k) x /\ g IN real_embeddings (k:A ring)
      ==> real(FST x g) /\ ~(FST x g = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
                RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; FST] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REAL_EMBEDDINGS_CNJ] o
      check (fun th -> concl th = `(g:A->complex) IN real_embeddings k`)) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_CNJ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `cnj`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `x:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                 `x:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                IDELE_MUL_INV_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_INV] THEN CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `m:A->bool`)) (concl th) &&
    can (find_term ((=)
                    `x:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`))
                       (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k) (P:A->bool))
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) (P:A->bool))
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
    `if m = {ring_0 k} then 0 else ideal_valuation (ring_of_integers k)
     (P:A->bool) m`;
    `SND (x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P`]
   DEDEKIND_VALUATION_INV_CONGRUENT_1) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 DVR_IMP_DEDEKIND] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_MESON_TAC[];
    SIMP_TAC[]];
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN real_embeddings k` THEN
    SIMP_TAC[real_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
    `real(FST (x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g) /\
                 &0 < Re(FST x g)` MP_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL] THEN
  SPEC_TAC(`FST (x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g`,
                   `z:complex`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC) THEN
  REWRITE_TAC[GSYM CX_INV; RE_CX; REAL_LT_INV_EQ]];
    MAP_EVERY X_GEN_TAC
      [`x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                     `y:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `x:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                 `y:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                IDELE_MUL_INV_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `m:A->bool`)) (concl th) &&
    can (find_term ((=)
                    `x:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`))
                       (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `m:A->bool`)) (concl th) &&
    can (find_term ((=)
                    `y:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`))
                       (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k) (P:A->bool))
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) (P:A->bool))
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
    `if m = {ring_0 k} then 0 else ideal_valuation (ring_of_integers k)
     (P:A->bool) m`;
    `SND (x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P`;
    `SND (y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P`]
   DEDEKIND_VALUATION_MUL_CONGRUENT_1) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 DVR_IMP_DEDEKIND] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_MESON_TAC[];
    SIMP_TAC[]];
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN real_embeddings k` THEN
    SIMP_TAC[real_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(real(FST (x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g) /\
                 &0 < Re(FST x g)) /\
    (real(FST (y:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g) /\
                 &0 < Re(FST y g))`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL] THEN
  SPEC_TAC(`FST (x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g`,
                   `z:complex`) THEN
  SPEC_TAC(`FST (y:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g`,
                   `w:complex`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)
                             (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
                              ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM CX_MUL; RE_CX] THEN MATCH_MP_TAC REAL_LT_MUL THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[RE_CX] THEN
  SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* IDELE_ADJUSTER_ONE_UNIT_IDELES: an idele z with valuation 0 at every      *)
(* finite place that is an adjuster of 1 for m lies in the unit ideles for m *)
(* (written out as the set of                                                *)
(* units of the adele ring with valuation 0 at every finite place, the       *)
(* congruence condition of idele_adjuster at every P dividing m and a        *)
(* positive real part at every real embedding).                              *)
(* ------------------------------------------------------------------------- *)

let IDELE_ADJUSTER_RATIO_ONE = prove
 (`!k:A ring m u a.
        number_field k /\ idele_adjuster k m u a
        ==> idele_adjuster k m (ring_div (adele_ring k) u (adele_map k a))
                           (ring_1 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[idele_adjuster] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (ring_div (adele_ring k) u (adele_map k (a:A)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_UNIT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_INV THEN
    MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; RING_1] THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL]);;

let ADMISSIBLE_MODULUS_EXISTS = prove
 (`!k:A ring n S.
        number_field k /\ FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> ?m. ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
                (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                     ==> (m SUBSET P <=> P IN S)) /\
                (!P. P IN S
                     ==> !p. prime p /\ ring_of_num k p IN P
                             ==> 1 + (index p n + 1) *
                                     ideal_valuation (ring_of_integers k) P
                                      (ideal_generated (ring_of_integers k)
                                        {ring_of_num k p})
                                 <= ideal_valuation (ring_of_integers k) P m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `\P. if P IN S
         then 1 + (index (ring_char(quotient_ring (ring_of_integers k) P)) n +
                   1) *
                  ideal_valuation (ring_of_integers k) P
                   (ideal_generated (ring_of_integers k)
                     {ring_of_num (k:A ring)
                       (ring_char(quotient_ring (ring_of_integers k) P))})
         else 0`]
   DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:A->bool` THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `m:A->bool`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN X_GEN_TAC `p:num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0(k:A ring)})`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(quotient_ring (ring_of_integers (k:A ring)) P) = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `p:num`]
      RING_OF_NUM_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Norms of deep units (NUMBER_FIELD_COMPLETION_NORM_DEPTH,                  *)
(* IDELIC_NORM_ADMISSIBLE_UNITS).                                            *)
(*                                                                           *)
(* Let l/k be Galois and let Q be a prime of O_l over a nonzero prime p of   *)
(* O_k. If d is at least the depth for n = [l:k], every z in the completion  *)
(* k_p with z = 1 or v_p(z - 1) >= d is the norm of an element of l_Q        *)
(* (NUMBER_FIELD_COMPLETION_NORM_DEPTH). This is DVR_UNIT_NORM_DEPTH of      *)
(* FLT/localfield_normdepth.ml for the complete discrete valuation ring of   *)
(* k_p. The local Galois group Gal(l_Q/k_p) is isomorphic to D_Q             *)
(* (NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP of                         *)
(* FLT/localfield_galois.ml), so its order divides [l:k]. The ramification   *)
(* of the residue prime comes from NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM *)
(* of FLT/second_inequality.ml, and ALGEBRA_TRACE_NORM_GALOIS turns the      *)
(* Galois product into algebra_norm. Suppose l/k is unramified outside S and *)
(* m is contained in each P in S with v_P(m) of at least the depth. Then     *)
(* every u in J_m with valuation 0 at the nonzero primes outside S is an     *)
(* idelic norm from l (IDELIC_NORM_ADMISSIBLE_UNITS). At the primes of S the *)
(* local norms come from NUMBER_FIELD_COMPLETION_NORM_DEPTH. Outside S they  *)
(* are the unramified norms of units                                         *)
(* (NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM of FLT/sidele_cohomology.ml).    *)
(* At the real places u is positive, and IDELIC_NORM_LOCAL_NORMS of          *)
(* FLT/adele_basechange.ml assembles the local norms.                        *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_NORM_DEPTH = prove
 (`!k:A ring l:B ring h p Q z d.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        (!q. prime q /\ ring_of_num k q IN p
             ==> 1 + (index q (extension_degree(k,l) h) + 1) *
                     ideal_valuation (ring_of_integers k) p
                      (ideal_generated (ring_of_integers k) {ring_of_num k q})
                 <= d) /\
        z IN ring_carrier(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) p)) /\
        (z = ring_1(fraction_ring(adic_completion_ring
                                   (ring_of_integers k) p)) \/
         &d <= dedekind_valuation
                (adic_completion_ring (ring_of_integers k) p,
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                  {a | ring_regular (adic_completion_ring
                                      (ring_of_integers k) p) a})
                (ideal_generated (adic_completion_ring (ring_of_integers k) p)
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
                (ring_sub (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) p))
                  z (ring_1(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) p)))))
        ==> ?y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                 (ring_of_integers l) Q)) /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p Q) y = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `R = adic_completion_ring (ring_of_integers (k:A ring)) p` THEN
  ABBREV_TAC `kp = fraction_ring(R:(num->A->bool) ring)` THEN
  ABBREV_TAC
   `lq = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                                            Q)` THEN
  ABBREV_TAC
   `hq = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
          (h:A->B) p Q` THEN
  ABBREV_TAC
   `g = ring_fractionate (R:(num->A->bool) ring) {a | ring_regular R a}` THEN
  ABBREV_TAC
   `M = ideal_generated (R:(num->A->bool) ring)
         (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) p)
                p)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `z = ring_1 (kp:((num->A->bool)#(num->A->bool)->bool) ring)` THENL
   [EXISTS_TAC `ring_1 (lq:((num->B->bool)#(num->B->bool)->bool) ring)` THEN
    ASM_REWRITE_TAC[RING_1] THEN MATCH_MP_TAC ALGEBRA_NORM_1 THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_char(quotient_ring R (M:(num->A->bool)->bool)) = q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_CHAR) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`; `q:num`]
      RING_OF_NUM_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `q:num`]
    NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  ABBREV_TAC `e = ideal_valuation (ring_of_integers (k:A ring)) p
                   (ideal_generated (ring_of_integers k)
                     {ring_of_num k q})` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `index`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field (kp:((num->A->bool)#(num->A->bool)->bool) ring) /\
    ring_monomorphism(R,kp)
     (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. w IN ring_carrier R /\ ~(w = ring_0 R) /\
        (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) w =
        ring_sub kp z (ring_1 kp)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`R:(num->A->bool) ring`;
      `kp:((num->A->bool)#(num->A->bool)->bool) ring`;
      `g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `M:(num->A->bool)->bool`] DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `ring_sub kp z
        (ring_1 (kp:((num->A->bool)#(num->A->bool)->bool) ring))` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `1 + (index q (extension_degree (k,l) (h:A->B)) + 1) * e <= d` THEN
      UNDISCH_TAC
       `&d <= dedekind_valuation (R,kp)
               (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) M
               (ring_sub kp z
                 (ring_1 (kp:((num->A->bool)#(num->A->bool)->bool) ring)))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:num->A->bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_sub kp z (ring_1 kp) =
      (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) w` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`R:(num->A->bool) ring`;
      `kp:((num->A->bool)#(num->A->bool)->bool) ring`;
      `g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_1 R) (w:num->A->bool) IN ring_carrier R /\
    (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (ring_add R (ring_1 R) w) = z /\
    ring_sub R (ring_add R (ring_1 R) w) (ring_1 R) = w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_1] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
          `ring_monomorphism(R,kp)
            (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`));
                   RING_1] THEN
      MP_TAC(ISPECL
       [`R:(num->A->bool) ring`;
        `kp:((num->A->bool)#(num->A->bool)->bool) ring`;
        `g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL
       [`kp:((num->A->bool)#(num->A->bool)->bool) ring`;
        `z:(num->A->bool)#(num->A->bool)->bool`;
        `ring_1 (kp:((num->A->bool)#(num->A->bool)->bool) ring)`]
        (GENL [`r:Z ring`; `x:Z`; `y:Z`]
          (RING_RULE `ring_add (r:Z ring) y (ring_sub r x y) = x`))) THEN
      ASM_SIMP_TAC[RING_1];
      MP_TAC(ISPECL [`R:(num->A->bool) ring`; `w:num->A->bool`]
        (GENL [`r:Z ring`; `x:Z`]
          (RING_RULE
            `ring_sub (r:Z ring) (ring_add r (ring_1 r) x) (ring_1 r) =
             x`))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:num->A->bool) IN
    ideal_pow R M (1 + (index q (extension_degree(k,l) (h:A->B)) + 1) * e)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`R:(num->A->bool) ring`; `M:(num->A->bool)->bool`; `w:num->A->bool`;
      `1 + (index q (extension_degree(k,l) (h:A->B)) + 1) * e`]
      DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`R:(num->A->bool) ring`;
      `kp:((num->A->bool)#(num->A->bool)->bool) ring`;
      `g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `M:(num->A->bool)->bool`; `w:num->A->bool`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `1 + (index q (extension_degree (k,l) (h:A->B)) + 1) * e <= d` THEN
    UNDISCH_TAC
     `&d <= dedekind_valuation (R,kp)
             (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) M
             (ring_sub kp z
               (ring_1 (kp:((num->A->bool)#(num->A->bool)->bool) ring)))` THEN
    UNDISCH_TAC
     `(g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) w =
      ring_sub kp z (ring_1 kp)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) Q)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a}`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B) p Q`;
    `fraction_field_map (ring_of_integers (l:B ring),l) I
       (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
       (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
          {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
        adic_completion_ring_map (ring_of_integers l) Q)`;
    `\f x. if x IN ring_carrier(fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) Q))
           then fraction_field_map
                 (adic_completion_ring (ring_of_integers l) Q,
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
                    {a | ring_regular (adic_completion_ring
                                        (ring_of_integers l) Q) a})
                 (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
                    {a | ring_regular (adic_completion_ring
                                        (ring_of_integers l) Q) a} o
                  adic_completion_ring_hom (ring_of_integers l) Q f) x
           else x`]
   NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  REWRITE_TAC[adic_completion_field_hom] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `fraction_field_map (R,kp)
     (g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) lq
     (ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) Q)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
      adic_completion_ring_hom (ring_of_integers l) Q (h:A->B)) = hq`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "hq" THEN REWRITE_TAC[adic_completion_field_hom] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h /\
    FINITE(group_carrier(decomposition_group(k,l) h Q)) /\
    CARD(group_carrier(decomposition_group(k,l) h Q)) divides
    extension_degree(k,l) h /\
    ~(CARD(group_carrier(decomposition_group(k,l) h Q)) = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
      CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_carrier(decomposition_group(k,l) (h:A->B) Q) subgroup_of
      galois_group(k,l) h`
    ASSUME_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
      ASM_SMT_TAC[LAGRANGE_THEOREM];
      SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k,l) (h:A->B) Q))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id(decomposition_group(k,l) (h:A->B) Q)` THEN
      REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
    check (fun th -> can (term_match []
      `group_isomorphism (decomposition_group (k,l) (h:A->B) Q, G')
                         (f:(B->B)->X)`) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ o
    check (fun th -> can (term_match []
      `(decomposition_group (k,l) (h:A->B) Q) isomorphic_group (G':X group)`)
      (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS o
    check (fun th -> can (term_match []
      `(decomposition_group (k,l) (h:A->B) Q) isomorphic_group (G':X group)`)
      (concl th))) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(kp,lq)
      (hq:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)))) /\
    CARD(group_carrier(galois_group(kp,lq) hq)) =
    CARD(group_carrier(decomposition_group(k,l) (h:A->B) Q))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SMT_TAC[CARD_EQ_CARD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (lq:((num->B->bool)#(num->B->bool)->bool) ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "lq" THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_extension(kp,lq)
     (hq:((num->A->bool)#(num->A->bool)->bool)->
         ((num->B->bool)#(num->B->bool)->bool)) /\
    galois_extension(kp,lq) hq`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field_extension(kp,lq)
       (hq:((num->A->bool)#(num->A->bool)->bool)->
           ((num->B->bool)#(num->B->bool)->bool))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0];
      DISCH_TAC THEN ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(extension_degree(k,l) (h:A->B) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_SMT_TAC[finite_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:(num->A->bool) ring`;
    `kp:((num->A->bool)#(num->A->bool)->bool) ring`;
    `lq:((num->B->bool)#(num->B->bool)->bool) ring`;
    `g:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `hq:((num->A->bool)#(num->A->bool)->bool)->
        ((num->B->bool)#(num->B->bool)->bool)`;
    `M:(num->A->bool)->bool`; `q:num`; `e:num`;
    `extension_degree(k,l) (h:A->B)`;
    `ring_add R (ring_1 R) (w:num->A->bool)`] DVR_UNIT_NORM_DEPTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(num->B->bool)#(num->B->bool)->bool`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
  SUBGOAL_THEN
   `ring_unit (lq:((num->B->bool)#(num->B->bool)->bool) ring)
              (y:(num->B->bool)#(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:(num->B->bool)#(num->B->bool)->bool) IN
      group_carrier(unit_group
        (lq:((num->B->bool)#(num->B->bool)->bool) ring))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> rand(concl th) =
      `hq:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)`)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MP_TAC(ISPECL
   [`hq:((num->A->bool)#(num->A->bool)->bool)->
        ((num->B->bool)#(num->B->bool)->bool)`;
    `kp:((num->A->bool)#(num->A->bool)->bool) ring`;
    `lq:((num->B->bool)#(num->B->bool)->bool) ring`;
    `y:(num->B->bool)#(num->B->bool)->bool`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_module_norm"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[group_module_norm; FST] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC UNIT_GROUP_SUM THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
  X_GEN_TAC `s:((num->B->bool)#(num->B->bool)->bool)->
                ((num->B->bool)#(num->B->bool)->bool)` THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `lq:((num->B->bool)#(num->B->bool)->bool) ring` THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; GSYM ring_automorphism]);;

let IDELIC_NORM_ADMISSIBLE_UNITS = prove
 (`!k:A ring l:B ring h S m u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        ~(m = {ring_0 k}) /\
        (!P. P IN S
             ==> m SUBSET P /\
                 !q. prime q /\ ring_of_num k q IN P
                     ==> 1 + (index q (extension_degree(k,l) h) + 1) *
                             ideal_valuation (ring_of_integers k) P
                              (ideal_generated (ring_of_integers k)
                                {ring_of_num k q})
                         <= ideal_valuation (ring_of_integers k) P m) /\
        idele_adjuster k m u (ring_1 k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> finite_adele_valuation (ring_of_integers k) P (SND u) = &0)
        ==> u IN IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `idele_adjuster (k:A ring) m u (ring_1 k)` THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE
   (ASSUME `number_field(k:A ring)`)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `u:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    IDELIC_NORM_LOCAL_NORMS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `u:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                 `p:A->bool`] IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:A->bool) IN S` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `index`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "dedekind_valuation"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC NUMBER_FIELD_COMPLETION_NORM_DEPTH THEN
    EXISTS_TAC `ideal_valuation (ring_of_integers k) (p:A->bool) m` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
                 `SND(u:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                     (p:A->bool)`]
    NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`p:A->bool`; `Q:B->bool`] o
        check (fun th -> can (find_term (fun t ->
          try fst(dest_const t) = "inertia_group"
          with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ring_of_integers k:A ring`; `p:A->bool`;
        `SND(u:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
       FINITE_ADELE_VALUATION_UNIT) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[IDELE_FINITE_PART; RING_UNIT_IN_CARRIER]];
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SPEC_TAC(`y:(num->B->bool)#(num->B->bool)->bool`,
             `y:(num->B->bool)#(num->B->bool)->bool`) THEN
    REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The norm index on J_m (IDELE_ADJUSTER_NORM_GROUP,                         *)
(* IDELE_ADJUSTER_NORM_INDEX).                                               *)
(*                                                                           *)
(* For every nonzero modulus m, J_m INTER k^x N(I_l) = (J_m INTER k^x) (J_m  *)
(* INTER N(I_l)) (IDELE_ADJUSTER_NORM_GROUP), by IDELE_ADJUSTER_EXISTS in l  *)
(* for the modulus m O_l and IDELE_ADJUSTER_IDELIC_NORM of                   *)
(* FLT/idele_adjusters.ml. Since every idele is a principal idele times an   *)
(* element of J_m, the group J_m/(J_m INTER k^x N(I_l)) is isomorphic to     *)
(* I_k/k^x N(I_l), which has [l:k] elements when l/k is cyclic               *)
(* (IDELE_ADJUSTER_NORM_INDEX;                                               *)
(* IDELE_NORM_INDEX_CYCLIC of FLT/ideleclass_cohomology.ml).                 *)
(* ------------------------------------------------------------------------- *)

let IDELE_ADJUSTER_NORM_GROUP = prove
 (`!k:A ring l:B ring h m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k})
        ==> {x | idele_adjuster k m x (ring_1 k) /\
                 x IN group_setmul (unit_group(adele_ring k))
                       (principal_ideles k)
                       (IMAGE (idelic_norm (k,l) h)
                              (group_carrier(unit_group(adele_ring l))))} =
            group_setmul (unit_group(adele_ring k))
             {x | idele_adjuster k m x (ring_1 k) /\ x IN principal_ideles k}
             {x | idele_adjuster k m x (ring_1 k) /\
                  x IN IMAGE (idelic_norm (k,l) h)
                         (group_carrier(unit_group(adele_ring l)))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`] IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. idele_adjuster (k:A ring) m x (ring_1 k) <=> x IN J`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; group_setmul] THEN
  X_GEN_TAC `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)` THEN EQ_TAC THENL [ALL_TAC;
   DISCH_THEN(X_CHOOSE_THEN `a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (X_CHOOSE_THEN `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)` STRIP_ASSUME_TAC)) THEN
   CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_MUL]; ASM_MESON_TAC[]]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)`
     (X_CHOOSE_THEN `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC
   `(w:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    IMAGE (idelic_norm (k,l) (h:A->B))
          (group_carrier(unit_group(adele_ring l)))` THEN
  DISCH_THEN(X_CHOOSE_THEN
    `y:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    STRIP_ASSUME_TAC o REWRITE_RULE[IN_IMAGE]) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers l) (ideal_generated
    (ring_of_integers (l:B ring)) (IMAGE (h:A->B) m)) /\
                ~(ideal_generated (ring_of_integers l) (IMAGE h m) = {ring_0
                  l})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    SUBGOAL_THEN `?c:A. c IN m /\ ~(c = ring_0 k)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(m = {ring_0(k:A ring)})` THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier(ring_of_integers k) /\ c IN
      ring_carrier k` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; RING_OF_INTEGERS_SUBSET];
       ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN ideal_generated (ring_of_integers l) (IMAGE h
      m)` MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
         RING_HOMOMORPHISM_IN_CARRIER];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `~((x:B) = z) ==> x IN s ==> ~(s = {z})`) THEN
    SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ideal_generated (ring_of_integers (l:B ring))
    (IMAGE (h:A->B) m)`;
                 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#
                     (num->B->bool)->bool)`]
    IDELE_ADJUSTER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `y IN group_carrier (unit_group (adele_ring (l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_TAC `b:B`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `m:A->bool`;
                 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#
                     (num->B->bool)->bool)`; `b:B`]
    IDELE_ADJUSTER_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l /\ ~(b = ring_0 l) /\
                algebra_norm (k,l) (h:A->B) b IN ring_carrier k /\
                ~(algebra_norm (k,l) h b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[idele_adjuster]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = adele_map (k:A ring) (algebra_norm (k,l) (h:A->B) b)` THEN
  SUBGOAL_THEN `c IN principal_ideles (k:A ring) /\ ring_unit (adele_ring k)
    c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[principal_ideles] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_div (adele_ring k) (idelic_norm (k,l) (h:A->B) y) c` THEN
  SUBGOAL_THEN `(z:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN EXPAND_TAC "z" THEN EXPAND_TAC "c" THEN
     REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC IDELE_ADJUSTER_RATIO_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)) IN
                IMAGE (idelic_norm (k,l) (h:A->B))
                  (group_carrier(unit_group(adele_ring l)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_div (adele_ring l) (y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
                  (adele_map l (b:B))` THEN
    SUBGOAL_THEN `ring_unit (adele_ring l) (adele_map l (b:B))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring l) (y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))` ASSUME_TAC THENL
     [UNDISCH_TAC `y IN group_carrier (unit_group (adele_ring (l:B ring)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[ring_div; RING_UNIT_MUL; RING_UNIT_INV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o
      check (fun th -> can (term_match [] `group_homomorphism (unit_group
        (adele_ring (l:B ring)),unit_group (adele_ring (k:A ring)))
          (idelic_norm (k,l) (h:A->B))`) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o
      check (fun th -> can (term_match [] `group_homomorphism (unit_group
        (adele_ring (l:B ring)),unit_group (adele_ring (k:A ring)))
          (idelic_norm (k,l) (h:A->B))`) (concl th))) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `adele_map l (b:B)`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
                               `ring_inv (adele_ring l) (adele_map l (b:B))`])
                                 THEN
    ASM_SIMP_TAC[RING_UNIT_INV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IDELIC_NORM_ADELE_MAP] THEN
    EXPAND_TAC "z" THEN EXPAND_TAC "c" THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul (adele_ring k) a (c:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  EXISTS_TAC `z:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) /\
                ring_unit (adele_ring k) (w:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)) IN principal_ideles k` THEN
      UNDISCH_TAC `principal_ideles (k:A ring) subgroup_of unit_group
        (adele_ring k)` THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
        MESON_TAC[];
      UNDISCH_TAC `group_homomorphism (unit_group (adele_ring l),unit_group
        (adele_ring k)) (idelic_norm (k,l) (h:A->B))` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
        IN_ELIM_THM] THEN
      UNDISCH_TAC `y IN group_carrier (unit_group (adele_ring (l:B ring)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `z = ring_mul (adele_ring k) w (ring_inv (adele_ring k)
    (c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[ring_div]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl
    th) = `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)`)) THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  ABBREV_TAC `ny = idelic_norm (k,l) (h:A->B) y` THEN
  SUBGOAL_THEN `ring_mul (adele_ring k) c (ring_inv (adele_ring k) c) = ring_1
    (adele_ring k) /\
                ring_mul (adele_ring k) ny (ring_inv (adele_ring k) ny) =
                  ring_1 (adele_ring (k:A ring)) /\
                (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)) IN ring_carrier (adele_ring k) /\
                c IN ring_carrier (adele_ring k) /\ ny IN ring_carrier
                  (adele_ring k) /\
                ring_inv (adele_ring k) c IN ring_carrier (adele_ring k) /\
                ring_inv (adele_ring k) ny IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV; RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC;
   MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                  `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)`;
                  `c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)`;
                  `ring_inv (adele_ring (k:A ring)) c`;
                  `ny:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)`]
     (GENL [`r:Z ring`; `a:Z`; `c:Z`; `ci:Z`; `w:Z`] (RING_RULE
       `ring_mul (r:Z ring) c ci = ring_1 r
        ==> ring_mul r a w = ring_mul r (ring_mul r a c) (ring_mul r w ci)`)))
          THEN
   ASM_SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `principal_ideles (k:A
      ring)`;
                   `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`;
                   `c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`]
      IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[UNIT_GROUP]] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) a c =
    ring_mul (adele_ring k) (ring_mul (adele_ring k) a ny)
     (ring_inv (adele_ring k) (ring_mul (adele_ring (k:A ring)) ny (ring_inv
       (adele_ring k) c)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV_MUL; RING_INV_INV] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                   `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`;
                   `c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`;
                   `ny:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`;
                   `ring_inv (adele_ring (k:A ring)) ny`]
     (GENL [`r:Z ring`; `a:Z`; `c:Z`; `w:Z`; `wi:Z`] (RING_RULE
       `ring_mul (r:Z ring) w wi = ring_1 r
        ==> ring_mul r a c = ring_mul r (ring_mul r a w) (ring_mul r wi c)`)))
          THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
    `J:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->bool`;
                 `ring_mul (adele_ring (k:A ring)) a ny`;
                 `ring_inv (adele_ring (k:A ring)) (ring_mul (adele_ring k) ny
                   (ring_inv (adele_ring k) c))`]
    IN_SUBGROUP_MUL) THEN
  REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
    THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)) IN J` THEN ASM_REWRITE_TAC[UNIT_GROUP];
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
      `J:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool`;
                   `ring_mul (adele_ring (k:A ring)) ny (ring_inv (adele_ring
                     k) c)`]
      IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[UNIT_GROUP]]);;

let IDELE_ADJUSTER_NORM_INDEX = prove
 (`!k:A ring l:B ring h m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k})
        ==> group_carrier(quotient_group
              (subgroup_generated (unit_group(adele_ring k))
                 {x | idele_adjuster k m x (ring_1 k)})
              {x | idele_adjuster k m x (ring_1 k) /\
                   x IN group_setmul (unit_group(adele_ring k))
                         (principal_ideles k)
                         (IMAGE (idelic_norm (k,l) h)
                                (group_carrier(unit_group(adele_ring l))))})
            HAS_SIZE extension_degree(k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] IDELE_NORM_INDEX_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `NG = group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
                 (group_carrier(unit_group(adele_ring l))))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`] IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. idele_adjuster (k:A ring) m x (ring_1 k) <=> x IN J`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `NG normal_subgroup_of unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
    EXPAND_TAC "NG" THEN MATCH_MP_TAC SUBGROUP_SETMUL THEN
    ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (l:B ring))`;
                   `unit_group(adele_ring (k:A ring))`;
                   `idelic_norm (k:A ring,l:B ring) (h:A->B)`]
      SUBGROUP_GROUP_IMAGE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; group_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated (unit_group(adele_ring (k:A ring))) J`;
                 `quotient_group (unit_group(adele_ring (k:A ring))) NG`;
                 `right_coset (unit_group(adele_ring (k:A ring))) NG`]
    FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (subgroup_generated (unit_group(adele_ring (k:A ring))) J,
                  quotient_group (unit_group(adele_ring k)) NG)
     (right_coset (unit_group(adele_ring k)) NG) = {x | x IN J /\ x IN NG}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN
    ASM_CASES_TAC `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) IN J` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (subgroup_generated (unit_group(adele_ring (k:A ring))) J,
                 quotient_group (unit_group(adele_ring k)) NG)
     (right_coset (unit_group(adele_ring k)) NG) =
    group_carrier(quotient_group (unit_group(adele_ring k)) NG)`
  SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    UNDISCH_TAC `group_carrier (quotient_group (unit_group (adele_ring (k:A
      ring))) NG) HAS_SIZE extension_degree (k,l:B ring) (h:A->B)` THEN
    REWRITE_TAC[HAS_SIZE] THEN SMT_TAC[CARD_EQ_CARD]] THEN
  REWRITE_TAC[group_image] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `C:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)->bool` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)) IN group_carrier (unit_group (adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
        IDELE_ADJUSTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
  EXISTS_TAC `ring_div (adele_ring k) (u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (adele_map k (a:A))`
        THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC IDELE_ADJUSTER_RATIO_ONE THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC
    THENL
   [UNDISCH_TAC `idele_adjuster (k:A ring) m u a` THEN
     SIMP_TAC[idele_adjuster]; ALL_TAC] THEN
  ABBREV_TAC `c = adele_map (k:A ring) a` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (c:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) /\
                c IN principal_ideles k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_SIMP_TAC[FIELD_UNIT;
       NUMBER_FIELD_IMP_FIELD];
      REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SIMP_TAC[IN_ELIM_THM; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `principal_ideles (k:A ring) SUBSET NG` ASSUME_TAC THENL
   [EXPAND_TAC "NG" THEN REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                          `group_id(unit_group(adele_ring (k:A ring)))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_id(unit_group(adele_ring
       (l:B ring)))` THEN
      REWRITE_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_SIMP_TAC[group_homomorphism];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      ASM_MESON_TAC[PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_OF_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[ring_div; RING_UNIT_MUL; RING_UNIT_INV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div; UNIT_GROUP; ring_div] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (ring_mul (adele_ring k) u (ring_inv (adele_ring
     k) c))
      (ring_inv (adele_ring k) u) = ring_inv (adele_ring (k:A ring)) c`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                   `ring_inv (adele_ring k) (c:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
                   `ring_inv (adele_ring k) (u:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
     (GENL [`r:Z ring`; `u:Z`; `ci:Z`; `ui:Z`] (RING_RULE
       `ring_mul (r:Z ring) u ui = ring_1 r
        ==> ring_mul r (ring_mul r u ci) ui = ci`))) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th -> concl th
    = `principal_ideles (k:A ring) SUBSET NG`)) THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `principal_ideles (k:A
    ring)`;
                 `c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)`] IN_SUBGROUP_INV) THEN
  ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius index on J_m (RESIDUE_DEGREE_I,                             *)
(* NUMBER_FIELD_FROBENIUS_GENERATED,                                         *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS,                               *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE,                              *)
(* IDELE_ADJUSTER_FROBENIUS_INDEX).                                          *)
(*                                                                           *)
(* If l/k is cyclic and unramified outside a finite S, the Frobenius         *)
(* elements Frob_P of the nonzero primes P outside S generate Gal(l/k)       *)
(* (NUMBER_FIELD_FROBENIUS_GENERATED). Suppose they generate a proper        *)
(* subgroup K. Its fixed field M is a nontrivial cyclic extension of k       *)
(* (NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD of FLT/ideleclass_descent.ml,   *)
(* GALOIS_CORRESPONDENCE_NORMAL, GALOIS_GROUP_RESTRICTION).                  *)
(* NUMBER_FIELD_NONSPLIT_PRIME_EXISTS of FLT/second_inequality.ml then       *)
(* gives a prime P outside S and a prime Q_M of O_M over it with nontrivial  *)
(* decomposition group. But Q_M is unramified over P                         *)
(* (NUMBER_FIELD_RAMIFICATION_INDEX_TOWER), so its                           *)
(* decomposition group is generated by its Frobenius element                 *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS of ANT/nf_decomposition.ml).  *)
(* That element is the restriction to M of the Frobenius of a prime of O_l   *)
(* over Q_M (NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT of                      *)
(* FLT/idele_frobenius.ml, with residue degree 1 by RESIDUE_DEGREE_I),       *)
(* which lies in K and so is the identity on M. When m is supported on S,    *)
(* the prime ideles of the primes outside S lie in J_m. So IMAGE art_S J_m   *)
(* contains the subgroup generated by the Frob_P                             *)
(* (IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS) and is all of Gal(l/k)       *)
(* (IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE). By the first isomorphism   *)
(* theorem, J_m/(J_m INTER ker art_S) then has [l:k] elements                *)
(* (IDELE_ADJUSTER_FROBENIUS_INDEX).                                         *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DEGREE_I = prove
 (`!r P:A->bool. maximal_ideal r P ==> residue_degree (r,r) I P = 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  REWRITE_TAC[residue_degree; I_O_ID] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r P) (ring_carrier r) =
    ring_carrier(quotient_ring r (P:A->bool))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; SIMPLE_IMAGE; ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  MATCH_MP_TAC EXTENSION_DEGREE_REFL THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING]);;

let NUMBER_FIELD_FROBENIUS_GENERATED = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I})
        ==> group_carrier
             (subgroup_generated (galois_group(k,l) h)
               {frobenius_element (k,l) h (ring_of_integers l)
                 (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)
                | P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(P IN S)}) =
            group_carrier(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CYCLIC_IMP_ABELIAN_GROUP) THEN
  ABBREV_TAC
   `X = {frobenius_element (k,l) h (ring_of_integers l)
          (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q)
         | P | prime_ideal (ring_of_integers k) P /\
               ~(P = {ring_0 k}) /\ ~(P IN S)}` THEN
  ABBREV_TAC
   `K = group_carrier(subgroup_generated (galois_group(k,l) (h:A->B))
                                         X)` THEN
  SUBGOAL_THEN `(K:(B->B)->bool) subgroup_of galois_group(k,l) (h:A->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(K:(B->B)->bool) SUBSET group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `K = group_carrier(galois_group(k,l) (h:A->B))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `K:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fixed_field l (K:(B->B)->bool) subfield_of l` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SIMP_TAC[IN_GALOIS_GROUP; RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET fixed_field l (K:(B->B)->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS
     `fixed_field l (group_carrier(galois_group(k,l) (h:A->B)))` THEN
    ASM_SIMP_TAC[IMAGE_SUBSET_FIXED_FIELD_GALOIS_GROUP; FIXED_FIELD_ANTIMONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(k,subfield_generated l (fixed_field l K)) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `normal_extension(k,subfield_generated l (fixed_field l K)) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `fixed_field l (K:(B->B)->bool)`]
      GALOIS_CORRESPONDENCE_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(k,subfield_generated l (fixed_field l K)) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[galois_extension] THEN
    MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                   `subfield_generated l (fixed_field l (K:(B->B)->bool))`;
                   `l:B ring`] SEPARABLE_EXTENSION_SUBFIELD) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[GALOIS_IMP_SEPARABLE_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l (fixed_field l K)) =
    fixed_field l (K:(B->B)->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `fixed_field l (K:(B->B)->bool)`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cyclic_group(galois_group(k,subfield_generated l (fixed_field l K))
                  (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CYCLIC_GROUP_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(extension_degree(k,subfield_generated l (fixed_field l K)) (h:A->B) =
      1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(K = group_carrier(galois_group(k,l) (h:A->B)))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `K = group_carrier(galois_group(subfield_generated l (fixed_field l K),l)
                         (I:B->B))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_GALOIS_GROUP; I_THM] THEN
    X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `IMAGE:(A->B)->(A->bool)->B->bool`)) THEN
    ASM_SIMP_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `subfield_generated l (fixed_field l (K:(B->B)->bool))`;
                 `h:A->B`; `S:(A->bool)->bool`]
    NUMBER_FIELD_NONSPLIT_PRIME_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `QM:B->bool`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `M = subfield_generated l (fixed_field l (K:(B->B)->bool))` THEN
  SUBGOAL_THEN `field(M:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,M) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`; `QM:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:B ring`; `l:B ring`; `I:B->B`; `QM:B->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) P SUBSET Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,l) (h:A->B) (ring_of_integers l) Q) = {I}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers k,ring_of_integers M) (h:A->B) QM = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                   `QM:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_RAMIFICATION_INDEX_TOWER) THEN
    ASM_REWRITE_TAC[IMAGE_I; I_O_ID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_EQ_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,M) (h:A->B) (ring_of_integers M) QM) = {I}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`;
                   `QM:B->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`; `QM:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`; `QM:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q IN K`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `X:(B->B)->bool`]
      SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_INTER]) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                     `Q:B->bool`]
        NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`] IDELE_FROBENIUS_OUTSIDE_PRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "X" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `frobenius_element (k,M) (h:A->B) (ring_of_integers M) QM = I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `h:A->B`; `I:A->A`; `I:B->B`; `k:A ring`;
                   `M:B ring`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT) THEN
    SUBGOAL_THEN
     `{z | z IN ring_carrier(ring_of_integers M) /\ I z IN Q} = QM:B->bool`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`M:B ring`; `l:B ring`; `I:B->B`; `QM:B->bool`;
                     `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN
    SUBGOAL_THEN
     `residue_degree (ring_of_integers (k:A ring),ring_of_integers k) I
                     (P:A->bool) = 1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RESIDUE_DEGREE_I THEN
      MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_1] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN fixed_field l (K:(B->B)->bool)` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(y:B) IN fixed_field l (K:(B->B)->bool)` THEN
      REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
        check (fun th -> concl th =
          `frobenius_element (k,M) (h:A->B) (ring_of_integers M) QM IN
           group_carrier (galois_group (k,M) h)`)) THEN
      REWRITE_TAC[permutes] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(group_carrier(decomposition_group(k,M) (h:A->B) QM) = {I})` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "decomposition_group"
                             with Failure _ -> false)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "subgroup_generated"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN REWRITE_TAC[SUBSET_REFL] THEN
    MP_TAC(ISPEC `galois_group(k,M) (h:A->B)` TRIVIAL_SUBGROUP_OF) THEN
    REWRITE_TAC[GALOIS_GROUP];
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPEC `subgroup_generated (galois_group(k,M) (h:A->B)) {I}`
      GROUP_ID) THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP]]);;

let IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS = prove
 (`!k:A ring l:B ring h S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S)
        ==> group_carrier
             (subgroup_generated (galois_group(k,l) h)
               {frobenius_element (k,l) h (ring_of_integers l)
                 (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)
                | P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(P IN S)})
            SUBSET
            IMAGE (idele_frobenius_outside (k,l) h S)
                  {x | idele_adjuster k m x (ring_1 k)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
    ASM_SIMP_TAC[IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM;
                 IDELE_ADJUSTER_ONE_SUBGROUP]] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] PRIME_IDELE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      group_carrier(unit_group(adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC
   `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`]
      FINITE_ADELE_VALUATION_1) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE
   (ASSUME `number_field(k:A ring)`)] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P':A->bool = P)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P':A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 field_of_fractions];
    ASM_REWRITE_TAC[INFINITE_ADELE_RING] THEN
    SIMP_TAC[RESTRICTION; real_embeddings; IN_ELIM_THM; RE_CX;
             REAL_LT_01]]);;

let IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE = prove
 (`!k:A ring l:B ring h S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S)
        ==> IMAGE (idele_frobenius_outside (k,l) h S)
                  {x | idele_adjuster k m x (ring_1 k)} =
            group_carrier(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP] THEN
    REWRITE_TAC[group_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A->bool`] IDELE_ADJUSTER_ONE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
      NUMBER_FIELD_FROBENIUS_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS THEN
    ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]]);;

let IDELE_ADJUSTER_FROBENIUS_INDEX = prove
 (`!k:A ring l:B ring h S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S)
        ==> group_carrier(quotient_group
              (subgroup_generated (unit_group(adele_ring k))
                 {x | idele_adjuster k m x (ring_1 k)})
              {x | idele_adjuster k m x (ring_1 k) /\
                   idele_frobenius_outside (k,l) h S x =
                   group_id(galois_group(k,l) h)})
            HAS_SIZE extension_degree(k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                 `m:A->bool`] IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`] IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. idele_adjuster (k:A ring) m x (ring_1 k) <=> x IN J`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated (unit_group(adele_ring (k:A ring))) J`;
                 `galois_group(k,l) (h:A->B)`;
                 `idele_frobenius_outside (k,l) (h:A->B) S`]
    FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (subgroup_generated (unit_group(adele_ring (k:A ring))) J,
                  galois_group(k,l) (h:A->B))
                 (idele_frobenius_outside (k,l) h S) =
    {x | x IN J /\
         idele_frobenius_outside (k,l) h S x = group_id(galois_group(k,l) h)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (subgroup_generated (unit_group(adele_ring (k:A ring))) J,
                 galois_group(k,l) (h:A->B))
                (idele_frobenius_outside (k,l) h S) =
    group_carrier(galois_group(k,l) h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(k,l) (h:A->B)) HAS_SIZE extension_degree(k,l) h`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN SMT_TAC[CARD_EQ_CARD]);;
