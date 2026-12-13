(* ========================================================================= *)
(* Characteristic polynomials over a complete DVR have a single slope: for a *)
(* domain s free of rank n over a complete DVR w of characteristic 0, the    *)
(* characteristic polynomial chi of multiplication by a is monic of degree   *)
(* n, the n-th power of each coefficient is divisible by the matching power  *)
(* of the norm, and coeff 0 chi = (-1)^n times the norm (with general lemmas *)
(* on valuation subrings over a complete DVR and splitting fields; no new    *)
(* definitions).                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Library/products.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Library/binomial.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/algebras.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Multivariate/metric_lemmas.ml";;
needs "FLT/freebasischarpoly_state.ml";;
needs "FLT/valuationroots_state.ml";;
type_invention_error := true;;

let dvrcharpolyslope_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The image of a DVR in its field of fractions is a valuation subring (as   *)
(* VALUATION_RING_FRACTIONS_IMAGE of FLT/smoothcurves.ml through             *)
(* DVR_IMP_VALUATION_RING).                                                  *)
(* ------------------------------------------------------------------------- *)

let DVR_FRACTIONS_VALUATION_SUBRING = prove
 (`!r k (h:A->B).
        DVR r /\ field_of_fractions (r,k) h
        ==> valuation_subring k (IMAGE h (ring_carrier r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `valuation_ring (r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_VALUATION_RING]; ALL_TAC] THEN
  UNDISCH_TAC `field_of_fractions (r,k) (h:A->B)` THEN
  UNDISCH_TAC `valuation_ring (r:A ring)` THEN REWRITE_TAC[IMP_IMP] THEN
  REWRITE_TAC[field_of_fractions; valuation_subring] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frac")))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_RING_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] SUBRING_RING_IMAGE) THEN
    ASM_REWRITE_TAC[ring_image];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  USE_THEN "frac" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((h:A->B) b = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) a = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k ((h:A->B) b) x = h a` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier k /\ h b IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_ring]) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[IN_IMAGE] THENL
   [DISJ2_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[] THEN
    MP_TAC(INST [`(h:A->B) a`,`a':B`; `(h:A->B) b`,`b':B`;
                 `ring_inv k ((h:A->B) a)`,`i:B`; `(h:A->B) c`,`c':B`]
      (RING_RULE
       `ring_mul (k:B ring) a' i = ring_1 k /\ ring_mul k b' x = a' /\
        b' = ring_mul k a' c' ==> ring_mul k x c' = ring_1 k`)) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    DISJ1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(INST [`(h:A->B) a`,`a':B`; `(h:A->B) b`,`b':B`;
                 `ring_inv k ((h:A->B) b)`,`j:B`; `(h:A->B) c`,`c':B`]
      (RING_RULE
       `ring_mul (k:B ring) b' j = ring_1 k /\ ring_mul k b' x = a' /\
        a' = ring_mul k b' c' ==> x = c'`)) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

the_interface := dvrcharpolyslope_saved_interface;;
