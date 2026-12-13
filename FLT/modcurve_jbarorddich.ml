(* ========================================================================= *)
(* Places of the modular function field over an algebraically closed         *)
(* field: the j-dichotomy.                                                   *)
(* VALUATION_SUBRING_MONIC_ROOT_MEM: a root in l of a monic polynomial with  *)
(* coefficients in a valuation subring w of l lies in w (integrality,        *)
(* VALUATION_SUBRING_INTEGRAL_ELEMENT).                                      *)
(* VALUATION_SUBRING_ZPOLY2_ROOT_MEM: for integer coefficients c a b, monic  *)
(* of degree n in a (c n b = 1 if b = 0, else 0; c a b = 0 for a > n), x in  *)
(* w and y a root of sum_a (sum_b c a b x^b) y^a, y is in w.                 *)
(* CURVE_EVAL_ZPOLY2: at a place of degree one the evaluation map takes the  *)
(* integer bivariate expression Phi(x, y) to Phi(ev x, ev y) (CURVE_EVAL_    *)
(* RING_SUM, CURVE_EVAL_MUL, CURVE_EVAL_POW and CURVE_EVAL_CONST).           *)
(* MODULAR_JBAR_SUB_ORD_LE_ZERO_OR_EXISTS_ORD_POS: for k algebraically       *)
(* closed with h from Q, a valuation subring A of k, modular polynomial      *)
(* data c, m of level N <> 0 and a place W of modular_function_field_bar     *)
(* k h N, either ord_W(J - a) <= 0 for every a in A, or ord_W(J - a) > 0     *)
(* and ord_W(JN - aN) > 0 for some a, aN in A, where J and JN are the images *)
(* of j and j(q^N). Proof: if J is not in W the first case holds; else J     *)
(* has a residue c in k (degree one); if c is not in A the first case holds  *)
(* (CURVE_ORD_POS_CONST); if c is in A then JN is in W (a root of the monic  *)
(* Phi(J, Y)), its residue cN is a root of Phi(c, Y) (CURVE_EVAL_ZPOLY2),    *)
(* so cN is in A (integrality over A), and J - c, JN - cN are nonzero        *)
(* (j is transcendental; q-expansion is injective).                          *)
(* The file needs FLT/modcurve_ffbar.ml and FLT/modcurve_jqnsep.ml. No       *)
(* new constants.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let modcurve_jbarorddich_saved_interface = !the_interface;;

type_invention_error := false;;

needs "100/perfect.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_real();;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
needs "FLT/curvefinitefield.ml";;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
prioritize_complex();;
needs "FLT/modcurve_x1.ml";;
needs "FLT/modcurve_ffbar.ml";;
needs "FLT/modcurve_jqnsep.ml";;

type_invention_error := true;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Roots of monic polynomials over a valuation subring.                      *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_MONIC_ROOT_MEM = prove
 (`!(l:A ring) w p x.
        valuation_subring l w /\ p IN ring_carrier(poly_ring l (:1)) /\
        monic l p /\ (!i. coeff i p IN w) /\ x IN ring_carrier l /\
        poly_eval l p x = ring_0 l
        ==> x IN w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `l:A ring` THEN ASM_REWRITE_TAC[integral_element] THEN
  EXISTS_TAC `p:(1->num)->A` THEN
  SUBGOAL_THEN `(w:A->bool) subring_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER; IN_ELIM_THM;
               POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:1->num` THEN
    SUBGOAL_THEN `(m:1->num) = (\v:1. m one)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:1` THEN
      SUBST1_TAC(ISPEC `v:1` one) THEN REFL_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `(m:1->num) one`) THEN REWRITE_TAC[coeff]];
    UNDISCH_TAC `monic l (p:(1->num)->A)` THEN
    REWRITE_TAC[monic; poly_deg; CONJUNCT2 SUBRING_GENERATED];
    UNDISCH_TAC `poly_eval l (p:(1->num)->A) x = ring_0 l` THEN
    REWRITE_TAC[poly_eval; poly_evaluate; I_DEF]]);;

let VALUATION_SUBRING_ZPOLY2_ROOT_MEM = prove
 (`!(r:A ring) w (c:num->num->int) m n x y.
        valuation_subring r w /\ n <= m /\
        (!a b. n < a ==> c a b = &0) /\
        (!b. c n b = if b = 0 then &1 else &0) /\
        x IN w /\ y IN ring_carrier r /\
        ring_sum r (0..m)
         (\a. ring_mul r
               (ring_sum r (0..m)
                 (\b. ring_mul r (ring_of_int r (c a b)) (ring_pow r x b)))
               (ring_pow r y a)) = ring_0 r
        ==> y IN w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (r:A ring) /\ (w:A->bool) subring_of r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `g = \a. ring_sum r (0..m)
             (\b. ring_mul r (ring_of_int r ((c:num->num->int) a b))
                             (ring_pow r (x:A) b))` THEN
  MP_TAC(ISPECL [`r:A ring`; `g:num->A`; `n:num`] POLY_RING_OF_COEFFS) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `a:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:num` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO; RING_POW];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(g:num->A) n = ring_1 r` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (0..m)
       (\b. if b = 0 then ring_1 r else ring_0 (r:A ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[ring_pow; RING_OF_INT_OF_NUM; RING_OF_NUM_1;
                      RING_OF_NUM_0] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_POW; RING_1];
      REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC VALUATION_SUBRING_MONIC_ROOT_MEM THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `\v:1->num. (g:num->A) (v one)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[monic] THEN
    SUBGOAL_THEN `poly_deg r (\v:1->num. (g:num->A) (v one)) = n`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `i:num` THEN EXPAND_TAC "g" THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_INT; IN_SUBRING_POW];
    MP_TAC(ISPECL [`r:A ring`; `\v:1->num. (g:num->A) (v one)`; `y:A`;
                   `m:num`] POLY_EVAL_COEFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    EXPAND_TAC "g" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at a place of degree one.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_ZPOLY2 = prove
 (`!k l (h:A->B) w (c:num->num->int) m x y.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ x IN w /\ y IN w
        ==> curve_eval (k,l) h w
             (ring_sum l (0..m)
               (\a. ring_mul l
                     (ring_sum l (0..m)
                       (\b. ring_mul l (ring_of_int l (c a b))
                                       (ring_pow l x b)))
                     (ring_pow l y a))) =
            ring_sum k (0..m)
             (\a. ring_mul k
                   (ring_sum k (0..m)
                     (\b. ring_mul k (ring_of_int k (c a b))
                          (ring_pow k (curve_eval (k,l) h w x) b)))
                   (ring_pow k (curve_eval (k,l) h w y) a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. ring_of_int l z IN (w:B->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. curve_eval (k,l) (h:A->B) w (ring_of_int l z) = ring_of_int k z`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ring_of_int l z = (h:A->B) (ring_of_int k z)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ring_sum l (0..m)
         (\b. ring_mul l (ring_of_int l ((c:num->num->int) a b))
                         (ring_pow l (x:B) b)) IN w`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `0..m`;
   `\a. ring_mul l
         (ring_sum l (0..m)
           (\b. ring_mul l (ring_of_int l ((c:num->num->int) a b))
                           (ring_pow l (x:B) b)))
         (ring_pow l (y:B) a)`] CURVE_EVAL_RING_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_POW; IN_SUBRING_POW] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `0..m`;
   `\b. ring_mul l (ring_of_int l ((c:num->num->int) a b))
                   (ring_pow l (x:B) b)`] CURVE_EVAL_RING_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_POW; IN_SUBRING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The j-dichotomy at places of the modular function field.                  *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_jbarorddich_saved_interface;;
