(* ========================================================================= *)
(* The specialization place of a fibre model.                                *)
(* Let kb be an algebraically closed field algebraic over the rationals,     *)
(* A a valuation subring of kb with a reduction red onto the field k, and    *)
(* (bfin,binf,pifin,piinf) a fibre model of the modular function field L     *)
(* of level N over kb. For a curve place w of L over kb, the specialization  *)
(* place modular_fibremodel_spplace ... w of the function field over k is    *)
(* a curve place whose nonunits on pifin bfin (when jbar - a is a nonunit    *)
(* at w for some a in A) or on piinf binf (otherwise) are the images of the  *)
(* centre of w: the existence of such places (over the centres of            *)
(* FLT/fibremodelcentre.ml, by a general lemma on places over a prime        *)
(* ideal) and the specification of the chosen place, then the j-line         *)
(* statement: if jbar - a has positive order at w then jq - red a has        *)
(* positive order at the specialized place.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

let fibremodelspplace_saved_interface = !the_interface;;

needs "Algebra/hopf.ml";;
needs "100/green.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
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
needs "Multivariate/complex_field.ml";;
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
needs "Algebra/kahler.ml";;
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
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
prioritize_complex();;
needs "100/fourier.ml";;
needs "FLT/modcurve_affinebaseint.ml";;
needs "FLT/valuationsuptop.ml";;
needs "FLT/modcurve_jbarchart.ml";;
needs "FLT/fibremodelcentre.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Places over a prime ideal: for a field l finite over k(x) and a           *)
(* subring d of l containing the constants, every prime ideal of d with a    *)
(* nonzero element is the set of the nonunits of a curve place over it on    *)
(* d (general; Chevalley extension of a dominating valuation subring).       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_OVER_PRIME_IDEAL_EXISTS = prove
 (`!k l (h:A->B) x d p.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        d subring_of l /\ (!c. c IN ring_carrier k ==> h c IN d) /\
        prime_ideal (subring_generated l d) p /\
        (?z. z IN p /\ ~(z = ring_0 l))
        ==> ?v. curve_place (k,l) h v /\ d SUBSET v /\
                !z. z IN d
                    ==> (z IN v /\ ~ring_unit (subring_generated l v) z <=>
                         z IN p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B->bool`; `p:B->bool`]
    VALUATION_SUBRING_DOMINATES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (X_CHOOSE_THEN `m:B->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  EXISTS_TAC `v:B->bool` THEN
  SUBGOAL_THEN
   `!y:B. y IN v /\ ~ring_unit (subring_generated l v) y <=> y IN m`
  (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_UNIT_INV_EQ; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`]
      CURVE_PLACE_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `(z0:B) IN m /\ z0 IN ring_carrier l` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_INTER; subring_of; SUBSET]; ALL_TAC] THEN
      UNDISCH_TAC `(z0:B) IN m` THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
      THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_INV]];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The j-line statement: if jbar - a has positive order at w, then jq - red  *)
(* a has positive order at the specialized place.                            *)
(* ------------------------------------------------------------------------- *)

the_interface := fibremodelspplace_saved_interface;;
