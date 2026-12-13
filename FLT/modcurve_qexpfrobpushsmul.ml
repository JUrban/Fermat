(* ========================================================================= *)
(* The Frobenius pushforward on Pic0 of the q-expansion function field       *)
(* is the action of the arithmetic Frobenius. No local copies.               *)
(* ========================================================================= *)

let modcurve_qexpfrobpushsmul_saved_interface = !the_interface;;

type_invention_error := false;;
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
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/green.ml";;
needs "FLT/curvegalois.ml";;
prioritize_complex();;
needs "FLT/modcurve_qexpfrobsmul.ml";;
needs "FLT/jzerofrobmodl.ml";;
type_invention_error := false;;
prioritize_real();;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_g0ptrace.ml";;
prioritize_num();;
needs "FLT/jonefinite_alg.ml";;
prioritize_complex();;
needs "FLT/jonefinite.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_real();;
needs "FLT/modcurve_qexpfrobpush.ml";;
type_invention_error := true;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field k of prime characteristic p, with      *)
(* the q-expansion function field finite over k(x) for a transcendental      *)
(* x, the Frobenius pushforward on Pic0 is the action of the arithmetic      *)
(* Frobenius automorphism qexp_arith_frob_c k p G (sigma . z, the image      *)
(* of the class under frag_extend (frag_of o IMAGE s), curvegalois.ml).      *)
(* Proof: z is the class of a degree-0 divisor d;                            *)
(* QEXP_FROBENIUS_PUSHFORWARD_MOD_L_MK_EQ_MK_OF_EQ_MAPDOMAIN,                *)
(* CURVE_PIC0_IMAGE_COSET and, on the support of d,                          *)
(* QEXP_FROBENIUS_PLACE_MOD_L_EQ_QEXP_ARITH_FROB_C_SMUL.                     *)
(* ------------------------------------------------------------------------- *)

let QEXP_FROBENIUS_PUSHFORWARD_MOD_L_EQ_QEXP_ARITH_FROB_C_SMUL = prove
 (`!(k:A ring) (G:mat2->bool) p z.
     algebraically_closed_field k /\ prime p /\ ring_char k = p /\
     (?x. transcendental_over (k,qexp_function_field_c k G) (laurent_const k)
            x /\
          finite_extension
           (subfield_generated (qexp_function_field_c k G)
             (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I) /\
     z IN group_carrier
           (curve_pic0 (k,qexp_function_field_c k G) (laurent_const k))
     ==> qexp_frobenius_pushforward_mod_l k G p z =
         IMAGE (frag_extend
                 (frag_of o IMAGE (FST(qexp_arith_frob_c k p G)))) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ perfect_field k /\
    field_extension (k,qexp_function_field_c k G) (laurent_const k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
                 QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  UNDISCH_TAC
   `z IN group_carrier
      (curve_pic0 (k,qexp_function_field_c (k:A ring) G) (laurent_const k))`
  THEN ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:mat2->bool`; `p:num`;
    `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`;
    `frag_extend (frag_of o qexp_frobenius_place_mod_l (k:A ring) G p) d`]
   QEXP_FROBENIUS_PUSHFORWARD_MOD_L_MK_EQ_MK_OF_EQ_MAPDOMAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
    `laurent_const (k:A ring)`;
    `FST(qexp_arith_frob_c (k:A ring) p G)`;
    `SND(qexp_arith_frob_c (k:A ring) p G)`;
    `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
   CURVE_PIC0_IMAGE_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `p:num`]
      QEXP_ARITH_FROB_C_SEMILINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`qexp_arith_frob_c (k:A ring) p G`,
      `q:((((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))#(A->A)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; CURVE_SEMILINEAR_GROUP; IN_ELIM_PAIR_THM] THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC QEXP_FROBENIUS_PLACE_MOD_L_EQ_QEXP_ARITH_FROB_C_SMUL THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `d IN group_carrier (free_abelian_group
      {w | curve_place (k,qexp_function_field_c (k:A ring) G)
                       (laurent_const k) w})` THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  ASM_SIMP_TAC[]);;

prioritize_real();;

the_interface := modcurve_qexpfrobpushsmul_saved_interface;;
