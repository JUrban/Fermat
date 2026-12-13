(* ========================================================================== *)
(* FLT/atkinlehnerunitseries.ml: the Atkin-Lehner involution                 *)
(* atkin_lehner_involution_full d Q (FLT/modcurve_prolongtuple.ml) of the    *)
(* modular unit series                                                       *)
(* u = Delta(z) / Delta(Q z).                                                 *)
(* When an Atkin-Lehner automorphism of level d * Q exists, the chosen one    *)
(* agrees with the Fricke involution fricke_involution_full Q on              *)
(* x0_function_field rational_field Q: both swap j and j(q^Q), and they fix   *)
(* the constants (X0_FUNCTION_FIELD_HOM_EXT of FLT/modcurve_x0.ml). The       *)
(* unit series lies in that field (X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ), *)
(* so FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES_NONZERO                      *)
(* (FLT/frickeunitseriesnz.ml) gives Q^12 u^-1.                               *)
(* ========================================================================== *)

let atkinlehnerunitseries_saved_interface = !the_interface;;

type_invention_error := false;;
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
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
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
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_prolongtuple.ml";;
needs "FLT/modcurve_frickejline.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_frickefullqexp.ml";;
needs "FLT/mf_deltadiag.ml";;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/ecdivpoly.ml";;
needs "FLT/mf_constredgauss.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_heckeswapgeom.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_num();;
needs "FLT/polyrange.ml";;
prioritize_complex();;
needs "FLT/modcurve_bcconstants.ml";;
type_invention_error := false;;
needs "FLT/frickeunitseriesnz.ml";;
needs "FLT/modcurve_x0gen.ml";;
type_invention_error := true;;

prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* ATKIN_LEHNER_INVOLUTION_FULL_GALOIS (helper, the analogue of               *)
(* FRICKE_INVOLUTION_FULL_GALOIS): atkin_lehner_involution_full n l is in     *)
(* the Galois group of x0_function_field_full rational_field (n * l) over Q.  *)
(* -------------------------------------------------------------------------- *)
let ATKIN_LEHNER_INVOLUTION_FULL_GALOIS = prove
 (`!(n:num) (l:num). atkin_lehner_involution_full n l IN
         group_carrier
          (galois_group
            (rational_field,x0_function_field_full rational_field (n * l))
            (laurent_const rational_field))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I;
                RING_AUTOMORPHISM_I; I_THM]]);;

(* -------------------------------------------------------------------------- *)
(* IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL (helper): when the   *)
(* Galois group has an Atkin-Lehner automorphism, the chosen one is one.      *)
(* -------------------------------------------------------------------------- *)
let IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL = prove
 (`!(n:num) (l:num). (?s. s IN group_carrier
                  (galois_group
                    (rational_field,
                     x0_function_field_full rational_field (n * l))
                    (laurent_const rational_field)) /\
            is_atkin_lehner_aut_full n l s)
         ==> is_atkin_lehner_aut_full n l (atkin_lehner_involution_full n l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* ATKIN_LEHNER_INVOLUTION_FULL_EQ_FRICKE_INVOLUTION_FULL (general lemma):   *)
(* for d, Q <> 0, if an Atkin-Lehner automorphism of level d * Q exists,     *)
(* atkin_lehner_involution_full d Q agrees with fricke_involution_full Q     *)
(* on x0_function_field rational_field Q.                                    *)
(* -------------------------------------------------------------------------- *)
let ATKIN_LEHNER_INVOLUTION_FULL_EQ_FRICKE_INVOLUTION_FULL = prove
 (`!d Q x. ~(d = 0) /\ ~(Q = 0) /\
           (?s. s IN group_carrier
                      (galois_group
                        (rational_field,
                         x0_function_field_full rational_field (d * Q))
                        (laurent_const rational_field)) /\
                is_atkin_lehner_aut_full d Q s) /\
           x IN ring_carrier(x0_function_field rational_field Q)
           ==> atkin_lehner_involution_full d Q x =
               fricke_involution_full Q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `Q:num`] ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
  MP_TAC(SPECL [`d:num`; `Q:num`]
    IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `Q:num` FRICKE_INVOLUTION_FULL_GALOIS) THEN
  MP_TAC(SPEC `Q:num` IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EXISTS_FRICKE_AUT_FULL_NONZERO]; ALL_TAC] THEN
  ABBREV_TAC `f = fricke_involution_full Q` THEN
  ABBREV_TAC `t = atkin_lehner_involution_full d Q` THEN
  REWRITE_TAC[IN_GALOIS_GROUP; is_fricke_aut_full;
              IS_ATKIN_LEHNER_AUT_FULL] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`1`; `Q:num`] th) THEN
                       MP_TAC(SPECL [`Q:num`; `1`] th)) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `1`) THEN
  REWRITE_TAC[DIVIDES_1; MULT_CLAUSES; ARITH_EQ] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field rational_field (Q:num)) SUBSET
    ring_carrier(x0_function_field_full rational_field Q) /\
    ring_carrier(x0_function_field_full rational_field Q) SUBSET
    ring_carrier(x0_function_field_full rational_field (d * Q)) /\
    ring_carrier(x0_function_field_full rational_field (d * Q)) SUBSET
    ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_SUBSET_FULL; FIELD_RATIONAL_FIELD] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_MONO THEN
      MESON_TAC[divides; MULT_SYM];
      REWRITE_TAC[x0_function_field_full;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. ring_0(x0_function_field rational_field n) =
         ring_0(laurent_field rational_field) /\
         ring_1(x0_function_field rational_field n) =
         ring_1(laurent_field rational_field) /\
         ring_neg(x0_function_field rational_field n) =
         ring_neg(laurent_field rational_field) /\
         ring_add(x0_function_field rational_field n) =
         ring_add(laurent_field rational_field) /\
         ring_mul(x0_function_field rational_field n) =
         ring_mul(laurent_field rational_field)) /\
    (!n. ring_0(x0_function_field_full rational_field n) =
         ring_0(laurent_field rational_field) /\
         ring_1(x0_function_field_full rational_field n) =
         ring_1(laurent_field rational_field) /\
         ring_neg(x0_function_field_full rational_field n) =
         ring_neg(laurent_field rational_field) /\
         ring_add(x0_function_field_full rational_field n) =
         ring_add(laurent_field rational_field) /\
         ring_mul(x0_function_field_full rational_field n) =
         ring_mul(laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; x0_function_field_full;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m g. ring_carrier(x0_function_field rational_field (Q:num)) SUBSET
          ring_carrier(x0_function_field_full rational_field m) /\
          ring_carrier(x0_function_field_full rational_field m) SUBSET
          ring_carrier(x0_function_field_full rational_field (d * Q)) /\
          ring_homomorphism(x0_function_field_full rational_field m,
                            x0_function_field_full rational_field m) g
          ==> ring_homomorphism(x0_function_field rational_field Q,
                                x0_function_field_full rational_field (d * Q))
                               g`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_homomorphism] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `Q:num`]
      MODULAR_JQ_IN_X0_FUNCTION_FIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field 1 (modular_jq rational_field) =
    modular_jq rational_field`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_1; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `Q:num`;
    `x0_function_field_full rational_field ((d:num) * Q)`;
    `t:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `f:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
   X0_FUNCTION_FIELD_HOM_EXT) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `(d:num) * Q` THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS]; REWRITE_TAC[SUBSET_REFL];
      ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `Q:num` THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[]]);;

let ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES = prove
 (`!d Q. ~(d = 0) /\ ~(Q = 0) /\
         (?s. s IN group_carrier
                    (galois_group
                      (rational_field,
                       x0_function_field_full rational_field (d * Q))
                      (laurent_const rational_field)) /\
              is_atkin_lehner_aut_full d Q s)
         ==> atkin_lehner_involution_full d Q (modular_unit_series Q) =
             ring_mul (laurent_field rational_field)
              (laurent_const rational_field ((&Q:real) pow 12))
              (ring_inv (laurent_field rational_field)
                        (modular_unit_series Q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `modular_unit_series Q IN
    ring_carrier(x0_function_field rational_field Q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `Q:num`]
      X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; X0_FUNCTION_FIELD_GENERATION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `fricke_involution_full Q (modular_unit_series Q)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION_FULL_EQ_FRICKE_INVOLUTION_FULL THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES_NONZERO THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL]]);;

prioritize_real();;

the_interface := atkinlehnerunitseries_saved_interface;;
