(* ========================================================================= *)
(* The residue of the image of the unit series Delta(q)/Delta(q^q) at a      *)
(* level-one prolongation pair.                                              *)
(* The unit series has order 1 - q with leading coefficient 1                *)
(* (MODULAR_UNIT_SERIES_ORD); by                                             *)
(* COEFF_EMB_MODULAR_UNIT_SERIES_IN_INTEGERS_FST of                          *)
(* FLT/unitseriesintegral.ml the residue r1 maps its image to the            *)
(* coefficientwise reduction, whose coefficient at 1 - q is 1 and whose      *)
(* lower coefficients are 0, so the residue is nonzero and of order 1 - q.   *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 6 theorems of this file are kept.    *)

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
needs "FLT/modcurve_prolongtuple.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateformal.ml";;
needs "FLT/modcurve_stark.ml";;
needs "FLT/modcurve_unitseriesint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/unitseriesintegral.ml";;
type_invention_error := true;;

let unitseriesresidue_saved_interface = !the_interface;;

prioritize_num();;

(* MODULAR_UNIT_SERIES_ORD (general lemma): for p <> 0 the unit series       *)
(* Delta(q)/Delta(q^p) is a nonzero Laurent series over the rationals of     *)
(* order 1 - p with leading coefficient 1.                                   *)
let MODULAR_UNIT_SERIES_ORD = prove
 (`!p. ~(p = 0)
       ==> modular_unit_series p IN
           ring_carrier(laurent_field rational_field) /\
           ~(modular_unit_series p = ring_0(laurent_field rational_field)) /\
           laurent_ord rational_field (modular_unit_series p) = &1 - &p /\
           laurent_coeff rational_field (&1 - &p) (modular_unit_series p) =
           &1`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[modular_unit_series; delta_series_n] THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  ABBREV_TAC `a = rpowser_pow dedekind_eta_unit 24` THEN
  SUBGOAL_THEN `!n. rational((a:num->real) n)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN GEN_TAC THEN MATCH_MP_TAC RATIONAL_INTEGER THEN
    MP_TAC(SPEC `dedekind_eta_unit` RPOWSER_POW_INTEGER) THEN
    REWRITE_TAC[DEDEKIND_ETA_UNIT_INTEGER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->real) 0 = &1` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC RPOWSER_POW_COEFF_0 THEN
    REWRITE_TAC[DEDEKIND_ETA_UNIT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. laurent_coeff rational_field i delta_series =
        if &1 <= i then (a:num->real)(num_of_int(i - &1)) else &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[delta_series] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rational_field`;
                   `\i:int. if &1 <= i then (a:num->real)(num_of_int(i - &1))
                            else &0`; `&1:int`] LAURENT_OF) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(delta_series = ring_0(laurent_field rational_field)) /\
    laurent_ord rational_field delta_series = &1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LRE_ORD_UNIQUE THEN
    ASM_REWRITE_TAC[DELTA_SERIES_IN_CARRIER; INT_LE_REFL; INT_SUB_REFL;
                    NUM_OF_INT_OF_NUM; RATIONAL_FIELD_CLAUSES] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; SIMP_TAC[GSYM INT_NOT_LT]];
    ALL_TAC] THEN
  ABBREV_TAC `g = laurent_qexpand rational_field p delta_series` THEN
  MP_TAC(ISPECL [`rational_field`; `p:num`; `delta_series`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[DELTA_SERIES_IN_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gc")) THEN
  SUBGOAL_THEN `laurent_coeff rational_field (&p) g = &1` ASSUME_TAC THENL
   [REMOVE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[INT_DIVIDES_REFL; INT_OF_NUM_DIV; DIV_REFL] THEN
    ASM_REWRITE_TAC[INT_LE_REFL; INT_SUB_REFL; NUM_OF_INT_OF_NUM];
    REMOVE_THEN "gc" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `~(g = ring_0(laurent_field rational_field)) /\
    laurent_ord rational_field g = &p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(fun th ->
        UNDISCH_TAC `laurent_coeff rational_field (&p) g = &1` THEN
        REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[LRF_COEFF_0; RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
      EXPAND_TAC "g" THEN
      ASM_SIMP_TAC[LAURENT_ORD_QEXPAND; DELTA_SERIES_IN_CARRIER;
                   INT_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = ring_mul (laurent_field rational_field) delta_series
          (ring_inv (laurent_field rational_field) g)` THEN
  SUBGOAL_THEN `s IN ring_carrier(laurent_field rational_field)` ASSUME_TAC
  THENL [EXPAND_TAC "s" THEN
         ASM_SIMP_TAC[RING_MUL; RING_INV; DELTA_SERIES_IN_CARRIER];
         ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (laurent_field rational_field) s g = delta_series`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; LAURENT_FIELD;
                 RING_MUL_RID; DELTA_SERIES_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = ring_0(laurent_field rational_field))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul (laurent_field rational_field) s g = delta_series` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `s:((1->num)->real)#((1->num)->real)->bool`;
                 `g:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `laurent_ord rational_field s = &1 - &p` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `s:((1->num)->real)#((1->num)->real)->bool`;
                 `g:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_COEFF_MUL_ORD) THEN
  ASM_REWRITE_TAC[INT_ARITH `&1 - &p + &p:int = &1`; RATIONAL_FIELD_CLAUSES;
                  REAL_MUL_RID] THEN
  ASM_REWRITE_TAC[INT_LE_REFL; INT_SUB_REFL; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* MODULAR_UNIT_SERIES_COEFF_LT (general lemma): the coefficients of the     *)
(* unit series below 1 - p are 0.                                            *)
let MODULAR_UNIT_SERIES_COEFF_LT = prove
 (`!p i. ~(p = 0) /\ i < &1 - &p
         ==> laurent_coeff rational_field i (modular_unit_series p) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_UNIT_SERIES_ORD) THEN
  MP_TAC(ISPECL [`rational_field`; `modular_unit_series p`] LAURENT_ORD) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

the_interface := unitseriesresidue_saved_interface;;
