(* ========================================================================= *)
(* The Hecke correspondence of level q on X_0(N) in characteristic q (the    *)
(* geometric-level Frobenius fibre): for a prime q not dividing N, a         *)
(* field k of characteristic q and a specialization sp of the places of      *)
(* the base change F N = modular_function_field_bar k0 hq N (k0 of           *)
(* characteristic 0, every place of level N * q of degree 1) to places       *)
(* of x0_function_field k N with the laws d1 and d2 of a place               *)
(* specialization (place_spec_d1, place_spec_d2), sp pushes the Hecke        *)
(* correspondence hecke_div_bar of a place v forward to the divisor          *)
(* Frob(sp v) + q Ver(sp v). New constants: the Verschiebung on places       *)
(* (the place whose Frobenius is u, by choice) and the Frobenius push        *)
(* forward, pull back and Hecke fibre maps on divisors (frags).              *)
(* The divisor of a place v is frag_of v, the push forward by sp is          *)
(* frag_extend (frag_of o sp), divisors of x0_function_field k N are frags   *)
(* of its places; HECKE_INPUTS_ALONG_OF_PRIME gives the finiteness here; the *)
(* typing of sp (places to places) is a hypothesis. Residue degrees 1 come   *)
(* from                                                                      *)
(* CURVE_INERTIA_DEGREE_RATIONAL (FLT/curverestrict.ml).                     *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs; prioritize_real at         *)
(* the end and the interface is restored as the last line.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

let modcurve_heckefibregeom_saved_interface = !the_interface;;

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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/perfect.ml";;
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
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curvefrobfixed.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_heckebar.ml";;
needs "FLT/modcurve_heckediv.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/modcurve_bcconstants.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_frobplaces.ml";;
needs "FLT/modcurve_gluedata.ml";;
needs "FLT/modcurve_placespecdef.ml";;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: the coefficientwise q-th power maps x0_function_field k N        *)
(* into itself for any field k of characteristic q prime (no                 *)
(* perfectness; X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IMAGE gives onto        *)
(* for k perfect).                                                           *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IN = prove
 (`!(k:A ring) q N x.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        x IN ring_carrier(x0_function_field k N)
        ==> laurent_coeffmap (k,k) (\c. ring_pow k c q) x IN
            ring_carrier(x0_function_field k N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_coeffmap (k,k) (\c:A. ring_pow k c q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    ASM_SMT_TAC[TRIVIAL_RING_10; field];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN ring_carrier(x0_function_field (k:A ring) N)` THEN
  REWRITE_TAC[x0_function_field] THEN
  ABBREV_TAC
   `G = IMAGE (laurent_const k) (ring_carrier k) UNION
        {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}` THEN
  SUBGOAL_THEN `G SUBSET ring_carrier(laurent_field (k:A ring))` ASSUME_TAC
    THENL
   [EXPAND_TAC "G" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`;
    `G:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k)
      (IMAGE (laurent_coeffmap (k,k) (\c:A. ring_pow k c q)) G)) SUBSET
    ring_carrier(subfield_generated (laurent_field k) G)`
  MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,k) (\c:A. ring_pow k c q) z IN G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(z:((1->num)->A)#((1->num)->A)->bool) IN G` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; MODULAR_JQ_COEFFMAP;
                 MODULAR_JQ_COEFFMAP_QEXPAND] THEN
    ASM_MESON_TAC[RING_POW];
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General: the Frobenius on places sends a place to a place, for any        *)
(* field k of characteristic q prime: it is the restriction of w along       *)
(* the q-expansion by q, over which x0_function_field k N is algebraic       *)
(* (y^q is the q-expansion of the coefficientwise q-th power of y).          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL = prove
 (`!(k:A ring) q N w.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) w
        ==> curve_place (k,x0_function_field k N) (laurent_const k)
             (frob_on_places_geom_level k q N w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frob_on_places_geom_level] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field (k:A ring) N) (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(x0_function_field (k:A ring) N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field k N,x0_function_field (k:A ring) N)
      (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field (k:A ring) N`; `laurent_field (k:A ring)`;
      `ring_carrier(x0_function_field (k:A ring) N)`;
      `laurent_qexpand (k:A ring) q`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    REWRITE_TAC[x0_function_field; SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM x0_function_field] THEN
      ASM_MESON_TAC[X0_FUNCTION_FIELD_QEXPAND_CHAR]];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PLACE_RESTRICT_ALONG_ALGEBRAIC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]] THEN
  SUBGOAL_THEN
   `field_extension (x0_function_field k N,x0_function_field (k:A ring) N)
      (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[TRIVIAL_RING_10; field];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[algebraic_extension] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `y IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) N`;
    `y:((1->num)->A)#((1->num)->A)->bool`; `q:num`] ALGEBRAIC_OVER_POW_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_pow (x0_function_field k N) y q =
    laurent_qexpand k q (laurent_coeffmap (k,k) (\c:A. ring_pow k c q) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`;
                   `y:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_POW_CHAR_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IN]]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of the Hecke correspondence of a place v is the        *)
(* Hecke fibre of sp v: Frob(sp v) + q Ver(sp v).                            *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_heckefibregeom_saved_interface;;
