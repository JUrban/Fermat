(* ========================================================================== *)
(* FLT/cuspidaldivisor.ml.                                                   *)
(* The cuspidal divisor (0) - (oo) of X_0(n) over an algebraically closed     *)
(* field l with h from the rationals (the cusps cusp_zero_bar and             *)
(* cusp_infty_bar of modular_function_field_bar l h n), its class in the      *)
(* degree-zero Picard group jzero l h n, and for a prime level: (l - 1)       *)
(* times the cuspidal divisor is the divisor of the modular unit series,      *)
(* so the order of the cuspidal class divides n - 1.                          *)
(* Definitions: cuspidal_divisor                                             *)
(* (a fragment on the places) and cuspidal_class (a right coset of the        *)
(* degree-zero principal divisors). One helper (the cuspidal divisor has      *)
(* degree 0); no overloads or infix.                                          *)
(* Numeral priority: real, pinned after the needs;                           *)
(* prioritize_real at the end, then the interface is restored.                *)
(* ========================================================================== *)

let cuspidaldivisor_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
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
needs "FLT/mfbarunitord.ml";;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/modcurve_twocusps.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := true;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* The divisor (cusp_zero_bar) - (cusp_infty_bar) of                         *)
(* modular_function_field_bar l h n over l.                                  *)
(* -------------------------------------------------------------------------- *)
let CUSPIDAL_DIVISOR = new_definition
 `cuspidal_divisor (l:B ring) (h:real->B) (n:num) =
   frag_sub (frag_of (cusp_zero_bar l h n)) (frag_of (cusp_infty_bar l h n))`;;

(* -------------------------------------------------------------------------- *)
(* For l prime and the modular unit series in the full function field of     *)
(* X_0(l) over the rationals, (l - 1) times the cuspidal divisor, read at a  *)
(* place v, is the order at v of the unit series moved to k: the orders at   *)
(* the two cusps (FLT/mfbarunitord.ml) and 0 off the cusps                   *)
(* (FLT/modcurve_unitseriesord.ml).                                          *)
(* -------------------------------------------------------------------------- *)
let SMUL_CUSPIDAL_DIVISOR_APPLY_EQ_ORD = prove
 (`!(k:B ring) (h:real->B) l v.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        modular_unit_series l IN
        ring_carrier(x0_function_field_full rational_field l) /\
        curve_place (k,modular_function_field_bar k h l) (laurent_const k) v
        ==> dest_frag (frag_cmul ((&l - &1):int) (cuspidal_divisor k h l)) v =
            curve_ord (modular_function_field_bar k h l) v
              (laurent_coeffmap (rational_field,k) h
                (modular_unit_series l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ 1 < l` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_GE_2; ARITH_RULE `2 <= l ==> 1 < l`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(cusp_zero_bar k h l = cusp_infty_bar (k:B ring) (h:real->B) l) /\
    ~(cusp_infty_bar k h l = cusp_zero_bar (k:B ring) (h:real->B) l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `~(a:A = b) ==> ~(a = b) /\ ~(b = a)`) THEN
    MATCH_MP_TAC CUSP_ZERO_BAR_NE_CUSP_INFTY_BAR THEN
    ASM_SIMP_TAC[IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME];
    ALL_TAC] THEN
  REWRITE_TAC[CUSPIDAL_DIVISOR; DEST_FRAG_CMUL; DEST_FRAG_SUB;
              DEST_FRAG_OF] THEN
  ASM_CASES_TAC `v = cusp_infty_bar (k:B ring) (h:real->B) l` THENL
   [ASM_SIMP_TAC[ORD_CUSP_INFTY_BAR_COEFFEMB_MODULAR_UNIT_SERIES] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `v = cusp_zero_bar (k:B ring) (h:real->B) l` THENL
   [ASM_SIMP_TAC[ORD_CUSP_ZERO_BAR_COEFFEMB_MODULAR_UNIT_SERIES] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP THEN
  ASM_REWRITE_TAC[MODULAR_JBAR] THEN
  ASM_MESON_TAC[EQ_CUSP_INFTY_BAR_OR_EQ_CUSP_ZERO_BAR]);;

(* -------------------------------------------------------------------------- *)
(* The class of the cuspidal divisor in the degree-zero Picard group, a      *)
(* right coset of the degree-zero principal divisors in the free abelian     *)
(* group on the places.                                                      *)
(* -------------------------------------------------------------------------- *)
let CUSPIDAL_CLASS = new_definition
 `cuspidal_class (l:B ring) (h:real->B) (n:num) =
   right_coset
    (free_abelian_group
      {v | curve_place (l,modular_function_field_bar l h n) (laurent_const l)
                       v})
    (curve_principal_divisors (l,modular_function_field_bar l h n)
       (laurent_const l) INTER
     {e | curve_divisor_degree (l,modular_function_field_bar l h n)
            (laurent_const l) e = &0})
    (cuspidal_divisor l h n)`;;

(* -------------------------------------------------------------------------- *)
(* Helper: for n nonzero the cuspidal divisor lies in the free abelian        *)
(* group on the places and has degree 0 (both cusps have degree 1 over the    *)
(* algebraically closed l). Here CUSPIDAL_DIVISOR_DEGREE_ZERO.                *)
(* -------------------------------------------------------------------------- *)
let CUSPIDAL_DIVISOR_DEGREE_ZERO = prove
 (`!(l:B ring) (h:real->B) n.
     algebraically_closed_field l /\ ring_homomorphism(rational_field,l) h /\
     ~(n = 0)
     ==> cuspidal_divisor l h n IN
         group_carrier(free_abelian_group
           {v | curve_place (l,modular_function_field_bar l h n)
                            (laurent_const l) v}) /\
         curve_divisor_degree (l,modular_function_field_bar l h n)
           (laurent_const l) (cuspidal_divisor l h n) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l,modular_function_field_bar l h n) (laurent_const l) /\
    curve_place (l,modular_function_field_bar l h n) (laurent_const l)
      (cusp_infty_bar l h n) /\
    curve_place (l,modular_function_field_bar l h n) (laurent_const l)
      (cusp_zero_bar (l:B ring) h n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
                 CUSP_INFTY_BAR_CURVE_PLACE; CUSP_ZERO_BAR_CURVE_PLACE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CUSPIDAL_DIVISOR; FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `frag_support (frag_of (cusp_zero_bar (l:B ring) h n)) UNION
      frag_support (frag_of (cusp_infty_bar (l:B ring) h n))` THEN
    REWRITE_TAC[FRAG_SUPPORT_SUB; FRAG_SUPPORT_OF] THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[CUSPIDAL_DIVISOR; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_OF] THEN
  SUBGOAL_THEN
   `curve_place_degree (l,modular_function_field_bar l h n) (laurent_const l)
      (cusp_infty_bar l h n) = 1 /\
    curve_place_degree (l,modular_function_field_bar l h n) (laurent_const l)
      (cusp_zero_bar (l:B ring) h n) = 1`
  (fun th -> REWRITE_TAC[th; INT_SUB_REFL]) THEN
  ASM_SIMP_TAC[CUSP_INFTY_BAR_CURVE_PLACE] THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
  EXISTS_TAC `modular_jbar (l:B ring) h` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
    REWRITE_TAC[MODULAR_JBAR; modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FULL_BASE_CHANGE_FINITE_OVER_JQ]]);;

(* -------------------------------------------------------------------------- *)
(* For n prime the order of the cuspidal class in jzero l h n divides n - 1: *)
(* (n - 1) times the cuspidal divisor is the principal divisor of the        *)
(* modular unit series (SMUL_CUSPIDAL_DIVISOR_APPLY_EQ_ORD), then            *)
(* CURVE_PIC0_ORDER_DIVIDES.                                                 *)
(* -------------------------------------------------------------------------- *)
let ADD_ORDER_OF_CUSPIDAL_CLASS_DVD = prove
 (`!(l:B ring) (h:real->B) n.
     algebraically_closed_field l /\ ring_homomorphism(rational_field,l) h /\
     prime n
     ==> group_element_order (jzero l h n) (cuspidal_class l h n) divides
         n - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ 1 < n /\ 1 <= n /\ 2 <= n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSPIDAL_DIVISOR_DEGREE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l,modular_function_field_bar l h n) (laurent_const l) /\
    curve_place (l,modular_function_field_bar l h n) (laurent_const l)
      (cusp_infty_bar l h n) /\
    ~(cusp_infty_bar l h n = cusp_zero_bar (l:B ring) h n) /\
    modular_unit_series n IN
    ring_carrier(x0_function_field_full rational_field n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
                 CUSP_INFTY_BAR_CURVE_PLACE;
                 MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL] THEN
    MATCH_MP_TAC(MESON[] `~(a:A = b) ==> ~(b = a)`) THEN
    MATCH_MP_TAC CUSP_ZERO_BAR_NE_CUSP_INFTY_BAR THEN
    ASM_SIMP_TAC[IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME];
    ALL_TAC] THEN
  REWRITE_TAC[jzero; CUSPIDAL_CLASS] THEN
  MATCH_MP_TAC CURVE_PIC0_ORDER_DIVIDES THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `cuspidal_divisor (l:B ring) h n IN
      group_carrier(free_abelian_group
       {v | curve_place (l,modular_function_field_bar l h n)
                        (laurent_const l) v})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
    ALL_TAC] THEN
  EXISTS_TAC
   `laurent_coeffmap (rational_field,l:B ring) h (modular_unit_series n)` THEN
  SUBGOAL_THEN
   `!w. curve_place (l,modular_function_field_bar l h n)
                    (laurent_const (l:B ring)) w
        ==> dest_frag (frag_cmul (&(n - 1):int) (cuspidal_divisor l h n)) w =
            curve_ord (modular_function_field_bar l h n) w
              (laurent_coeffmap (rational_field,l) h
                (modular_unit_series n))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMUL_CUSPIDAL_DIVISOR_APPLY_EQ_ORD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
        RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      UNDISCH_TAC `modular_unit_series n IN
                   ring_carrier(x0_function_field_full rational_field n)` THEN
      REWRITE_TAC[x0_function_field_full] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `cusp_infty_bar (l:B ring) h n`) THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; CUSPIDAL_DIVISOR; DEST_FRAG_CMUL;
                    DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
    REWRITE_TAC[INT_ENTIRE; INT_SUB_0; INT_OF_NUM_EQ] THEN
    ASM_ARITH_TAC]);;

prioritize_real();;

the_interface := cuspidaldivisor_saved_interface;;
