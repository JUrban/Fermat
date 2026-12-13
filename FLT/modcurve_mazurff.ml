(* ========================================================================= *)
(* The function field of X_0(N): integral j(q^d) multiples, the Fricke       *)
(* involution on the base change, place degrees and the curve over l.        *)
(*                                                                           *)
(* Main statements: MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL,                *)
(* X0_FUNCTION_FIELD_PLACE_DEGREE_NONZERO,                                   *)
(* FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND,                                   *)
(* TRANSCENDENTAL_COEFFMAP_MODULAR_JQ_X0_FULL,                               *)
(* CURVE_OVER_LAURENT_BASE_CHANGE_X0_FUNCTION_FIELD_FULL and                 *)
(* CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR. New constants: is_fricke_aut_full, *)
(* fricke_involution_full and fricke_involution_bar (the geometric           *)
(* automorphism is base_change_aut of FLT/jonehecke.ml).                     *)
(* General lemmas: RING_ZPOLY2_MONIC_ROOT_INTEGRAL (a root of a polynomial   *)
(* in two variables, monic in the second, is integral),                      *)
(* X0_FUNCTION_FIELD_EXTENSION (copy of the local lemma JS_X0_FIELD_EXTENSION *)
(* of FLT/modcurve_jqsep.ml), X0_FULL_QEXPAND_MODULAR_JQ and                 *)
(* X0_FULL_SUBRING_GENERATED.                                                *)
(* ========================================================================= *)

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
needs "FLT/modcurve_phi.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/modcurve_x0degree.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/jonehecke.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := true;;

let modcurve_mazurff_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A root of a two-variable integer polynomial monic in y is integral.       *)
(* ------------------------------------------------------------------------- *)

(* RING_ZPOLY2_MONIC_ROOT_INTEGRAL: if x is in s, the coefficients c a b     *)
(* vanish outside a, b <= m, the y-degree is n with leading coefficient      *)
(* 1 (constant in x), and the polynomial vanishes at (x,y), then y is        *)
(* integral over the subring generated by s.                                 *)
let RING_ZPOLY2_MONIC_ROOT_INTEGRAL = prove
 (`!(r:A ring) s (c:num->num->int) m n x y.
     s SUBSET ring_carrier r /\ x IN s /\ y IN ring_carrier r /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c n b = if b = 0 then &1 else &0) /\
     (!a b. n < a ==> c a b = &0) /\
     ring_sum r (0..m)
      (\a. ring_mul r
            (ring_sum r (0..m)
              (\b. ring_mul r (ring_of_int r (c a b)) (ring_pow r (x:A) b)))
            (ring_pow r y a)) = ring_0 r
     ==> integral_element (subring_generated r s,r) I y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:num) <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `!b. (c:num->num->int) n b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\a. ring_sum r (0..m)
         (\b. ring_mul r (ring_of_int r ((c:num->num->int) a b))
              (ring_pow r (x:A) b))`] THEN
  ASM_REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated r (s:A->bool)`; `r:A ring`; `\x:A. x`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN REWRITE_TAC[RING_OF_INT];
      MATCH_MP_TAC IN_SUBRING_POW THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `ring_0 (r:A ring)`
      o rand o concl)) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..n)
     (\a. ring_mul r
           (ring_sum r (0..m)
             (\b. ring_mul r (ring_of_int r ((c:num->num->int) a b))
                  (ring_pow r (x:A) b)))
           (ring_pow r y a))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `0..n = n INSERT {i | i < n}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                 RING_MUL; RING_POW; RING_SUM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!b. ring_mul r (ring_of_int r (if b = 0 then &1 else &0))
                   (ring_pow r (x:A) b) =
          if b = 0 then ring_1 r else ring_0 r`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN ASM_CASES_TAC `(b:num) = 0` THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0;
                      RING_POW_0] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_POW; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:num) < a` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO; RING_POW;
                 RING_SUM_0; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion j(q^(d l)) is integral over a field containing j(q^d).    *)
(* ------------------------------------------------------------------------- *)

(* For modular polynomial data of level l and j(q^d) in an intermediate      *)
(* field F of the Laurent series over K, j(q^(d l)) is integral over F.      *)
(* Here the data are the integer coefficients c of the modular               *)
(* polynomial (monic of degree psi(l) in the second variable) and F is       *)
(* any subset s.                                                             *)
let MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL = prove
 (`!(k:A ring) s l (c:num->num->int) m d.
     field k /\ s SUBSET ring_carrier(laurent_field k) /\
     ~(l = 0) /\ ~(d = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi l) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi l < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field l (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     laurent_qexpand k d (modular_jq k) IN s
     ==> integral_element
          (subring_generated (laurent_field k) s,laurent_field k) I
          (laurent_qexpand k (d * l) (modular_jq k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_ZPOLY2_MONIC_ROOT_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC
   [`c:num->num->int`; `m:num`; `dedekind_psi l`;
    `laurent_qexpand k d (modular_jq (k:A ring))`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. laurent_const k (ring_of_int k z) =
        ring_of_int (laurent_field (k:A ring)) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `l:num`; `d:num`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_REWRITE_TAC[LAURENT_ZPOLY2]);;

(* ------------------------------------------------------------------------- *)
(* Places of the function field of X_0(n) have nonzero degree.               *)
(* ------------------------------------------------------------------------- *)

(* X0_FUNCTION_FIELD_EXTENSION: for n <> 0 the function field                *)
(* x0_function_field k n of X_0(n) is a field extension of k along           *)
(* laurent_const k.                                                          *)
let X0_FUNCTION_FIELD_EXTENSION = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> field_extension (k,x0_function_field k n) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  ASM_SIMP_TAC[field_extension; x0_function_field; FIELD_SUBFIELD_GENERATED;
               LAURENT_FIELD] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))} SUBSET
    ring_carrier(laurent_field k)`
  (ASSUME_TAC o MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:A ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP
     (SET_RULE `(s:B->bool) UNION t SUBSET u ==> s SUBSET u`));
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:A. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

(* For N <> 0 every place w of x0_function_field k N has nonzero degree.     *)
(* Proof: the field is finite over k(j)                                      *)
(* (X0_FUNCTION_FIELD_FINITE_OVER_JQ), so                                    *)
(* CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD applies with x = j.             *)
let X0_FUNCTION_FIELD_PLACE_DEGREE_NONZERO = prove
 (`!(k:A ring) n w.
        field k /\ ~(n = 0) /\
        curve_place (k,x0_function_field k n) (laurent_const k) w
        ==> ~(curve_place_degree (k,x0_function_field k n) (laurent_const k)
                                 w = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
  EXISTS_TAC `modular_jq (k:A ring)` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; MODULAR_JQ_IN_X0_FUNCTION_FIELD;
               X0_FUNCTION_FIELD_FINITE_OVER_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution on the base change of the full field of X_0(n).     *)
(* ------------------------------------------------------------------------- *)

(* X0_FULL_QEXPAND_MODULAR_JQ: j(q^d) lies in x0_function_field_full k n     *)
(* for every nonzero divisor d of n.                                         *)
let X0_FULL_QEXPAND_MODULAR_JQ = prove
 (`!(k:A ring) n d.
        field k /\ ~(d = 0) /\ d divides n
        ==> laurent_qexpand k d (modular_jq k) IN
            ring_carrier(x0_function_field_full k n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP MC_X0_FULL_GENS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
  REWRITE_TAC[GSYM x0_function_field_full] THEN
  MATCH_MP_TAC(SET_RULE `(x:B) IN t ==> s UNION t SUBSET u ==> x IN u`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `d:num` THEN
  ASM_REWRITE_TAC[]);;

(* X0_FULL_SUBRING_GENERATED: the subring of the Laurent field               *)
(* generated by the carrier of x0_function_field_full k n is that field.     *)
let X0_FULL_SUBRING_GENERATED = prove
 (`!(k:A ring) n.
        field k
        ==> subring_generated (laurent_field k)
              (ring_carrier(x0_function_field_full k n)) =
            x0_function_field_full k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_SUBFIELD) THEN
  ASM_REWRITE_TAC[subfield_of] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RINGS_EQ; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; x0_function_field_full;
              SUBFIELD_GENERATED]);;

(* is_fricke_aut_full: s maps j(q^a) to j(q^b) whenever a * b = n with a, b  *)
(* <> 0.                                                                     *)
let is_fricke_aut_full = new_definition
 `is_fricke_aut_full (n:num)
    (s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)) <=>
        !a b. a * b = n /\ ~(a = 0) /\ ~(b = 0)
              ==> s(laurent_qexpand rational_field a
                      (modular_jq rational_field)) =
                  laurent_qexpand rational_field b
                    (modular_jq rational_field)`;;

(* fricke_involution_full: a choice of an automorphism of                    *)
(* x0_function_field_full rational_field n over Q that is a Fricke           *)
(* automorphism when one exists, else the identity.                          *)
let fricke_involution_full = new_definition
 `fricke_involution_full (n:num) =
        if ?s. s IN group_carrier
                     (galois_group
                       (rational_field,x0_function_field_full rational_field n)
                       (laurent_const rational_field)) /\
               is_fricke_aut_full n s
        then @s. s IN group_carrier
                       (galois_group
                         (rational_field,
                          x0_function_field_full rational_field n)
                         (laurent_const rational_field)) /\
                 is_fricke_aut_full n s
        else I`;;

(* fricke_involution_bar: base_change_aut of fricke_involution_full n, over  *)
(* any field l with a ring homomorphism h from Q.                            *)
let fricke_involution_bar = new_definition
 `fricke_involution_bar (l:B ring) (h:real->B) (n:num) =
        base_change_aut l h (x0_function_field_full rational_field n)
                        (fricke_involution_full n)`;;

(* The Fricke involution on the base change maps the coefficient image of    *)
(* j(q^a) to that of j(q^b) (N <> 0, a * b = N, fricke_involution_full N a   *)
(* Fricke automorphism).                                                     *)
let FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND = prove
 (`!(l:B ring) (h:real->B) n a b.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
        is_fricke_aut_full n (fricke_involution_full n) /\ a * b = n
        ==> fricke_involution_bar l h n
              (laurent_coeffmap (rational_field,l) h
                (laurent_qexpand rational_field a
                  (modular_jq rational_field))) =
            laurent_coeffmap (rational_field,l) h
              (laurent_qexpand rational_field b (modular_jq rational_field))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((a:num) = 0) /\ ~((b:num) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[fricke_involution_bar] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                 `x0_function_field_full rational_field n`;
                 `fricke_involution_full n`]
    BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD;
                 X0_FULL_SUBRING_GENERATED] THEN
    REWRITE_TAC[fricke_involution_full] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
      REWRITE_TAC[RING_AUTOMORPHISM_I]];
    ALL_TAC] THEN
  REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(MP_TAC o SPEC
   `laurent_qexpand rational_field a (modular_jq rational_field)` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    UNDISCH_TAC `(a:num) * b = n` THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC `is_fricke_aut_full n (fricke_involution_full n)` THEN
  REWRITE_TAC[is_fricke_aut_full] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The base change of the full function field of X_0(n) is a curve.          *)
(* ------------------------------------------------------------------------- *)

(* The coefficient image of j is transcendental over l in the base change of *)
(* the full function field of level n (l a field with a homomorphism from Q, *)
(* any n): the base change is x0_function_field_full l n and the image of j  *)
(* is the j of l.                                                            *)
let TRANSCENDENTAL_COEFFMAP_MODULAR_JQ_X0_FULL = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h
     ==> transcendental_over
          (l,laurent_base_change (rational_field,l) h
               (x0_function_field_full rational_field n))
          (laurent_const l)
          (laurent_coeffmap (rational_field,l) h (modular_jq rational_field))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB; X0_FUNCTION_FIELD_FULL_BASE_CHANGE;
               FIELD_RATIONAL_FIELD; X0_FULL_JQ_TRANSCENDENTAL]);;

(* The base change of the full function field of level N to l is a curve     *)
(* over l (l a field with the ring homomorphism h from Q, N <> 0): the base  *)
(* change is x0_function_field_full l n, finite over l(j) with j             *)
(* transcendental, and l is perfect.                                         *)
let CURVE_OVER_LAURENT_BASE_CHANGE_X0_FUNCTION_FIELD_FULL = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0)
     ==> curve_over
          (l,laurent_base_change (rational_field,l) h
               (x0_function_field_full rational_field n))
          (laurent_const l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field(l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    X0_FULL_BASE_CHANGE_FINITE_OVER_JQ) THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB;
               X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `modular_jq (l:B ring)` THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_JQ_TRANSCENDENTAL]);;

(* For N <> 0 the function field modular_function_field_bar l h N is a curve *)
(* over l, for any field l with h.                                           *)
let CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0)
     ==> curve_over (l,modular_function_field_bar l h n) (laurent_const l)`,
  REWRITE_TAC[modular_function_field_bar;
              CURVE_OVER_LAURENT_BASE_CHANGE_X0_FUNCTION_FIELD_FULL]);;

the_interface := modcurve_mazurff_saved_interface;;
