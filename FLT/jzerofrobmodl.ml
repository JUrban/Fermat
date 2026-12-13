(* ========================================================================== *)
(* The Frobenius endomorphism F (q-expansion f(q) -> f(q^ell)) of the full    *)
(* modular function field over an algebraically closed field k of             *)
(* characteristic ell, its pushforward and pullback on the Jacobian jzero_c  *)
(* = Pic0 of that field, the mod-ell Hecke operator F_* + F^*, and the       *)
(* Eichler-Shimura relation F_* F_* - T F_* + ell = 0. General lemmas: a     *)
(* ring endomorphism fr of a function field over an                          *)
(* algebraically closed field that fixes the constants and has the q-th       *)
(* powers as image induces a bijection of places with inertia degree 1 and    *)
(* ramification index q; on divisors and on Pic0 classes pullback after       *)
(* pushforward and pushforward after pullback are multiplication by q, the    *)
(* pushforward is bijective, and principal divisors correspond. Also: the     *)
(* full modular function field is finite over k(j) for any field k, hence a   *)
(* curve over every perfect field. Definitions and theorems: jzero_c,        *)
(* frobenius_inputs_modl, frobenius_pushforward_modl,                        *)
(* frobenius_pullback_modl, hecke_operator_modl, X0_FULL_CURVE_OVER_PERFECT, *)
(* FROBENIUS_INPUTS_MODL, FROBENIUS_PULLBACK_PUSHFORWARD_MODL,               *)
(* FROBENIUS_PUSHFORWARD_PULLBACK_MODL, FROBENIUS_PUSHFORWARD_MODL_BIJECTIVE *)
(* and FROBENIUS_FROBENIUS_SUB_HECKE_OPERATOR_MODL.                          *)
(* ========================================================================== *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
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
needs "Algebra/nullstellensatz.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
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
needs "Multivariate/transcendentals.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curvefrobendo.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqfrob.ml";;
type_invention_error := true;;

let jzerofrobmodl_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* X0_FULL_QEXPAND_CHAR: general: in characteristic ell the q-expansion map   *)
(* f(q) -> f(q^ell) is a ring monomorphism of the full modular function field *)
(* into itself fixing the constants and sending each j(q^d) to its ell-th     *)
(* power.                                                                     *)
(* -------------------------------------------------------------------------- *)

let X0_FULL_QEXPAND_CHAR = prove
 (`!(k:A ring) n l.
        field k /\ prime l /\ ring_char k = l
        ==> ring_monomorphism
             (x0_function_field_full k n,x0_function_field_full k n)
             (laurent_qexpand k l) /\
            (!c. c IN ring_carrier k
                 ==> laurent_qexpand k l (laurent_const k c) =
                     laurent_const k c) /\
            (!d. ~(d = 0) /\ d divides n
                 ==> laurent_qexpand k l (laurent_qexpand k d (modular_jq k)) =
                     ring_pow (laurent_field k)
                      (laurent_qexpand k d (modular_jq k)) l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0)
        ==> laurent_qexpand (k:A ring) l
             (laurent_qexpand k d (modular_jq k)) =
            ring_pow (laurent_field k)
             (laurent_qexpand k d (modular_jq k)) l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`; `d:num`; `modular_jq(k:A ring)`]
      LAURENT_QEXPAND_QEXPAND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JQ];
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC MODULAR_JQN_MUL_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field k,laurent_field k)
                      (laurent_qexpand (k:A ring) l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_FIELD] THEN
    ASM_MESON_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_MONOMORPHISM_BETWEEN_SUBRINGS THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `S = IMAGE (laurent_const k) (ring_carrier k) UNION
        {x | ?d. ~(d = 0) /\ d divides n /\
                 x = laurent_qexpand (k:A ring) d (modular_jq k)}` THEN
  SUBGOAL_THEN `(S:(((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET
                ring_carrier(x0_function_field_full (k:A ring) n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[X0_FULL_FIELD_EXTENSION; field_extension;
                    RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[X0_FULL_QEXPAND_MODULAR_JQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:(((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET
                ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS; SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `x0_function_field_full (k:A ring) n =
                subfield_generated (laurent_field k) S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[x0_function_field_full]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                 `laurent_qexpand (k:A ring) l`;
                 `S:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `x0_function_field_full (k:A ring) n =
                 subfield_generated (laurent_field k) S` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "S" THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
    ASM_SMT_TAC[X0_FULL_FIELD_EXTENSION; field_extension;
                  RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_SIMP_TAC[X0_FULL_QEXPAND_MODULAR_JQ] THEN
    ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF]]);;

(* -------------------------------------------------------------------------- *)
(* X0_FULL_QEXPAND_IMAGE_POW: general: over a perfect field of characteristic *)
(* ell the image of f(q) -> f(q^ell) on the full modular function field is    *)
(* the image of the ell-th power map.                                         *)
(* -------------------------------------------------------------------------- *)

let X0_FULL_QEXPAND_IMAGE_POW = prove
 (`!(k:A ring) n l.
        perfect_field k /\ prime l /\ ring_char k = l
        ==> IMAGE (laurent_qexpand k l)
                  (ring_carrier(x0_function_field_full k n)) =
            IMAGE (\x. ring_pow (x0_function_field_full k n) x l)
                  (ring_carrier(x0_function_field_full k n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (x0_function_field_full (k:A ring) n) =
                ring_pow (laurent_field k)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[SYM th]) THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`] X0_FULL_QEXPAND_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `lc = {x | ?d. ~(d = 0) /\ d divides n /\
                  x = laurent_qexpand (k:A ring) d (modular_jq k)}` THEN
  SUBGOAL_THEN
   `x0_function_field_full (k:A ring) n =
    subfield_generated (laurent_field k)
     (IMAGE (laurent_const k) (ring_carrier k) UNION IMAGE I lc)`
  SUBST1_TAC THENL
   [EXPAND_TAC "lc" THEN REWRITE_TAC[x0_function_field_full; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION IMAGE I lc SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "lc" THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM; I_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[LAURENT_CONST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `d:num`]
      X0_FULL_QEXPAND_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(subfield_generated (laurent_field (k:A ring))
     (IMAGE (laurent_const k) (ring_carrier k) UNION IMAGE I lc))`
  ASSUME_TAC THENL
   [EXPAND_TAC "lc" THEN REWRITE_TAC[IMAGE_I; GSYM x0_function_field_full] THEN
    ASM_SIMP_TAC[X0_FULL_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field k,laurent_field k)
                      (laurent_qexpand (k:A ring) l) /\
    ring_monomorphism (laurent_field k,laurent_field k)
                      (\x. ring_pow (laurent_field k) x l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_FIELD] THEN
      ASM_MESON_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      SUBGOAL_THEN `ring_char(laurent_field(k:A ring)) = l` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_char(k:A ring) = l` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
        EXISTS_TAC `laurent_const(k:A ring)` THEN
        MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[LAURENT_CONST] THEN
        ASM_MESON_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING];
        ALL_TAC] THEN
      MP_TAC(ISPEC `laurent_field(k:A ring)` RING_MONOMORPHISM_FROBENIUS) THEN
      ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = rand(rand(rand(lhand w))) in
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                   `laurent_qexpand (k:A ring) l`; s]
       SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                   `\x. ring_pow (laurent_field(k:A ring)) x l`; s]
       SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IMAGE_GENERATORS_TWIST_EQ THEN
  EXISTS_TAC `\c. ring_pow (k:A ring) c l` THEN
  EXISTS_TAC `\x. ring_pow (laurent_field(k:A ring)) x l` THEN
  REWRITE_TAC[I_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_const(k:A ring)`] RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[LAURENT_CONST];
    MP_TAC(ISPEC `k:A ring` PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_automorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    SIMP_TAC[ring_epimorphism];
    EXPAND_TAC "lc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* X0_FULL_ALGEBRAIC_OVER_JQ_GEN: general: for any field k each j(q^d), d     *)
(* dividing M, is algebraic over k(j) in the full modular function field.     *)
(* Copy of the local let imfe_fullalg of FLT/modcurve_x0degree.ml,           *)
(* promoted to a top-level theorem.                                          *)
(* -------------------------------------------------------------------------- *)

let X0_FULL_ALGEBRAIC_OVER_JQ_GEN = prove
 (`!(k:A ring) M d.
        field k /\ ~(M = 0) /\ ~(d = 0) /\ d divides M
        ==> algebraic_over (subfield_generated (x0_function_field_full (k:A
            ring) M)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          x0_function_field_full (k:A ring) M) I (laurent_qexpand (k:A ring) d
          (modular_jq k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN ASM_REWRITE_TAC[]
      THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `d:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; LAURENT_ZPOLY2] THEN DISCH_TAC THEN
  SUBGOAL_THEN `laurent_qexpand (k:A ring) d (modular_jq k) IN
      ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi d <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `0` (ASSUME `!b. (c:num->num->int) (dedekind_psi d) b =
                                 (if b = 0 then &1 else &0)`)) THEN
    MP_TAC(SPECL [`dedekind_psi d`; `0`] (ASSUME
      `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0`)) THEN
    REWRITE_TAC[ASSUME `m < dedekind_psi d`] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `field(x0_function_field_full (k:A ring) M)` ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {x | ?e. ~(e = 0) /\ e divides M /\ x = laurent_qexpand (k:A ring) e
        (modular_jq k)}
    SUBSET ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k))
       SUBSET ring_carrier(x0_function_field_full (k:A ring) M) /\
       laurent_qexpand (k:A ring) d (modular_jq k) IN
       ring_carrier(x0_function_field_full (k:A ring) M)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INSERT_SUBSET] THEN
    REWRITE_TAC[x0_function_field_full; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[LAURENT_QEXPAND_1; DIVIDES_1; ARITH_RULE `~(1 = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ring_sum (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
        (laurent_const k (ring_of_int k ((c:num->num->int) i b)))
        (ring_pow (laurent_field k) (modular_jq k) b)) IN
            ring_carrier(subfield_generated (x0_function_field_full (k:A ring)
            M)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))`
          ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `(modular_jq (k:A ring) INSERT IMAGE
       (laurent_const k) (ring_carrier k)) SUBSET
       ring_carrier(x0_function_field_full (k:A ring) M)` THEN
    REWRITE_TAC[x0_function_field_full] THEN DISCH_TAC THEN
    MATCH_MP_TAC X0F_KSUM2 THEN X_GEN_TAC `b:num` THEN BETA_TAC THEN
    MATCH_MP_TAC X0F_KMUL2 THEN CONJ_TAC THEN TRY(MATCH_MP_TAC X0F_KPOW2) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sum (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
        (laurent_const k (ring_of_int k ((c:num->num->int) (dedekind_psi d) b)
            ))
        (ring_pow (laurent_field k) (modular_jq k) b)) =
            ring_0(subfield_generated (x0_function_field_full (k:A ring) M)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))))`
          ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi d`]
      X0_QEXPAND_UNIT_COEF_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC(x0_function_field_full :: x0f_sgops_thl) THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (x0_function_field_full (k:A ring) M) (0..dedekind_psi d)
     (\i. ring_mul (x0_function_field_full (k:A ring) M) (ring_sum
         (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
        (laurent_const k (ring_of_int k ((c:num->num->int) i b)))
        (ring_pow (laurent_field k) (modular_jq k) b))) (ring_pow
            (x0_function_field_full (k:A ring) M) (laurent_qexpand (k:A ring)
            d (modular_jq k)) i)) = ring_0 (x0_function_field_full (k:A ring)
            M)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi d`]
      X0_QEXPAND_UNIT_COEF_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `!i. ring_sum (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
        (laurent_const k (ring_of_int k ((c:num->num->int) i b)))
        (ring_pow (laurent_field k) (modular_jq k) b)) IN
            ring_carrier(subfield_generated (x0_function_field_full (k:A ring)
            M)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))` THEN
    UNDISCH_TAC `laurent_qexpand (k:A ring) d (modular_jq k) IN
        ring_carrier(x0_function_field_full (k:A ring) M)` THEN
    REWRITE_TAC(x0_function_field_full :: RING_POW_SUBFIELD_GENERATED ::
      x0f_sgops_thl) THEN
    REPEAT DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUBFIELD_GENERATED o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN
      MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP X0F_DOWN o SPEC `i:num`);
        MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (laurent_field (k:A ring)) (0..m)
      (\i. ring_mul (laurent_field (k:A ring)) (ring_sum (laurent_field (k:A
          ring)) (0..m)
       (\b. ring_mul (laurent_field k)
        (laurent_const k (ring_of_int k ((c:num->num->int) i b)))
        (ring_pow (laurent_field k) (modular_jq k) b))) (ring_pow
            (laurent_field (k:A ring)) (laurent_qexpand (k:A ring) d
            (modular_jq k)) i))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `dedekind_psi d < a` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC X0F_ALG_CRIT0 THEN
  MAP_EVERY EXISTS_TAC [`\i:num. ring_sum (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
        (laurent_const k (ring_of_int k ((c:num->num->int) i b)))
        (ring_pow (laurent_field k) (modular_jq k) b))`; `dedekind_psi d`]
            THEN
  BETA_TAC THEN REWRITE_TAC[I_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[X0F_HOM]);;

(* -------------------------------------------------------------------------- *)
(* X0_FULL_FINITE_OVER_JQ_GEN: general: for any field k and M nonzero the     *)
(* full modular function field is a finite extension of k(j). Copy of the    *)
(* local let imfe_fullfin of FLT/modcurve_x0degree.ml, promoted to a         *)
(* top-level theorem.                                                        *)
(* -------------------------------------------------------------------------- *)

let X0_FULL_FINITE_OVER_JQ_GEN = prove
 (`!(k:A ring) M.
        field k /\ ~(M = 0)
        ==> finite_extension
             (subfield_generated (x0_function_field_full (k:A ring) M)
               (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
              x0_function_field_full (k:A ring) M) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(x0_function_field_full (k:A ring) M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[x0_function_field_full; FIELD_SUBFIELD_GENERATED;
       LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {x | ?d. ~(d = 0) /\ d divides M /\
             x = laurent_qexpand (k:A ring) d (modular_jq k)}
    SUBSET ring_carrier(x0_function_field_full (k:A ring) M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `M:num`] MC_X0_FULL_GENS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {x | ?d. ~(d = 0) /\ d divides M /\
                x = laurent_qexpand (k:A ring) d (modular_jq k)}`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_ACCEPT_TAC(SET_RULE
     `!(s:B->bool) t u. s INTER t SUBSET u ==> t SUBSET s ==> t SUBSET u`);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)
    SUBSET ring_carrier(x0_function_field_full (k:A ring) M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "SUBSET" o concl)) THEN
    REWRITE_TAC[INSERT_SUBSET; UNION_SUBSET] THEN SIMP_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `modular_jq (k:A ring)` o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; DIVIDES_1; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `kj = subfield_generated (x0_function_field_full (k:A ring) M)
          (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `finite_extension(kj,subring_generated (x0_function_field_full (k:A ring)
       M)
      (IMAGE I (ring_carrier kj) UNION
       IMAGE (\d. laurent_qexpand (k:A ring) d (modular_jq k))
             {d | ~(d = 0) /\ d divides M})) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "kj" THEN
         ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d:num | d divides M}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `M:num`; `d:num`]
        X0_FULL_ALGEBRAIC_OVER_JQ_GEN) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (x0_function_field_full (k:A ring) M)
      (IMAGE I (ring_carrier kj) UNION
       IMAGE (\d. laurent_qexpand (k:A ring) d (modular_jq k))
             {d | ~(d = 0) /\ d divides M}) =
    x0_function_field_full (k:A ring) M`
  (fun th -> SUBST1_TAC(SYM th) THEN ASM_REWRITE_TAC[]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_extension]) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`;
    `IMAGE I (ring_carrier kj) UNION
     IMAGE (\d. laurent_qexpand (k:A ring) d (modular_jq k))
           {d | ~(d = 0) /\ d divides M}`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {x | ?d. ~(d = 0) /\ d divides M /\
              x = laurent_qexpand (k:A ring) d (modular_jq k)}`]
    IMFR_GEN_EQ) THEN
  REWRITE_TAC[GSYM x0_function_field_full] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | ?d. ~(d = 0) /\ d divides M /\
             x = laurent_qexpand (k:A ring) d (modular_jq k)} =
    IMAGE (\d. laurent_qexpand (k:A ring) d (modular_jq k))
          {d | ~(d = 0) /\ d divides M}`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_I] THEN
  MATCH_MP_TAC(SET_RULE
   `!(cx:B->bool) ck c b j.
      cx INTER (j INSERT c) SUBSET ck /\ ck SUBSET cx /\
      j INSERT c SUBSET cx /\ c UNION b SUBSET cx
      ==> c UNION b SUBSET ck UNION b /\ ck UNION b SUBSET cx`) THEN
  EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`x0_function_field_full (k:A ring) M`;
    `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`]
    SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  MP_TAC(ISPECL [`x0_function_field_full (k:A ring) M`;
    `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* Over a perfect field k the full modular function field of level N (N      *)
(* nonzero) is a curve over k.                                               *)
(* -------------------------------------------------------------------------- *)

let X0_FULL_CURVE_OVER_PERFECT = prove
 (`!(k:A ring) n.
        perfect_field k /\ ~(n = 0)
        ==> curve_over (k,x0_function_field_full k n) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `modular_jq (k:A ring)` THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_JQ_TRANSCENDENTAL;
               X0_FULL_FINITE_OVER_JQ_GEN]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE: general: for a curve over an          *)
(* algebraically closed field and an algebraic ring endomorphism fr fixing    *)
(* the constants with the q-th powers as image, restriction along fr is a     *)
(* bijection of places with inertia degree 1.                                 *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE = prove
 (`!k' l' (h':C->D) fr q.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        algebraic_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l')
        ==> ((!x. x IN ring_carrier l'
                  ==> ?y. y IN ring_carrier l' /\ fr y = ring_pow l' x q) /\
             (!y. y IN ring_carrier l'
                  ==> ?x. x IN ring_carrier l' /\ fr y = ring_pow l' x q)) /\
            BIJ (\u. {y | y IN ring_carrier l' /\ fr y IN u})
                {w | curve_place (k',l') h' w} {w | curve_place (k',l') h' w}
                    /\
            (!w. curve_place (k',l') h' w
                 ==> residue_degree
                      (subring_generated l'
                        {y | y IN ring_carrier l' /\ fr y IN w},
                       subring_generated l' w)
                      fr {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
                     1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (l':D ring) /\
    ring_homomorphism (k',l') (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier l'
         ==> ?y. y IN ring_carrier l' /\ (fr:D->D) y = ring_pow l' x q) /\
    (!y. y IN ring_carrier l'
         ==> ?x. x IN ring_carrier l' /\ (fr:D->D) y = ring_pow l' x q)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`fr:D->D`; `\x. ring_pow l' (x:D) q`;
                   `ring_carrier l':D->bool`] IMAGE_EQ_IMP_VALUES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':D ring`; `fr:D->D`; `q:num`] RING_ROOT_TWIST_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:D->D` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rtu")))) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier l') /\
    (!z. z IN ring_carrier l' ==> (fr:D->D) z IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k'
        ==> (rt:D->D) ((h':C->D) c) = h' (ring_pow k' c q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow k' (c:C) q IN ring_carrier k'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    USE_THEN "rtu" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l' ==> (rt:D->D) (fr z) = ring_pow l' z q`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:D` THEN DISCH_TAC THEN
    USE_THEN "rtu" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism (l',l') (fr:D->D)`)];
    ALL_TAC] THEN
  REMOVE_THEN "rtu" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!u. curve_place (k',l') (h':C->D) u ==> u SUBSET ring_carrier l') /\
    (!u c. curve_place (k',l') (h':C->D) u /\ c IN ring_carrier k'
           ==> h' c IN u)`
  STRIP_ASSUME_TAC THENL
   [SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (k',l') (h':C->D) u
        ==> curve_place (k',l') h'
             {y | y IN ring_carrier l' /\ (fr:D->D) y IN u}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_RESTRICT_ALONG_ALGEBRAIC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`u1:D->bool`; `u2:D->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "eq" o REWRITE_RULE[EXTENSION; IN_ELIM_THM]))) THEN
      MATCH_MP_TAC(SET_RULE
       `!s s' t:D->bool. s SUBSET t /\ s' SUBSET t /\
                         (!x. x IN t ==> (x IN s <=> x IN s'))
                         ==> s = s'`) THEN
      EXISTS_TAC `ring_carrier (l':D ring)` THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `x:D` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `u1:D->bool`;
                     `x:D`; `q:num`] CURVE_PLACE_POW_IN) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `u2:D->bool`;
                     `x:D`; `q:num`] CURVE_PLACE_POW_IN) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) THEN
      REMOVE_THEN "eq" (MP_TAC o SPEC `(rt:D->D) x`) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier l' /\ (rt:D->D) x IN v}` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                       `rt:D->D`; `v:D->bool`] CURVE_PLACE_RESTRICT) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CURVE_PLACE_BASE THEN EXISTS_TAC `h':C->D` THEN
        ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `c:C` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_POW];
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:D` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_CASES_TAC `(z:D) IN ring_carrier l'` THENL
         [ASM_SIMP_TAC[] THEN
          MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `v:D->bool`;
                         `z:D`; `q:num`] CURVE_PLACE_POW_IN) THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]]]];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k',l') ((fr:D->D) o (h':C->D)) = curve_place (k',l') h' /\
    curve_place_degree (k',l') (fr o h') = curve_place_degree (k',l') h'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fr:D->D`; `{y | y IN ring_carrier l' /\ (fr:D->D) y IN w}`;
                 `w:D->bool`] CURVE_INERTIA_DEGREE_RATIONAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[curve_over]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_RAMIFICATION: general: in the same setting the   *)
(* ramification index of fr at every place is q.                              *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_RAMIFICATION = prove
 (`!k' l' (h':C->D) fr q w.
        field_extension (k',l') h' /\ field_extension (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\ ~(q = 0) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l') /\
        curve_place (k',l') h' w /\
        curve_place (k',l') h' {y | y IN ring_carrier l' /\ fr y IN w}
        ==> ramification_index
             (subring_generated l' {y | y IN ring_carrier l' /\ fr y IN w},
              subring_generated l' w)
             fr {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
            q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l' /\ (fr:D->D) y IN w}` THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated l' v,subring_generated (l':D ring) w)
         (fr:D->D)
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  SUBGOAL_THEN `curve_place (k',l') ((fr:D->D) o (h':C->D)) w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l'
        ==> curve_ord l' w ((fr:D->D) x) = &e * curve_ord l' v x`
  (LABEL_TAC "ordr") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "e" THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                   `fr:D->D`; `v:D->bool`; `w:D->bool`; `x:D`]
      CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "v" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fr:D->D`; `\x. ring_pow l' (x:D) q`;
                 `ring_carrier l':D->bool`] IMAGE_EQ_IMP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:D. x IN ring_carrier l' ==> fr x IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `v:D->bool`]
    CURVE_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = curve_uniformizer (l':D ring) w` THEN
  ABBREV_TAC `t = curve_uniformizer (l':D ring) v` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?x. x IN ring_carrier l' /\
                    (fr:D->D) t = ring_pow l' x q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?y. y IN ring_carrier l' /\
                    (fr:D->D) y = ring_pow l' u q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&e:int = &q * curve_ord (l':D ring) w x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `x:D`; `q:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(fr:D->D) t = ring_pow l' x q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ordr" (MP_TAC o SPEC `t:D`) THEN ASM_SIMP_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `&e:int * curve_ord (l':D ring) v y = &q` ASSUME_TAC THENL
   [USE_THEN "ordr" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(y:D) IN ring_carrier l'`))) THEN
    UNDISCH_TAC `(fr:D->D) y = ring_pow l' u q` THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `u:D`; `q:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`&e:int`; `&q:int`] INT_DIVIDES_ANTISYM) THEN
  MATCH_MP_TAC(TAUT `p /\ (r ==> s) ==> (p <=> r) ==> s`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[int_divides] THEN CONJ_TAC THENL
     [EXISTS_TAC `curve_ord (l':D ring) v y` THEN ASM_SMT_TAC[INT_MUL_SYM];
      EXISTS_TAC `curve_ord (l':D ring) w x` THEN ASM_REWRITE_TAC[]];
    UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    INT_ARITH_TAC]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY: general: the pushforward      *)
(* along fr of a divisor d is a divisor whose coefficient at the restriction  *)
(* of a place w is the coefficient of d at w.                                 *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY = prove
 (`!k' l' (h':C->D) fr q d.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        algebraic_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l') /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k',l') h' w})
        ==> curve_divisor_pushforward (l',l') fr d IN
            group_carrier
             (free_abelian_group {w | curve_place (k',l') h' w}) /\
            (!w. curve_place (k',l') h' w
                 ==> dest_frag (curve_divisor_pushforward (l',l') fr d)
                      {y | y IN ring_carrier l' /\ fr y IN w} =
                     dest_frag d w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rd"))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "inj")) (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d ==> curve_place (k',l') (h':C->D) w`
  (LABEL_TAC "sup") THENL
   [UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group {w | curve_place (k',l') (h':C->D) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fr:D->D`;
                   `d:(D->bool)frag`] CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `v:D->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `isum (frag_support d)
         (\u:D->bool. if u = w then dest_frag d w else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:D->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_place (k',l') (h':C->D) u` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `u:D->bool = w` THENL
     [UNDISCH_TAC `u:D->bool = w` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "rd" (MP_TAC o SPEC `w:D->bool`) THEN
      ASM_SIMP_TAC[INT_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~({y | y IN ring_carrier l' /\ (fr:D->D) y IN u} =
        {y | y IN ring_carrier l' /\ fr y IN w})`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
    REWRITE_TAC[ISUM_DELTA; frag_support; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_APPLY: general: for fr finite, the      *)
(* pullback of a divisor d has coefficient q times the coefficient of d at    *)
(* the restriction of w at every place w.                                     *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_APPLY = prove
 (`!k' l' (h':C->D) fr q d.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        finite_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l')
        ==> curve_divisor_pullback (k',l',l') h' fr d IN
            group_carrier
             (free_abelian_group {w | curve_place (k',l') h' w}) /\
            (!w. curve_place (k',l') h' w
                 ==> dest_frag (curve_divisor_pullback (k',l',l') h' fr d) w =
                     (&q:int) * dest_frag d {y | y IN ring_carrier l' /\ fr y
                       IN w})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension (l',l') (fr:D->D) /\ field_extension (l',l') fr`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (K ALL_TAC)) (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `curve_place (k',l') ((fr:D->D) o (h':C->D)) = curve_place (k',l') h'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fr:D->D`; `d:(D->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`;
                 `w:D->bool`] CURVE_FROBENIUS_TYPE_ENDO_RAMIFICATION) THEN
  ASM_SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_PUSHFORWARD: general: on divisors       *)
(* pullback after pushforward and pushforward after pullback are              *)
(* multiplication by q, and the pushforward is a bijection.                   *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_PUSHFORWARD = prove
 (`!k' l' (h':C->D) fr q.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        finite_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l')
        ==> (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k',l') h' w})
                 ==> curve_divisor_pullback (k',l',l') h' fr
                      (curve_divisor_pushforward (l',l') fr d) =
                     frag_cmul (&q:int) d /\
                     curve_divisor_pushforward (l',l') fr
                      (curve_divisor_pullback (k',l',l') h' fr d) =
                     frag_cmul (&q:int) d) /\
            BIJ (curve_divisor_pushforward (l',l') fr)
                (group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}))
                (group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension (l',l') (fr:D->D) /\ field_extension (l',l') fr`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rd"))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "inj"))
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "srj"))) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "pb") THEN DISCH_THEN(LABEL_TAC "pa") THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
        ==> !w. ~curve_place (k',l') h' w ==> dest_frag d w = &0`
  (LABEL_TAC "z") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:(D->bool)frag` THEN DISCH_TAC THEN
    USE_THEN "pa" (MP_TAC o SPEC `d:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pb" (MP_TAC o SPEC `d:(D->bool)frag`) THEN STRIP_TAC THEN
    USE_THEN "pb"
     (MP_TAC o SPEC `curve_divisor_pushforward (l',l') (fr:D->D) d`) THEN
    STRIP_TAC THEN
    USE_THEN "pa"
     (MP_TAC o SPEC `curve_divisor_pullback (k',l',l') (h':C->D) fr d`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_CMUL] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:D->bool` THEN
      ASM_CASES_TAC `curve_place (k',l') (h':C->D) w` THEN
      ASM_SIMP_TAC[INT_MUL_RZERO];
      X_GEN_TAC `v:D->bool` THEN
      ASM_CASES_TAC `curve_place (k',l') (h':C->D) v` THEN
      ASM_SIMP_TAC[INT_MUL_RZERO] THEN
      USE_THEN "srj" (MP_TAC o SPEC `v:D->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(D->bool)frag`; `y:(D->bool)frag`] THEN
    STRIP_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN
    X_GEN_TAC `w:D->bool` THEN
    ASM_CASES_TAC `curve_place (k',l') (h':C->D) w` THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    USE_THEN "pa" (MP_TAC o SPEC `x:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:D->bool` o CONJUNCT2) THEN
    USE_THEN "pa" (MP_TAC o SPEC `y:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:D->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `frag_0:(D->bool)frag` THEN
    REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; CURVE_DIVISOR_PUSHFORWARD_LINEAR];
    X_GEN_TAC `a:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "srj" (MP_TAC o SPEC `a:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    EXISTS_TAC `frag_of(u:D->bool)` THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_OF] THEN
    USE_THEN "rd" (MP_TAC o SPEC `u:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRAG_EQ; DEST_FRAG_CMUL; INT_MUL_LID; ETA_AX];
    MAP_EVERY X_GEN_TAC [`c1:(D->bool)frag`; `c2:(D->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `d1:(D->bool)frag` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `d2:(D->bool)frag` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `frag_sub (d1:(D->bool)frag) d2` THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
    MP_TAC(ISPECL [`d1:(D->bool)frag`; `d2:(D->bool)frag`]
      FRAG_SUPPORT_SUB) THEN
    ASM SET_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL: general: the pushforward  *)
(* of a divisor is principal exactly when the divisor is principal (the       *)
(* divisor of y with fr y = x^q is the pushforward of the divisor of x).      *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL = prove
 (`!k' l' (h':C->D) fr q d.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        finite_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l') /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k',l') h' w})
        ==> (curve_divisor_pushforward (l',l') fr d IN
             curve_principal_divisors (k',l') h' <=>
             d IN curve_principal_divisors (k',l') h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension (l',l') (fr:D->D) /\ field_extension (l',l') fr`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier l'
         ==> ((fr:D->D) y = ring_0 l' <=> y = ring_0 l')) /\
    (!x. x IN ring_carrier l'
         ==> (ring_pow l' (x:D) q = ring_0 l' <=> x = ring_0 l'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      MP_TAC(ISPECL [`l':D ring`; `x:D`; `q:num`]
        INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; field_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "v1") (LABEL_TAC "v2"))
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (K ALL_TAC))
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "srj"))) THEN
  SUBGOAL_THEN
   `curve_place (k',l') ((fr:D->D) o (h':C->D)) = curve_place (k',l') h'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w x y. curve_place (k',l') (h':C->D) w /\ x IN ring_carrier l' /\
            y IN ring_carrier l' /\ (fr:D->D) y = ring_pow l' x q
            ==> curve_ord l' {z | z IN ring_carrier l' /\ fr z IN w} y =
                curve_ord l' w x`
  (LABEL_TAC "ordt") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                   `fr:D->D`; `{z | z IN ring_carrier l' /\ (fr:D->D) z IN w}`;
                   `w:D->bool`; `y:D`] CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`;
                   `w:D->bool`] CURVE_FROBENIUS_TYPE_ENDO_RAMIFICATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `x:D`; `q:num`] CURVE_ORD_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC
     `curve_ord l' w ((fr:D->D) y) =
      &(ramification_index
         (subring_generated l' {z | z IN ring_carrier l' /\ fr z IN w},
          subring_generated l' w) fr
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
      curve_ord l' {z | z IN ring_carrier l' /\ fr z IN w} y` THEN
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`;
                 `d:(D->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pd")) THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    USE_THEN "v2" (MP_TAC o SPEC `y:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:D` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    USE_THEN "pd" (MP_TAC o SPEC `w:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
     `curve_ord l' {z | z IN ring_carrier l' /\ (fr:D->D) z IN w} y` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "ordt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC) THEN
    USE_THEN "v1" (MP_TAC o SPEC `x:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
    USE_THEN "srj" (MP_TAC o SPEC `v:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    USE_THEN "pd" (MP_TAC o SPEC `u:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS `curve_ord l' u (x:D)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "ordt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_INPUTS: general: for a function field over an    *)
(* algebraically closed field of characteristic p and fr with the p^r-th      *)
(* powers as image, fr is finite of degree p^r and the fundamental identity   *)
(* holds at every place.                                                      *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_INPUTS = prove
 (`!k' l' (h':C->D) fr p r t.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        prime p /\ ring_char k' = p /\
        transcendental_over (k',l') h' t /\
        finite_extension
         (subfield_generated l' (t INSERT IMAGE h' (ring_carrier k')),l') I /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x (p EXP r)) (ring_carrier l')
        ==> finite_extension (l',l') fr /\
            extension_degree (l',l') fr = p EXP r /\
            (!v. curve_place (k',l') h' v
                 ==> nsum {w | curve_place (k',l') h' w /\
                               !x. x IN ring_carrier l'
                                   ==> (fr x IN w <=> x IN v)}
                          (\w. ramification_index
                                (subring_generated l' v,
                                 subring_generated l' w) fr
                                {y | y IN w /\
                                     (y = ring_0 l' \/
                                      ~(ring_inv l' y IN w))} *
                               curve_place_degree (k',l') h' w) =
                     extension_degree (l',l') fr *
                     curve_place_degree (k',l') h' v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l':D ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `p:num`; `t:D`;
                 `r:num`] FUNCTION_FIELD_FROBENIUS_POW_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; STRIP_TAC] THEN
  SUBGOAL_THEN `field_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fr:D->D`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (l':D ring)`) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (l',l') (fr:D->D)`)] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree (l',l') (fr:D->D) = p EXP r`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `extension_degree (l',l') (\y. ring_pow l' (y:D) (p EXP r))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP r = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fr:D->D`; `l':D ring`; `l':D ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (l',l') (\x. ring_pow l' (x:D) (p EXP r))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                 `p EXP r`] CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "inj"))
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "srj"))) THEN
  USE_THEN "srj" (MP_TAC o SPEC `v:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:D->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `{w | curve_place (k',l') (h':C->D) w /\
         !x. x IN ring_carrier l'
             ==> ((fr:D->D) x IN w <=>
                  x IN {y | y IN ring_carrier l' /\ fr y IN w0})} = {w0}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `w:D->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[NSUM_SING] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `p EXP r`;
                 `w0:D->bool`] CURVE_FROBENIUS_TYPE_ENDO_RAMIFICATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> curve_place_degree (k',l') h' w = 1`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
  ASM_SMT_TAC[curve_over]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_PIC0_POW_COSET: general: the n-th power of the Pic0 class of a       *)
(* degree-zero divisor d is the class of n d.                                 *)
(* -------------------------------------------------------------------------- *)

let CURVE_PIC0_POW_COSET = prove
 (`!k l (h:A->B) d n.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d) n =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0})
              (frag_cmul (&n:int) d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
  REWRITE_TAC[GSYM(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
   RIGHT_COSET_SUBGROUP_GENERATED)] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PIC0_MAPS: general: under the fundamental        *)
(* identity the pushforward and pullback along fr induce endomorphisms of     *)
(* Pic0 acting on classes of degree-zero divisors.                            *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PIC0_MAPS = prove
 (`!k' l' (h':C->D) fr q.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        finite_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l') /\
        (!v. curve_place (k',l') h' v
             ==> nsum {w | curve_place (k',l') h' w /\
                           !x. x IN ring_carrier l'
                               ==> (fr x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l' v,
                             subring_generated l' w) fr
                            {y | y IN w /\
                                 (y = ring_0 l' \/
                                  ~(ring_inv l' y IN w))} *
                           curve_place_degree (k',l') h' w) =
                 extension_degree (l',l') fr *
                 curve_place_degree (k',l') h' v)
        ==> group_homomorphism
             (curve_pic0 (k',l') h',curve_pic0 (k',l') h')
             (\c. right_coset (free_abelian_group {w | curve_place (k',l') h'
               w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pushforward (l',l') fr (@d. d IN c))) /\
            group_homomorphism
             (curve_pic0 (k',l') h',curve_pic0 (k',l') h')
             (\c. right_coset (free_abelian_group {w | curve_place (k',l') h'
               w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pullback (k',l',l') h' fr (@d. d IN c))) /\
            (!d. d IN group_carrier (free_abelian_group {w | curve_place
              (k',l') h' w}) /\
                 curve_divisor_degree (k',l') h' d = &0
                 ==> (\c. right_coset (free_abelian_group {w | curve_place
                   (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pushforward (l',l') fr (@d. d IN c)))
                      (right_coset (free_abelian_group {w | curve_place (k',l')
                        h' w})
                        (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                     right_coset (free_abelian_group {w | curve_place (k',l')
                       h' w})
                      (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                      (curve_divisor_pushforward (l',l') fr d) /\
                     (\c. right_coset (free_abelian_group {w | curve_place
                       (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pullback (k',l',l') h' fr (@d. d IN c)))
                      (right_coset (free_abelian_group {w | curve_place (k',l')
                        h' w})
                        (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                     right_coset (free_abelian_group {w | curve_place (k',l')
                       h' w})
                      (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                      (curve_divisor_pullback (k',l',l') h' fr d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension (l',l') (fr:D->D) /\ field_extension (l',l') fr`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                 `h':C->D`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_pic0 (k',l') ((fr:D->D) o (h':C->D)) = curve_pic0 (k',l') h'`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[curve_pic0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fr:D->D`] CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:(D->bool)frag` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                   `q:num`; `d:(D->bool)frag`]
      CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `d IN curve_principal_divisors (k',l') (h':C->D)` THEN
      REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fr:D->D`] CURVE_PIC0_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ASM_SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PIC0: general: on Pic0 the induced pullback      *)
(* after pushforward and pushforward after pullback are the q-th power, and   *)
(* the induced pushforward is a bijection.                                    *)
(* -------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PIC0 = prove
 (`!k' l' (h':C->D) fr q.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        finite_extension (l',l') fr /\ ~(q = 0) /\
        ring_homomorphism (l',l') (\x. ring_pow l' x q) /\
        IMAGE fr (ring_carrier l') =
        IMAGE (\x. ring_pow l' x q) (ring_carrier l') /\
        (!v. curve_place (k',l') h' v
             ==> nsum {w | curve_place (k',l') h' w /\
                           !x. x IN ring_carrier l'
                               ==> (fr x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l' v,
                             subring_generated l' w) fr
                            {y | y IN w /\
                                 (y = ring_0 l' \/
                                  ~(ring_inv l' y IN w))} *
                           curve_place_degree (k',l') h' w) =
                 extension_degree (l',l') fr *
                 curve_place_degree (k',l') h' v)
        ==> (!c. c IN group_carrier(curve_pic0 (k',l') h')
                 ==> (\c. right_coset (free_abelian_group {w | curve_place
                   (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pullback (k',l',l') h' fr (@d. d IN c)))
                      ((\c. right_coset (free_abelian_group {w | curve_place
                        (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pushforward (l',l') fr (@d. d IN c))) c) =
                     group_pow (curve_pic0 (k',l') h') c q /\
                     (\c. right_coset (free_abelian_group {w | curve_place
                       (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pushforward (l',l') fr (@d. d IN c)))
                      ((\c. right_coset (free_abelian_group {w | curve_place
                        (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pullback (k',l',l') h' fr (@d. d IN c))) c) =
                     group_pow (curve_pic0 (k',l') h') c q) /\
            BIJ (\c. right_coset (free_abelian_group {w | curve_place (k',l')
              h' w})
                (curve_principal_divisors (k',l') h' INTER
                {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pushforward (l',l') fr (@d. d IN c)))
                (group_carrier(curve_pic0 (k',l') h'))
                  (group_carrier(curve_pic0 (k',l') h'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension (l',l') (fr:D->D) /\ field_extension (l',l') fr`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l':D ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                 `h':C->D`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_PIC0_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hpush")
    (CONJUNCTS_THEN2 (LABEL_TAC "hpull") (LABEL_TAC "cos" o BETA_RULE))) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pp") (LABEL_TAC "bij")) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier (free_abelian_group {w | curve_place (k',l')
     (h':C->D) w})
        ==> curve_divisor_pushforward (l',l') (fr:D->D) d IN
            group_carrier (free_abelian_group {w | curve_place (k',l')
              (h':C->D) w}) /\
            curve_divisor_pullback (k',l',l') h' fr d IN group_carrier
              (free_abelian_group {w | curve_place (k',l') (h':C->D) w}) /\
            curve_divisor_degree (k',l') h'
             (curve_divisor_pushforward (l',l') fr d) =
            curve_divisor_degree (k',l') h' d /\
            curve_divisor_degree (k',l') h'
             (curve_divisor_pullback (k',l',l') h' fr d) =
            &(extension_degree (l',l') fr) *
            curve_divisor_degree (k',l') h' d`
  (LABEL_TAC "fac") THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                     `q:num`; `d:(D->bool)frag`]
        CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                     `q:num`; `d:(D->bool)frag`]
        CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_APPLY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                     `fr:D->D`; `d:(D->bool)frag`]
        CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                     `fr:D->D`; `d:(D->bool)frag`]
        CURVE_DIVISOR_DEGREE_PULLBACK) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(curve_pic0 (k',l') (h':C->D)) <=>
        ?d. d IN group_carrier (free_abelian_group {w | curve_place (k',l')
          (h':C->D) w}) /\
            curve_divisor_degree (k',l') h' d = &0 /\
            c = right_coset (free_abelian_group {w | curve_place (k',l')
              (h':C->D) w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0}) d`
  (LABEL_TAC "rep") THENL
   [ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:(D->bool)frag->bool` THEN
    USE_THEN "rep" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(D->bool)frag`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    USE_THEN "fac" (MP_TAC o SPEC `d:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pp" (MP_TAC o SPEC `d:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    BETA_TAC THEN ASM_SIMP_TAC[CURVE_PIC0_POW_COSET; INT_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hpush" (MP_TAC o REWRITE_RULE[group_homomorphism]) THEN
    SET_TAC[];
    USE_THEN "hpush" (fun th ->
      MP_TAC(ISPECL [`curve_pic0 (k',l') (h':C->D)`;
                     `curve_pic0 (k',l') (h':C->D)`; rand(concl th)]
        GROUP_MONOMORPHISM_ALT)) THEN
    USE_THEN "hpush" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[group_monomorphism] THEN
                             SMT_TAC[]] THEN
    X_GEN_TAC `c:(D->bool)frag->bool` THEN
    USE_THEN "rep" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `d:(D->bool)frag`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ceq"))))
      MP_TAC) THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fac" (MP_TAC o SPEC `d:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[CURVE_PIC0_EQ_ID] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                   `q:num`; `d:(D->bool)frag`]
      CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `c:(D->bool)frag->bool` THEN
    USE_THEN "rep" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(D->bool)frag`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    USE_THEN "bij" (MP_TAC o REWRITE_RULE[BIJ; SURJ]) THEN
    DISCH_THEN(MP_TAC o SPEC `e:(D->bool)frag` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(D->bool)frag` STRIP_ASSUME_TAC) THEN
    USE_THEN "fac" (MP_TAC o SPEC `d:(D->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC
     `right_coset (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
       (curve_principal_divisors (k',l') h' INTER
        {e | curve_divisor_degree (k',l') h' e = &0}) (d:(D->bool)frag)` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `d:(D->bool)frag` THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* The Jacobian of the full modular function field over k, Pic0 of that      *)
(* field over k.                                                             *)
(* -------------------------------------------------------------------------- *)

let jzero_c = new_definition
 `jzero_c (k:A ring) (n:num) =
        curve_pic0 (k,x0_function_field_full k n) (laurent_const k)`;;

(* -------------------------------------------------------------------------- *)
(* The Pic0 inputs for the q-expansion endomorphism F: f(q) -> f(q^ell):     *)
(* principal divisors, F finite, the fundamental identity along F, and       *)
(* principal divisors pushed forward to principal divisors.                  *)
(* -------------------------------------------------------------------------- *)

let frobenius_inputs_modl = new_definition
 `frobenius_inputs_modl (k:A ring) (n:num) (l:num) <=>
        field_extension (k,x0_function_field_full k n) (laurent_const k) /\
        curve_has_principal_divisors (k,x0_function_field_full k n)
                                     (laurent_const k) /\
        finite_extension
         (x0_function_field_full k n,x0_function_field_full k n)
         (laurent_qexpand k l) /\
        (!v. curve_place (k,x0_function_field_full k n) (laurent_const k) v
             ==> nsum
                  {w | curve_place (k,x0_function_field_full k n)
                                   (laurent_const k) w /\
                       !x. x IN ring_carrier(x0_function_field_full k n)
                           ==> (laurent_qexpand k l x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated (x0_function_field_full k n) v,
                         subring_generated (x0_function_field_full k n) w)
                        (laurent_qexpand k l)
                        {y | y IN w /\
                             (y = ring_0 (x0_function_field_full k n) \/
                              ~(ring_inv (x0_function_field_full k n) y IN
                                w))} *
                       curve_place_degree (k,x0_function_field_full k n)
                        (laurent_const k) w) =
                 extension_degree
                  (x0_function_field_full k n,x0_function_field_full k n)
                  (laurent_qexpand k l) *
                 curve_place_degree (k,x0_function_field_full k n)
                  (laurent_const k) v) /\
        (!d. d IN curve_principal_divisors (k,x0_function_field_full k n)
                   (laurent_const k)
             ==> curve_divisor_pushforward
                  (x0_function_field_full k n,x0_function_field_full k n)
                  (laurent_qexpand k l) d IN
                 curve_principal_divisors (k,x0_function_field_full k n)
                  (laurent_const k))`;;

(* -------------------------------------------------------------------------- *)
(* The pushforward along F on jzero_c (zero when the inputs fail).           *)
(* -------------------------------------------------------------------------- *)

let frobenius_pushforward_modl = new_definition
 `frobenius_pushforward_modl (k:A ring) (n:num) (l:num) =
        if frobenius_inputs_modl k n l
        then (\c. right_coset
                   (free_abelian_group
                     {v | curve_place (k,x0_function_field_full k n)
                                      (laurent_const k) v})
                   (curve_principal_divisors (k,x0_function_field_full k n)
                     (laurent_const k) INTER
                    {e | curve_divisor_degree (k,x0_function_field_full k n)
                          (laurent_const k) e = &0})
                   (curve_divisor_pushforward
                     (x0_function_field_full k n,x0_function_field_full k n)
                     (laurent_qexpand k l) (@d. d IN c)))
        else (\c. group_id(jzero_c k n))`;;

(* -------------------------------------------------------------------------- *)
(* The pullback along F on jzero_c (zero when the inputs fail).              *)
(* -------------------------------------------------------------------------- *)

let frobenius_pullback_modl = new_definition
 `frobenius_pullback_modl (k:A ring) (n:num) (l:num) =
        if frobenius_inputs_modl k n l
        then (\c. right_coset
                   (free_abelian_group
                     {v | curve_place (k,x0_function_field_full k n)
                                      (laurent_const k) v})
                   (curve_principal_divisors (k,x0_function_field_full k n)
                     (laurent_const k) INTER
                    {e | curve_divisor_degree (k,x0_function_field_full k n)
                          (laurent_const k) e = &0})
                   (curve_divisor_pullback
                     (k,x0_function_field_full k n,x0_function_field_full k n)
                     (laurent_const k) (laurent_qexpand k l) (@d. d IN c)))
        else (\c. group_id(jzero_c k n))`;;

(* -------------------------------------------------------------------------- *)
(* The mod-ell Hecke operator F_* + F^* on jzero_c.                          *)
(* -------------------------------------------------------------------------- *)

let hecke_operator_modl = new_definition
 `hecke_operator_modl (k:A ring) (n:num) (l:num) =
        \c. group_mul (jzero_c k n) (frobenius_pushforward_modl k n l c)
                      (frobenius_pullback_modl k n l c)`;;

(* -------------------------------------------------------------------------- *)
(* X0_FULL_QEXPAND_FROBENIUS_TYPE: the hypotheses of the general lemmas above *)
(* for the full modular function field over an algebraically closed field of  *)
(* characteristic ell and F: f(q) -> f(q^ell).                                *)
(* -------------------------------------------------------------------------- *)

let X0_FULL_QEXPAND_FROBENIUS_TYPE = prove
 (`!(k:A ring) n l.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        ~(n = 0)
        ==> field_extension (k,x0_function_field_full k n) (laurent_const k) /\
            curve_over (k,x0_function_field_full k n) (laurent_const k) /\
            ring_homomorphism (x0_function_field_full k
              n,x0_function_field_full k n) (laurent_qexpand k l) /\
            (!c. c IN ring_carrier k
                 ==> laurent_qexpand k l (laurent_const k c) =
                     laurent_const k c) /\
            finite_extension (x0_function_field_full k n,x0_function_field_full
              k n) (laurent_qexpand k l) /\
            extension_degree (x0_function_field_full k n,x0_function_field_full
              k n) (laurent_qexpand k l) = l /\
            ~(l = 0) /\
            ring_homomorphism (x0_function_field_full k
              n,x0_function_field_full k n) (\x. ring_pow
                (x0_function_field_full k n) x l) /\
            IMAGE (laurent_qexpand k l) (ring_carrier(x0_function_field_full k
              n)) =
            IMAGE (\x. ring_pow (x0_function_field_full k n) x l)
              (ring_carrier(x0_function_field_full k n)) /\
            (!v. curve_place (k,x0_function_field_full k n) (laurent_const k) v
                 ==> nsum {w | curve_place (k,x0_function_field_full k n)
                   (laurent_const k) w /\
                               !x. x IN ring_carrier(x0_function_field_full k n)
                                   ==> (laurent_qexpand k l x IN w <=>
                                        x IN v)}
                          (\w. ramification_index
                                (subring_generated (x0_function_field_full k n)
                                  v,
                                 subring_generated (x0_function_field_full k n)
                                   w)
                                (laurent_qexpand k l)
                                {y | y IN w /\
                                     (y = ring_0 (x0_function_field_full k n) \/
                                      ~(ring_inv (x0_function_field_full k n) y
                                        IN w))} *
                               curve_place_degree (k,x0_function_field_full k
                                 n) (laurent_const k)
                                w) =
                     extension_degree (x0_function_field_full k
                       n,x0_function_field_full k n) (laurent_qexpand k l) *
                     curve_place_degree (k,x0_function_field_full k n)
                       (laurent_const k) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring) /\ field k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT; perfect_field];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`] X0_FULL_QEXPAND_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`] X0_FULL_QEXPAND_IMAGE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (k,x0_function_field_full (k:A ring) n)
    (laurent_const (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field (x0_function_field_full (k:A ring) n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_over (k,x0_function_field_full (k:A ring) n)
    (laurent_const (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FULL_CURVE_OVER_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (x0_function_field_full (k:A ring)
    n,x0_function_field_full (k:A ring) n) (laurent_qexpand (k:A ring) l)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field_full (k:A ring) n`;
    `laurent_const (k:A ring)`;
                 `laurent_qexpand (k:A ring) l`; `l:num`; `1`;
                 `modular_jq (k:A ring)`] CURVE_FROBENIUS_TYPE_ENDO_INPUTS) THEN
  ASM_SIMP_TAC[EXP_1; X0_FULL_JQ_TRANSCENDENTAL;
               X0_FULL_FINITE_OVER_JQ_GEN] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ];
    SUBGOAL_THEN `ring_char (x0_function_field_full (k:A ring) n) = l`
      ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE;
                    FIELD_EXTENSION_IMP_MONOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPEC `x0_function_field_full (k:A ring) n`
      RING_MONOMORPHISM_FROBENIUS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

(* -------------------------------------------------------------------------- *)
(* The inputs hold over an algebraically closed field of characteristic ell. *)
(* -------------------------------------------------------------------------- *)

let FROBENIUS_INPUTS_MODL = prove
 (`!(k:A ring) n l.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        ~(n = 0)
        ==> frobenius_inputs_modl k n l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frobenius_inputs_modl] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`]
    X0_FULL_QEXPAND_FROBENIUS_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  X_GEN_TAC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` THEN DISCH_TAC
    THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field_full (k:A ring) n`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) l`;
                 `l:num`; `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `d IN curve_principal_divisors (k,x0_function_field_full (k:A ring) n)
             (laurent_const k)` THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* F^* F_* y = ell y on jzero_c.                                             *)
(* -------------------------------------------------------------------------- *)

let FROBENIUS_PULLBACK_PUSHFORWARD_MODL = prove
 (`!(k:A ring) n l y.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        ~(n = 0) /\ ~(l divides n) /\ y IN group_carrier(jzero_c k n)
        ==> frobenius_pullback_modl k n l
             (frobenius_pushforward_modl k n l y) =
            group_pow (jzero_c k n) y l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `y IN group_carrier(jzero_c (k:A ring) n)` THEN
  ASM_SIMP_TAC[frobenius_pullback_modl; frobenius_pushforward_modl; jzero_c;
               FROBENIUS_INPUTS_MODL] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field_full (k:A ring) n`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) l`;
                 `l:num`] CURVE_FROBENIUS_TYPE_ENDO_PIC0) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`]
    X0_FULL_QEXPAND_FROBENIUS_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:(((((1->num)->A)#((1->num)->A)->bool)->bool)
                               frag)->bool` o CONJUNCT1) THEN
  ASM_SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* F_* is a bijection of jzero_c.                                            *)
(* -------------------------------------------------------------------------- *)

let FROBENIUS_PUSHFORWARD_MODL_BIJECTIVE = prove
 (`!(k:A ring) n l.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        ~(n = 0)
        ==> BIJ (frobenius_pushforward_modl k n l)
                (group_carrier(jzero_c k n)) (group_carrier(jzero_c k n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[frobenius_pushforward_modl; jzero_c; FROBENIUS_INPUTS_MODL] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field_full (k:A ring) n`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) l`;
                 `l:num`] CURVE_FROBENIUS_TYPE_ENDO_PIC0) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`]
    X0_FULL_QEXPAND_FROBENIUS_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* The Eichler-Shimura relation F_* F_* y - T (F_* y) + ell y = 0 on         *)
(* jzero_c.                                                                  *)
(* -------------------------------------------------------------------------- *)

let FROBENIUS_FROBENIUS_SUB_HECKE_OPERATOR_MODL = prove
 (`!(k:A ring) n l y.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        ~(n = 0) /\ ~(l divides n) /\ y IN group_carrier(jzero_c k n)
        ==> group_mul (jzero_c k n)
             (group_div (jzero_c k n)
               (frobenius_pushforward_modl k n l
                 (frobenius_pushforward_modl k n l y))
               (hecke_operator_modl k n l
                 (frobenius_pushforward_modl k n l y)))
             (group_pow (jzero_c k n) y l) =
            group_id (jzero_c k n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (jzero_c (k:A ring) n)` ASSUME_TAC THENL
   [REWRITE_TAC[jzero_c] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    ASM_SMT_TAC[X0_FULL_FIELD_EXTENSION; field_extension; perfect_field;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `l:num`]
    FROBENIUS_PUSHFORWARD_MODL_BIJECTIVE) THEN
  ASM_REWRITE_TAC[BIJ; INJ] THEN
  DISCH_THEN(LABEL_TAC "in" o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[hecke_operator_modl] THEN
  ASM_SIMP_TAC[FROBENIUS_PULLBACK_PUSHFORWARD_MODL] THEN
  SUBGOAL_THEN
   `frobenius_pushforward_modl (k:A ring) n l
     (frobenius_pushforward_modl k n l y) IN group_carrier(jzero_c k n) /\
    group_pow (jzero_c k n) y l IN group_carrier(jzero_c k n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (jzero_c (k:A ring) n)
     (frobenius_pushforward_modl k n l (frobenius_pushforward_modl k n l y))
     (group_pow (jzero_c k n) y l) =
    group_mul (jzero_c k n) (group_pow (jzero_c k n) y l)
     (frobenius_pushforward_modl k n l (frobenius_pushforward_modl k n l y))`
  SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  GROUP_TAC THEN ASM_SIMP_TAC[GROUP_NMUL_EQ_POW; GROUP_POW]);;

the_interface := jzerofrobmodl_saved_interface;;
