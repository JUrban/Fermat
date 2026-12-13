(* ========================================================================= *)
(* The Frobenius pushforward on Pic0 of the q-expansion function fields. For *)
(* an algebraically closed field k of prime characteristic l and a set G of  *)
(* matrices such that qexp_function_field_c k G (FLT/modcurve_x1.ml) is      *)
(* finite over k(t) for a transcendental t, the q-expansion endomorphism     *)
(* laurent_qexpand k l is of Frobenius type, the Pic0 inputs hold and the    *)
(* pushforward on Pic0 sends the class of d to the class of the image of d   *)
(* under the place map qexp_frobenius_place_mod_l k G l. The two new         *)
(* definitions and QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE parallel     *)
(* frobenius_inputs_modl, frobenius_pushforward_modl and                     *)
(* X0_FULL_QEXPAND_FROBENIUS_TYPE of FLT/jzerofrobmodl.ml, which do the      *)
(* same for x0_function_field_full k n. General lemmas:                      *)
(* QEXP_FUNCTION_FIELD_C_QEXPAND_IMAGE_POW and                               *)
(* CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_EQ_MAPDOMAIN.                       *)
(*                                                                           *)
(* Definitions and theorems: qexp_frobenius_inputs_mod_l,                    *)
(* qexp_frobenius_pushforward_mod_l,                                         *)
(* QEXP_FROBENIUS_PUSHFORWARD_MOD_L_MK_EQ_MK_OF_EQ_MAPDOMAIN and             *)
(* QEXP_FROBENIUS_INPUTS_MOD_L_AND_FINRANK_ALONG_OF_TRANSCENDENTAL.          *)
(* ========================================================================= *)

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
needs "100/green.ml";;
needs "Multivariate/transcendentals.ml";;
needs "FLT/jzerofrobmodl.ml";;
needs "FLT/modcurve_qexpfrobplace.ml";;
needs "FLT/modcurve_qexparithfrob.ml";;
needs "FLT/modcurve_x1bar.ml";;
type_invention_error := true;;

let modcurve_qexpfrobpush_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The Pic0 inputs for the q-expansion endomorphism f(q) -> f(q^l) of        *)
(* qexp_function_field_c k G (as frobenius_inputs_modl of                    *)
(* FLT/jzerofrobmodl.ml).                                                    *)
(* ------------------------------------------------------------------------- *)
let qexp_frobenius_inputs_mod_l = new_definition
 `qexp_frobenius_inputs_mod_l (k:A ring) (G:mat2->bool) (l:num) <=>
        field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
        curve_has_principal_divisors (k,qexp_function_field_c k G)
                                     (laurent_const k) /\
        finite_extension
         (qexp_function_field_c k G,qexp_function_field_c k G)
         (laurent_qexpand k l) /\
        (!v. curve_place (k,qexp_function_field_c k G) (laurent_const k) v
             ==> nsum
                  {w | curve_place (k,qexp_function_field_c k G)
                                   (laurent_const k) w /\
                       !x. x IN ring_carrier(qexp_function_field_c k G)
                           ==> (laurent_qexpand k l x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated (qexp_function_field_c k G) v,
                         subring_generated (qexp_function_field_c k G) w)
                        (laurent_qexpand k l)
                        {y | y IN w /\
                             (y = ring_0 (qexp_function_field_c k G) \/
                              ~(ring_inv (qexp_function_field_c k G) y IN
                                w))} *
                       curve_place_degree (k,qexp_function_field_c k G)
                        (laurent_const k) w) =
                 extension_degree
                  (qexp_function_field_c k G,qexp_function_field_c k G)
                  (laurent_qexpand k l) *
                 curve_place_degree (k,qexp_function_field_c k G)
                  (laurent_const k) v) /\
        (!d. d IN curve_principal_divisors (k,qexp_function_field_c k G)
                   (laurent_const k)
             ==> curve_divisor_pushforward
                  (qexp_function_field_c k G,qexp_function_field_c k G)
                  (laurent_qexpand k l) d IN
                 curve_principal_divisors (k,qexp_function_field_c k G)
                  (laurent_const k))`;;

(* ------------------------------------------------------------------------- *)
(* The pushforward on Pic0 (zero when the inputs fail; as                    *)
(* frobenius_pushforward_modl).                                              *)
(* ------------------------------------------------------------------------- *)
let qexp_frobenius_pushforward_mod_l = new_definition
 `qexp_frobenius_pushforward_mod_l (k:A ring) (G:mat2->bool) (l:num) =
        if qexp_frobenius_inputs_mod_l k G l
        then (\c. right_coset
                   (free_abelian_group
                     {v | curve_place (k,qexp_function_field_c k G)
                                      (laurent_const k) v})
                   (curve_principal_divisors (k,qexp_function_field_c k G)
                     (laurent_const k) INTER
                    {e | curve_divisor_degree (k,qexp_function_field_c k G)
                          (laurent_const k) e = &0})
                   (curve_divisor_pushforward
                     (qexp_function_field_c k G,qexp_function_field_c k G)
                     (laurent_qexpand k l) (@d. d IN c)))
        else (\c. group_id(curve_pic0 (k,qexp_function_field_c k G)
                                     (laurent_const k)))`;;

(* ------------------------------------------------------------------------- *)
(* QEXP_FUNCTION_FIELD_C_QEXPAND_IMAGE_POW: over a perfect field of prime    *)
(* characteristic l the image of laurent_qexpand k l on                      *)
(* qexp_function_field_c k G is the set of l-th powers (general).            *)
(* ------------------------------------------------------------------------- *)
let QEXP_FUNCTION_FIELD_C_QEXPAND_IMAGE_POW = prove
 (`!(k:A ring) (G:mat2->bool) l.
        perfect_field k /\ prime l /\ ring_char k = l
        ==> IMAGE (laurent_qexpand k l)
                  (ring_carrier(qexp_function_field_c k G)) =
            IMAGE (\x. ring_pow (qexp_function_field_c k G) x l)
                  (ring_carrier(qexp_function_field_c k G))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    RING_AUTOMORPHISM_QEXP_FUNCTION_FIELD_C_COEFFMAP_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_POW_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:B. x IN s ==> (f:B->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC LAURENT_QEXPAND_COEFFMAP_FROBENIUS THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE: the hypotheses of the       *)
(* CURVE_FROBENIUS_TYPE_ENDO lemmas of FLT/jzerofrobmodl.ml for              *)
(* qexp_function_field_c k G (as X0_FULL_QEXPAND_FROBENIUS_TYPE).            *)
(* ------------------------------------------------------------------------- *)
let QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE = prove
 (`!(k:A ring) (G:mat2->bool) l.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        (?x. transcendental_over (k,qexp_function_field_c k G)
                                 (laurent_const k) x /\
             finite_extension
              (subfield_generated (qexp_function_field_c k G)
                (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
               qexp_function_field_c k G) I)
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            curve_over (k,qexp_function_field_c k G) (laurent_const k) /\
            ring_homomorphism
             (qexp_function_field_c k G,qexp_function_field_c k G)
             (laurent_qexpand k l) /\
            (!c. c IN ring_carrier k
                 ==> laurent_qexpand k l (laurent_const k c) =
                     laurent_const k c) /\
            finite_extension
             (qexp_function_field_c k G,qexp_function_field_c k G)
             (laurent_qexpand k l) /\
            extension_degree
             (qexp_function_field_c k G,qexp_function_field_c k G)
             (laurent_qexpand k l) = l /\
            ~(l = 0) /\
            ring_homomorphism
             (qexp_function_field_c k G,qexp_function_field_c k G)
             (\x. ring_pow (qexp_function_field_c k G) x l) /\
            IMAGE (laurent_qexpand k l)
                  (ring_carrier(qexp_function_field_c k G)) =
            IMAGE (\x. ring_pow (qexp_function_field_c k G) x l)
                  (ring_carrier(qexp_function_field_c k G)) /\
            (!v. curve_place (k,qexp_function_field_c k G) (laurent_const k) v
                 ==> nsum {w | curve_place (k,qexp_function_field_c k G)
                                           (laurent_const k) w /\
                               !x. x IN ring_carrier(qexp_function_field_c k G)
                                   ==> (laurent_qexpand k l x IN w <=>
                                        x IN v)}
                          (\w. ramification_index
                                (subring_generated (qexp_function_field_c k G)
                                  v,
                                 subring_generated (qexp_function_field_c k G)
                                  w)
                                (laurent_qexpand k l)
                                {y | y IN w /\
                                     (y = ring_0 (qexp_function_field_c k G) \/
                                      ~(ring_inv (qexp_function_field_c k G) y
                                        IN w))} *
                               curve_place_degree
                                (k,qexp_function_field_c k G)
                                (laurent_const k) w) =
                     extension_degree
                      (qexp_function_field_c k G,qexp_function_field_c k G)
                      (laurent_qexpand k l) *
                     curve_place_degree (k,qexp_function_field_c k G)
                       (laurent_const k) v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:((1->num)->A)#((1->num)->A)->bool`
        STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `perfect_field (k:A ring) /\ field k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT; perfect_field];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `l:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_IMAGE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension (k,qexp_function_field_c (k:A ring) G) (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field (qexp_function_field_c (k:A ring) G)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k,qexp_function_field_c (k:A ring) G) (laurent_const k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `t:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand k l) (ring_carrier(qexp_function_field_c k G))
    SUBSET ring_carrier(qexp_function_field_c (k:A ring) G)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (qexp_function_field_c (k:A ring) G,
                       qexp_function_field_c k G) (laurent_qexpand k l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (laurent_qexpand k l) (ring_carrier(qexp_function_field_c k G))
      SUBSET ring_carrier(qexp_function_field_c (k:A ring) G)` THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_qexpand k l (laurent_const k c) =
            laurent_const (k:A ring) c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (qexp_function_field_c (k:A ring) G,
                       qexp_function_field_c k G)
                      (\x. ring_pow (qexp_function_field_c k G) x l)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_char (qexp_function_field_c (k:A ring) G) = l`
      ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE;
                    FIELD_EXTENSION_IMP_MONOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) G`
      RING_MONOMORPHISM_FROBENIUS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) l`;
                 `l:num`; `1`; `t:((1->num)->A)#((1->num)->A)->bool`]
    CURVE_FROBENIUS_TYPE_ENDO_INPUTS) THEN
  ASM_SIMP_TAC[EXP_1] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_EQ_MAPDOMAIN: for a Frobenius-type  *)
(* endomorphism the divisor pushforward is the image of the divisor under    *)
(* the place map (inertia degree 1; general).                                *)
(* ------------------------------------------------------------------------- *)
let CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_EQ_MAPDOMAIN = prove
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
        ==> curve_divisor_pushforward (l',l') fr d =
            frag_extend
             (frag_of o (\w. {y | y IN ring_carrier l' /\ fr y IN w})) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`; `q:num`]
    CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[curve_divisor_pushforward] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) w` ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group {w | curve_place (k',l') (h':C->D) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM] THEN CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* The Pic0 inputs hold and the degree along F is l.                         *)
(* ------------------------------------------------------------------------- *)
let QEXP_FROBENIUS_INPUTS_MOD_L_AND_FINRANK_ALONG_OF_TRANSCENDENTAL = prove
 (`!(k:A ring) (G:mat2->bool) l.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        (?x. transcendental_over (k,qexp_function_field_c k G)
                                 (laurent_const k) x /\
             finite_extension
              (subfield_generated (qexp_function_field_c k G)
                (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
               qexp_function_field_c k G) I)
        ==> qexp_frobenius_inputs_mod_l k G l /\
            extension_degree
             (qexp_function_field_c k G,qexp_function_field_c k G)
             (laurent_qexpand k l) = l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[qexp_frobenius_inputs_mod_l] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  X_GEN_TAC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) l`;
                 `l:num`; `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `d IN curve_principal_divisors (k,qexp_function_field_c (k:A ring) G)
             (laurent_const k)` THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pushforward of the class of d is the class of its place image.        *)
(* ------------------------------------------------------------------------- *)
let QEXP_FROBENIUS_PUSHFORWARD_MOD_L_MK_EQ_MK_OF_EQ_MAPDOMAIN = prove
 (`!(k:A ring) (G:mat2->bool) p d d'.
        algebraically_closed_field k /\ prime p /\ ring_char k = p /\
        (?x. transcendental_over (k,qexp_function_field_c k G)
                                 (laurent_const k) x /\
             finite_extension
              (subfield_generated (qexp_function_field_c k G)
                (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
               qexp_function_field_c k G) I) /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place (k,qexp_function_field_c k G)
                                 (laurent_const k) w}) /\
        curve_divisor_degree (k,qexp_function_field_c k G)
                             (laurent_const k) d = &0 /\
        d' = frag_extend (frag_of o qexp_frobenius_place_mod_l k G p) d
        ==> qexp_frobenius_pushforward_mod_l k G p
             (right_coset
               (free_abelian_group
                 {w | curve_place (k,qexp_function_field_c k G)
                                  (laurent_const k) w})
               (curve_principal_divisors (k,qexp_function_field_c k G)
                 (laurent_const k) INTER
                {e | curve_divisor_degree (k,qexp_function_field_c k G)
                      (laurent_const k) e = &0})
               d) =
            right_coset
             (free_abelian_group
               {w | curve_place (k,qexp_function_field_c k G)
                                (laurent_const k) w})
             (curve_principal_divisors (k,qexp_function_field_c k G)
               (laurent_const k) INTER
              {e | curve_divisor_degree (k,qexp_function_field_c k G)
                    (laurent_const k) e = &0})
             d'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `p:num`]
    QEXP_FROBENIUS_INPUTS_MOD_L_AND_FINRANK_ALONG_OF_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `p:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[qexp_frobenius_pushforward_mod_l] THEN
  MP_TAC(ISPECL [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) p`;
                 `p:num`] CURVE_FROBENIUS_TYPE_ENDO_PIC0_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) p`;
                 `p:num`;
                 `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_EQ_MAPDOMAIN) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; qexp_frobenius_place_mod_l]);;

the_interface := modcurve_qexpfrobpush_saved_interface;;
