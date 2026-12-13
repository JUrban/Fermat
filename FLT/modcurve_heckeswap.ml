(* ========================================================================== *)
(* Atkin-Lehner swap of the Hecke degeneracy maps. The full modular function *)
(* field of level n over a                                                   *)
(* field k is x0_function_field_full k n (FLT/modcurve_x0.ml), its base       *)
(* change to l is laurent_base_change (rational_field,l) h; an algebra        *)
(* automorphism over Q (resp. l) is an element of the Galois group over       *)
(* laurent_const; the Atkin-Lehner condition is is_atkin_lehner_aut_full      *)
(* (FLT/modcurve_prolongtuple.ml), the degeneracy maps are hecke_alpha_bar    *)
(* and hecke_beta_bar (FLT/modcurve_heckebar.ml), and the base change of an   *)
(* automorphism comes from BASE_CHANGE_AUT_EXISTS                             *)
(* (FLT/modcurve_basechangegal.ml).                                           *)
(* ========================================================================== *)

type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/dedekind.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "ANT/dedekind_local.ml";;
type_invention_error := false;;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "ANT/zlattice.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/ring_of_integers.ml";;
type_invention_error := false;;
needs "ANT/norm_index.ml";;
type_invention_error := false;;
needs "ANT/classgroup.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/discriminant.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;
type_invention_error := false;;
needs "ANT/relative_split.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Algebra/localization.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "Algebra/integral.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
type_invention_error := false;;
needs "ANT/relative_degree.ml";;
type_invention_error := false;;
needs "ANT/nf_valuation.ml";;
type_invention_error := false;;
needs "ANT/integrality.ml";;
type_invention_error := false;;
needs "ANT/dedekind_kummer.ml";;
type_invention_error := false;;
needs "Algebra/kahler.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/moretop.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Algebra/nullstellensatz.ml";;
type_invention_error := false;;
needs "Algebra/primary.ml";;
type_invention_error := false;;
needs "Algebra/artinian.ml";;
type_invention_error := false;;
needs "Algebra/dimension.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "Permutation/permuted.ml";;
type_invention_error := false;;
needs "Algebra/regular.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "EC/misc.ml";;
type_invention_error := false;;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
needs "ANT/ufd.ml";;
type_invention_error := false;;
needs "ANT/hensel.ml";;
type_invention_error := false;;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
needs "ANT/finite_field_trace.ml";;
type_invention_error := false;;
needs "ANT/ramification.ml";;
type_invention_error := false;;
needs "ANT/different.ml";;
type_invention_error := false;;
needs "ANT/power_basis_index.ml";;
type_invention_error := false;;
needs "ANT/different_extension.ml";;
type_invention_error := false;;
needs "ANT/different_exponent.ml";;
type_invention_error := false;;
needs "ANT/eisenstein.ml";;
type_invention_error := false;;
needs "ANT/quadratic.ml";;
type_invention_error := false;;
needs "ANT/quadratic_split.ml";;
type_invention_error := false;;
needs "ANT/splitting_types.ml";;
type_invention_error := false;;
needs "ANT/nf_decomposition.ml";;
type_invention_error := false;;
needs "ANT/decomposition_field.ml";;
type_invention_error := false;;
needs "ANT/conjugate_ideals.ml";;
type_invention_error := false;;
needs "ANT/quadratic_ideals.ml";;
type_invention_error := false;;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm_extension.ml";;
type_invention_error := false;;
needs "ANT/discriminant_extension.ml";;
type_invention_error := false;;
needs "ANT/class_group_maps.ml";;
type_invention_error := false;;
needs "ANT/s_integers.ml";;
type_invention_error := false;;
needs "ANT/unramified_outside.ml";;
type_invention_error := false;;
needs "ANT/valuation_residue.ml";;
type_invention_error := false;;
needs "ANT/fingen_group.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_poly.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_field.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_integers.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_split.ml";;
type_invention_error := false;;
needs "Library/modmul_group.ml";;
type_invention_error := false;;
needs "Library/cyclotomic.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_frobenius.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfield_split.ml";;
type_invention_error := false;;
needs "Library/jacobi.ml";;
type_invention_error := false;;
needs "ANT/gauss_sum.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_quadratic_split.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
type_invention_error := false;;
needs "ANT/complex_conjugation.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_character.ml";;
type_invention_error := false;;
needs "ANT/sunits.ml";;
type_invention_error := false;;
needs "ANT/infinite_places.ml";;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
type_invention_error := false;;
needs "ANT/inertia_generators.ml";;
type_invention_error := false;;
needs "ANT/discriminant_compositum.ml";;
type_invention_error := false;;
needs "ANT/hermite.ml";;
type_invention_error := false;;
needs "ANT/unit_theorem.ml";;
type_invention_error := false;;
needs "ANT/regulator.ml";;
type_invention_error := false;;
needs "ANT/roots_of_unity.ml";;
type_invention_error := false;;
needs "ANT/quadratic_units.ml";;
type_invention_error := false;;
needs "ANT/stickelberger.ml";;
type_invention_error := false;;
needs "ANT/product_formula.ml";;
type_invention_error := false;;
needs "ANT/sunit_rank.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "ANT/absolute_values.ml";;
type_invention_error := false;;
needs "ANT/places.ml";;
type_invention_error := false;;
needs "ANT/ramification_groups.ml";;
type_invention_error := false;;
needs "ANT/power_basis_extension.ml";;
type_invention_error := false;;
needs "ANT/hilbert_formula.ml";;
type_invention_error := false;;
needs "ANT/dedekind_zeta.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "ANT/make.ml";;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "Library/rational_field.ml";;
type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
type_invention_error := false;;
needs "Elliptic/algebra.ml";;
type_invention_error := false;;
needs "Elliptic/ecgroup.ml";;
type_invention_error := false;;
needs "Elliptic/polytop.ml";;
type_invention_error := false;;
needs "Elliptic/ratheight.ml";;
type_invention_error := false;;
needs "Elliptic/echeight.ml";;
type_invention_error := false;;
needs "Elliptic/ecmorph.ml";;
type_invention_error := false;;
needs "Elliptic/hasse.ml";;
type_invention_error := false;;
needs "Elliptic/eccomp.ml";;
type_invention_error := false;;
needs "Elliptic/ecend.ml";;
type_invention_error := false;;
needs "Elliptic/qheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecqheight.ml";;
type_invention_error := false;;
needs "Elliptic/canheight.ml";;
type_invention_error := false;;
needs "Elliptic/ectors.ml";;
type_invention_error := false;;
needs "Elliptic/ecweil.ml";;
type_invention_error := false;;
needs "Elliptic/ecdivisor.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "100/perfect.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
needs "FLT/jonehecke.ml";;
needs "FLT/modcurve_basechangegal.ml";;
needs "FLT/modcurve_heckebar.ml";;
needs "FLT/modcurve_prolongtuple.ml";;
type_invention_error := true;;

let modcurve_heckeswap_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD: general: ring homomorphisms out of   *)
(* x0_function_field_full k n (any field k) that agree on the constants and   *)
(* on the q-expansions j(q^d), d dividing n, are equal                        *)
(* (X0_FUNCTION_FIELD_FULL_HOM_EXT is the case k = Q).                        *)
(* -------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD = prove
 (`!(k:A ring) n (r:C ring) f f'.
        field k /\
        ring_homomorphism(x0_function_field_full k n,r) f /\
        ring_homomorphism(x0_function_field_full k n,r) f' /\
        (!c. c IN ring_carrier k
             ==> f(laurent_const k c) = f'(laurent_const k c)) /\
        (!d. ~(d = 0) /\ d divides n
             ==> f(laurent_qexpand k d (modular_jq k)) =
                 f'(laurent_qexpand k d (modular_jq k)))
        ==> !x. x IN ring_carrier(x0_function_field_full k n)
                ==> f x = f' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field(x0_function_field_full (k:A ring) n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[x0_function_field_full; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `ee = {x | x IN ring_carrier(x0_function_field_full (k:A ring) n) /\
              (f:(((1->num)->A)#((1->num)->A)->bool)->C) x = f' x}` THEN
  SUBGOAL_THEN `ee subfield_of x0_function_field_full (k:A ring) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "ee" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_EQUALITIES THEN
      EXISTS_TAC `r:C ring` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "ee" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
      ASM_CASES_TAC `x = ring_0(x0_function_field_full (k:A ring) n)`
      THENL
       [ASM_REWRITE_TAC[RING_INV_0] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0];
        SUBGOAL_THEN `ring_unit (x0_function_field_full (k:A ring) n) x`
        ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_INV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ee subfield_of laurent_field(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED_REV THEN
    EXISTS_TAC
     `IMAGE (laurent_const k) (ring_carrier(k:A ring)) UNION
      {x | ?d. ~(d = 0) /\ d divides n /\
               x = laurent_qexpand k d (modular_jq k)}` THEN
    ASM_REWRITE_TAC[GSYM x0_function_field_full];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (k:A ring) n) SUBSET ee`
  MP_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      EXPAND_TAC "ee" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[MC_X0_FULL_GENS] THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
      EXPAND_TAC "ee" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[MC_X0_FULL_GENS] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]];
    EXPAND_TAC "ee" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED: general: x0_function_field_full  *)
(* k n is the subring of the Laurent field generated by its own carrier.      *)
(* -------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED = prove
 (`!(k:A ring) n.
        x0_function_field_full k n =
        subring_generated (laurent_field k)
         (ring_carrier(x0_function_field_full k n))`,
  REWRITE_TAC[x0_function_field_full;
              SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

(* -------------------------------------------------------------------------- *)
(* RING_HOMOMORPHISM_SUBRING_GENERATED_ENDO_RESTRICT: general: a ring         *)
(* endomorphism of a subring generated in r restricts to a ring homomorphism  *)
(* into r on the subring generated by any subset of its carrier.              *)
(* -------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUBRING_GENERATED_ENDO_RESTRICT = prove
 (`!r (s:A->bool) u (f:A->A).
        ring_homomorphism(subring_generated r s,subring_generated r s) f /\
        u SUBSET ring_carrier(subring_generated r s)
        ==> ring_homomorphism(subring_generated r u,r) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SUBRING_GENERATED_IDEMPOT_GEN) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]);;

(* -------------------------------------------------------------------------- *)
(* BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP: helper: a base change t over l of an    *)
(* Atkin-Lehner automorphism s of level n * m swaps j(q^d) and j(q^(d * m))   *)
(* for every divisor d of n.                                                  *)
(* -------------------------------------------------------------------------- *)

let BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP = prove
 (`!(l:B ring) (h:real->B) n m s t d.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        is_atkin_lehner_aut_full n m s /\
        is_base_change_aut_of l h
          (x0_function_field_full rational_field (n * m)) s t /\
        ~(d = 0) /\ d divides n
        ==> t(laurent_qexpand l d (modular_jq l)) =
            laurent_qexpand l (d * m) (modular_jq l) /\
            t(laurent_qexpand l (d * m) (modular_jq l)) =
            laurent_qexpand l d (modular_jq l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((d:num) * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:num) divides n * m /\ (d * m) divides n * m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_RMUL];
      ASM_MESON_TAC[DIVIDES_MUL2; DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand l (d:num) (modular_jq l) =
    laurent_coeffmap (rational_field,l) (h:real->B)
     (laurent_qexpand rational_field d (modular_jq rational_field)) /\
    laurent_qexpand l ((d:num) * m) (modular_jq l) =
    laurent_coeffmap (rational_field,l) (h:real->B)
     (laurent_qexpand rational_field (d * m) (modular_jq rational_field))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ~(e = 0) /\ e divides n * m
        ==> laurent_qexpand rational_field e (modular_jq rational_field) IN
            ring_carrier(x0_function_field_full rational_field (n * m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    SIMP_TAC[MC_X0_FULL_GENS; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[is_base_change_aut_of;
                              IS_ATKIN_LEHNER_AUT_FULL]) THEN
  ASM_SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_ALG_EQUIV_COMP_HECKE_ALPHA_BAR_EQ_HECKE_BETA_BAR: an Atkin-Lehner   *)
(* automorphism s of the full modular function field of level n * m over Q    *)
(* has a base change t over any field l (an l-algebra automorphism of the     *)
(* base change of level n * m) with t o alpha = beta and t o beta = alpha on  *)
(* the base change of level n, where alpha and beta are the Hecke degeneracy  *)
(* maps hecke_alpha_bar, hecke_beta_bar.                                     *)
(* -------------------------------------------------------------------------- *)

let EXISTS_ALG_EQUIV_COMP_HECKE_ALPHA_BAR_EQ_HECKE_BETA_BAR = prove
 (`!(l:B ring) (h:real->B) n m s.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        s IN group_carrier
              (galois_group
                (rational_field,x0_function_field_full rational_field (n * m))
                (laurent_const rational_field)) /\
        is_atkin_lehner_aut_full n m s
        ==> ?t. t IN group_carrier
                  (galois_group
                    (l,laurent_base_change (rational_field,l) h
                         (x0_function_field_full rational_field (n * m)))
                    (laurent_const l)) /\
                (!x. x IN ring_carrier
                       (laurent_base_change (rational_field,l) h
                         (x0_function_field_full rational_field n))
                     ==> t(hecke_alpha_bar l n m x) =
                         hecke_beta_bar l n m x) /\
                (!x. x IN ring_carrier
                       (laurent_base_change (rational_field,l) h
                         (x0_function_field_full rational_field n))
                     ==> t(hecke_beta_bar l n m x) =
                         hecke_alpha_bar l n m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:real->B`;
    `x0_function_field_full rational_field ((n:num) * m)`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
   BASE_CHANGE_AUT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `s IN group_carrier
            (galois_group
              (rational_field,
               x0_function_field_full rational_field ((n:num) * m))
              (laurent_const rational_field))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; x0_function_field_full;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `t:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (l:B ring) (n:num)) SUBSET
    ring_carrier(x0_function_field_full l ((n:num) * m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`]
      HECKE_ALPHA_BAR_IN) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 hecke_alpha_bar; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full (l:B ring) (n:num))
        ==> hecke_beta_bar l n m x IN
            ring_carrier(x0_function_field_full l ((n:num) * m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`]
      HECKE_BETA_BAR_IN) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full (l:B ring) ((n:num) * m),
                      x0_function_field_full l ((n:num) * m)) t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u SUBSET ring_carrier(x0_function_field_full (l:B ring) ((n:num) * m))
        ==> ring_homomorphism(subring_generated (laurent_field l) u,
                              laurent_field l) t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_ENDO_RESTRICT THEN
    EXISTS_TAC
     `ring_carrier(x0_function_field_full (l:B ring) ((n:num) * m))` THEN
    REWRITE_TAC[GSYM X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full (l:B ring) n,laurent_field l)
                     (hecke_beta_bar l n m)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `hecke_beta_bar (l:B ring) n m = laurent_qexpand l m`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; hecke_beta_bar]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_alpha_bar] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:B ring`; `n:num`; `laurent_field(l:B ring)`]
      X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`;
        `s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)`;
        `t:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`; `d:num`]
        BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
      MESON_TAC[MULT_SYM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `laurent_field(l:B ring)`;
    `(t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o hecke_beta_bar l n m`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`]
    X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD) THEN
  REWRITE_TAC[o_THM; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `x0_function_field_full (l:B ring) ((n:num) * m)` THEN
   CONJ_TAC THENL
     [SUBST1_TAC(ISPECL [`l:B ring`; `(n:num) * m`]
        X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      REWRITE_TAC[GSYM X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[SUBSET_REFL]];
    ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `t:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`; `d:num`]
      BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]]);;

the_interface := modcurve_heckeswap_saved_interface;;
