(* ========================================================================= *)
(* The arithmetic Galois action and the place specializations of the modular *)
(* curves. An element s of the inertia group of a valuation subring v of k0  *)
(* acts on places of the function fields modular_function_field_bar k0 hq M  *)
(* by the coefficientwise map laurent_coeffmap (k0,k0) s; this action        *)
(* commutes with the restrictions along the two Hecke maps, so the           *)
(* reductions of a place of level N q are inertia-invariant; places of       *)
(* strict second type with given second restriction; the specialization on   *)
(* degree-zero classes is determined by the place map and is                 *)
(* inertia-invariant and intertwines Frobenius elements with the Frobenius   *)
(* pushforward. As in FLT/modcurve_gluedata.ml: a place specialization is    *)
(* its map sp on places (and sppic on classes), a statement assumes the laws *)
(* it uses as hypotheses; the image of a place V under s is IMAGE            *)
(* (laurent_coeffmap (k0,k0) s) V; the inertia group is inertia_group        *)
(* (rational_field,k0) hq (subring_generated k0 v) m of ANT with m maximal;  *)
(* the class of D is the right coset of D modulo the principal divisors of   *)
(* degree zero (FLT/curvedivisor.ml CURVE_PIC0); the push forward by sp is   *)
(* frag_extend (frag_of o sp).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Library/frag.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "EC/misc.ml";;
type_invention_error := false;;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "ANT/ufd.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/hensel.ml";;
type_invention_error := false;;
needs "ANT/dedekind.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "ANT/dedekind_local.ml";;
type_invention_error := false;;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/zlattice.ml";;
type_invention_error := false;;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "ANT/ring_of_integers.ml";;
type_invention_error := false;;
needs "ANT/norm_index.ml";;
type_invention_error := false;;
needs "ANT/classgroup.ml";;
type_invention_error := false;;
needs "ANT/nf_valuation.ml";;
type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/discriminant.ml";;
type_invention_error := false;;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;
type_invention_error := false;;
needs "ANT/finite_field_trace.ml";;
type_invention_error := false;;
needs "ANT/ramification.ml";;
type_invention_error := false;;
needs "ANT/relative_split.ml";;
type_invention_error := false;;
needs "ANT/relative_degree.ml";;
type_invention_error := false;;
needs "ANT/integrality.ml";;
type_invention_error := false;;
needs "ANT/different.ml";;
type_invention_error := false;;
needs "ANT/dedekind_kummer.ml";;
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
needs "ANT/decomposition.ml";;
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
needs "Multivariate/misc.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Multivariate/homology.ml";;
type_invention_error := false;;
needs "Multivariate/vectors.ml";;
type_invention_error := false;;
needs "Multivariate/determinants.ml";;
type_invention_error := false;;
needs "Multivariate/topology.ml";;
type_invention_error := false;;
needs "Multivariate/convex.ml";;
type_invention_error := false;;
needs "Multivariate/paths.ml";;
type_invention_error := false;;
needs "Multivariate/polytope.ml";;
type_invention_error := false;;
needs "Multivariate/degree.ml";;
type_invention_error := false;;
needs "Multivariate/derivatives.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
needs "Multivariate/complexes.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/moretop.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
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
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Algebra/localization.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Algebra/primary.ml";;
type_invention_error := false;;
needs "Algebra/artinian.ml";;
type_invention_error := false;;
needs "Algebra/kahler.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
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
needs "Algebra/integral.ml";;
type_invention_error := false;;
needs "Algebra/nullstellensatz.ml";;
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
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := false;;
needs "FLT/curveplace.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckebar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := false;;
needs "FLT/curvetransport.ml";;
type_invention_error := false;;
needs "FLT/curveprincipal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := true;;

let modcurve_gluegalois_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Galois action and the Hecke restrictions                              *)
(* ------------------------------------------------------------------------- *)

(* Preimages under a map g commute with images under a bijection f of a that *)
(* commutes with g and is injective on a set u containing g(a) and v.        *)
let IMAGE_PREIMAGE_COMMUTE_BIJECTIVE = prove
 (`!(f:X->X) (g:X->X) a u v.
        (!x. x IN a ==> f x IN a) /\
        (!y. y IN a ==> ?x. x IN a /\ f x = y) /\
        (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y) /\
        (!x. x IN a ==> g x IN u) /\ v SUBSET u /\
        (!x. x IN a ==> g(f x) = f(g x))
        ==> {x | x IN a /\ g x IN IMAGE f v} =
            IMAGE f {x | x IN a /\ g x IN v}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:X` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:X` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `?z:X. z IN a /\ (f:X->X) z = y` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `z:X` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:X->X) z = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:X` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `(g:X->X) z` THEN ASM_REWRITE_TAC[]]);;

(* Elements of an inertia group are ring automorphisms.                      *)
let INERTIA_GROUP_IMP_RING_AUTOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) b Q s.
        s IN group_carrier(inertia_group(k,l) h b Q) ==> ring_automorphism l s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[inertia_group] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  SIMP_TAC[IN_GALOIS_GROUP]);;

(* The function field modular_function_field_bar k0 hq n consists of Laurent *)
(* series.                                                                   *)
let MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT = prove
 (`!(k0:B ring) (hq:real->B) n.
        ring_carrier(modular_function_field_bar k0 hq n) SUBSET
        ring_carrier(laurent_field k0)`,
  REWRITE_TAC[modular_function_field_bar; laurent_base_change;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

(* The restriction along the first Hecke map commutes with the action of an  *)
(* automorphism of k0 on places.                                             *)
let HECKE_ALPHA_BAR_RESTRICT_COEFFMAP = prove
 (`!(k0:B ring) (hq:real->B) N q (s:B->B) V.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ring_automorphism k0 s /\ V SUBSET ring_carrier(laurent_field k0)
        ==> {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                 hecke_alpha_bar k0 N q x IN
                 IMAGE (laurent_coeffmap (k0,k0) s) V} =
            IMAGE (laurent_coeffmap (k0,k0) s)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_alpha_bar k0 N q x IN V}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `s:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(((1->num)->B)#((1->num)->B)->bool)->
                              (((1->num)->B)#((1->num)->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC IMAGE_PREIMAGE_COMMUTE_BIJECTIVE THEN
  EXISTS_TAC `ring_carrier(laurent_field(k0:B ring))` THEN
  ASM_REWRITE_TAC[hecke_alpha_bar] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM SET_TAC[];
    ASM_MESON_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
    MP_TAC(ISPECL [`k0:B ring`; `k0:B ring`; `s:B->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      MESON_TAC[]];
    ASM SET_TAC[]]);;

(* The restriction along the second Hecke map (the q-expansion) commutes     *)
(* with the action of an automorphism of k0 on places.                       *)
let HECKE_BETA_BAR_RESTRICT_COEFFMAP = prove
 (`!(k0:B ring) (hq:real->B) N q (s:B->B) V.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(q = 0) /\ ring_automorphism k0 s /\
        V SUBSET ring_carrier(laurent_field k0)
        ==> {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                 hecke_beta_bar k0 N q x IN
                 IMAGE (laurent_coeffmap (k0,k0) s) V} =
            IMAGE (laurent_coeffmap (k0,k0) s)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN V}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `s:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(((1->num)->B)#((1->num)->B)->bool)->
                              (((1->num)->B)#((1->num)->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC IMAGE_PREIMAGE_COMMUTE_BIJECTIVE THEN
  EXISTS_TAC `ring_carrier(laurent_field(k0:B ring))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM SET_TAC[];
    ASM_MESON_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
    MP_TAC(ISPECL [`k0:B ring`; `k0:B ring`; `s:B->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      MESON_TAC[]];
    REWRITE_TAC[hecke_beta_bar] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:((1->num)->B)#((1->num)->B)->bool) IN
                  ring_carrier(laurent_field(k0:B ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[LAURENT_QEXPAND]];
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `s:B->B`;
                   `x:((1->num)->B)#((1->num)->B)->bool`]
      ARITHMETIC_GALOIS_SMUL_HECKE_BETA_BAR) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* Inertia invariance of the reductions                                      *)
(* ------------------------------------------------------------------------- *)

(* The first reduction of a place of level N q is invariant under inertia.   *)
let PLACE_SPEC_REDUCE_FST_ARITHMETIC_GALOIS_SMUL = prove
 (`!(k0:B ring) (hq:real->B) N q
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) v m (s:B->B) V.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        valuation_subring k0 v /\ maximal_ideal (subring_generated k0 v) m /\
        (!s' w. s' IN group_carrier(inertia_group(rational_field,k0) hq
                                      (subring_generated k0 v) m) /\
                curve_place (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) w
                ==> sp (IMAGE (laurent_coeffmap (k0,k0) s') w) = sp w) /\
        s IN group_carrier(inertia_group(rational_field,k0) hq
                             (subring_generated k0 v) m) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) V /\
        curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
         {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
              hecke_alpha_bar k0 N q x IN V}
        ==> place_spec_reduce_fst k0 hq N q sp
             (IMAGE (laurent_coeffmap (k0,k0) s) V) =
            place_spec_reduce_fst k0 hq N q sp V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism k0 (s:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INERTIA_GROUP_IMP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[place_spec_reduce_fst] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HECKE_ALPHA_BAR_RESTRICT_COEFFMAP o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) V` THEN
    REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `(N:num) * q`]
      MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* The second reduction of a place of level N q is invariant under inertia.  *)
let PLACE_SPEC_REDUCE_SND_ARITHMETIC_GALOIS_SMUL = prove
 (`!(k0:B ring) (hq:real->B) N q
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) v m (s:B->B) V.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        valuation_subring k0 v /\ maximal_ideal (subring_generated k0 v) m /\
        (!s' w. s' IN group_carrier(inertia_group(rational_field,k0) hq
                                      (subring_generated k0 v) m) /\
                curve_place (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) w
                ==> sp (IMAGE (laurent_coeffmap (k0,k0) s') w) = sp w) /\
        s IN group_carrier(inertia_group(rational_field,k0) hq
                             (subring_generated k0 v) m) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) V /\
        curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
         {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
              hecke_beta_bar k0 N q x IN V}
        ==> place_spec_reduce_snd k0 hq N q sp
             (IMAGE (laurent_coeffmap (k0,k0) s) V) =
            place_spec_reduce_snd k0 hq N q sp V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism k0 (s:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INERTIA_GROUP_IMP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[place_spec_reduce_snd] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HECKE_BETA_BAR_RESTRICT_COEFFMAP o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) V` THEN
    REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `(N:num) * q`]
      MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The specialization on degree-zero classes                                 *)
(* ------------------------------------------------------------------------- *)

(* A Frobenius element at v is a ring automorphism.                          *)
let IS_FROBENIUS_AT_IMP_RING_AUTOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v m q f.
        is_frobenius_at (k,l) h (v,m) q f ==> ring_automorphism l f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) o CONJUNCT1) THEN
  SIMP_TAC[IN_GALOIS_GROUP]);;

the_interface := modcurve_gluegalois_saved_interface;;
