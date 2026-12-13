(* ========================================================================= *)
(* Orders of j and j(q^N) at places of level N * q and at their reductions   *)
(* under a place specialization. At a place Q of modular_function_field_bar  *)
(* k0 hq (N * q) whose first (resp. second) reduction is an affine geometric *)
(* place (i.e. modular_jq k and laurent_qexpand k N (modular_jq k) are in    *)
(* it; spelled out here, as is_affine_geom_place of FLT/mf_fldefs.ml is      *)
(* outside this closure), some a in v makes j - a (resp. j(q^q) - a, j(q^N)  *)
(* - a, j(q^(N q)) - a) vanish at Q and its reduction vanish at the          *)
(* reduction (the laws place_spec_d0_j, _d0_j_pole, _d0_jn, _d0_jn_pole of   *)
(* FLT/modcurve_placespecdef.ml); j, j(q^q), j(q^N) and j(q^(N q)) at level  *)
(* N * q are modular_jbar k0 hq, modular_jnbar k0 hq q, modular_jnbar k0 hq  *)
(* N and modular_jnbar k0 hq (N * q). The statements assume only the laws    *)
(* they use, that sp maps places to places, the integrality of               *)
(* hecke_alpha_bar or hecke_beta_bar and that the restriction of Q is a      *)
(* place.                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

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
needs "FLT/curveplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckediv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := true;;

let modcurve_placespecord_saved_interface = !the_interface;;
prioritize_num();;

(* For a place w, x nonzero: 0 < ord of x at w iff x is in w and its inverse *)
(* is not (general).                                                         *)
let CURVE_PLACE_ORD_POS_NONUNIT = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> (&0 < curve_ord l w x <=> x IN w /\ ~(ring_inv l x IN w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:B) IN w` THEN ASM_CASES_TAC `ring_inv l (x:B) IN w` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* For a hom g of fields and a place W whose preimage is a place, the order  *)
(* of x at the preimage is positive iff that of g x at W is (general).       *)
let CURVE_ORD_POS_RESTRICT_ALONG = prove
 (`!k k' l l' (h:A->B) (h':D->C) (g:B->C) W x.
        field l /\ field l' /\ ring_homomorphism (l,l') g /\
        curve_place (k',l') h' W /\
        curve_place (k,l) h {y | y IN ring_carrier l /\ g y IN W} /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> (&0 < curve_ord l {y | y IN ring_carrier l /\ g y IN W} x <=>
             &0 < curve_ord l' W (g x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->C) x IN ring_carrier l' /\ ~(g x = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `ring_inv l (x:B)`]) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL_LZERO] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(g:B->C)(ring_inv l x) IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `{y | y IN ring_carrier l /\ (g:B->C) y IN W}`; `x:B`]
    CURVE_PLACE_ORD_POS_NONUNIT) THEN
  MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `W:C->bool`;
    `(g:B->C) x`] CURVE_PLACE_ORD_POS_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_INV]);;

(* If jk is in sp w, the laws d0 for jb and jk give some a in v with jb - a  *)
(* and jk - red a both vanishing (for j and for j(q^N); helper).             *)
let PLACE_SPEC_EXISTS_ORD_SUB_POS_OF_MEM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) jb jk w.
        (!w a. curve_place (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) w /\
               a IN v /\
               &0 < curve_ord (modular_function_field_bar k0 hq N) w
                      (ring_sub (modular_function_field_bar k0 hq N) jb
                         (laurent_const k0 a))
               ==> &0 < curve_ord (x0_function_field k N) (sp w)
                          (ring_sub (x0_function_field k N) jk
                             (laurent_const k (red a)))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w /\
             (!a. a IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N) w
                        (ring_sub (modular_function_field_bar k0 hq N) jb
                           (laurent_const k0 a)) <= &0)
             ==> curve_ord (x0_function_field k N) (sp w) jk < &0) /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        curve_place (k,x0_function_field k N) (laurent_const k) (sp w) /\
        jk IN sp w
        ==> ?a. a IN v /\
                &0 < curve_ord (modular_function_field_bar k0 hq N) w
                       (ring_sub (modular_function_field_bar k0 hq N) jb
                          (laurent_const k0 a)) /\
                &0 < curve_ord (x0_function_field k N) (sp w)
                       (ring_sub (x0_function_field k N) jk
                          (laurent_const k (red a)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?a. a IN v /\
        &0 < curve_ord (modular_function_field_bar (k0:B ring) hq N) w
               (ring_sub (modular_function_field_bar k0 hq N) jb
                  (laurent_const k0 a))` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:B` THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
                                         INT_NOT_LT]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_ord (x0_function_field k N)
        (sp (w:(((1->num)->B)#((1->num)->B)->bool)->bool))
        (jk:(((1->num)->A)#((1->num)->A)->bool)) < &0`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                     `laurent_const (k:A ring)`;
                     `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w`;
                     `jk:((1->num)->A)#((1->num)->A)->bool`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]]);;

(* If j - j0 vanishes at Q, then j - red j0 vanishes at the first reduction  *)
(* of Q.                                                                     *)
let PLACE_SPEC_ORD_J_GEOM_GEN_SUB_POS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) Q j0.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        valuation_subring k0 v /\
        hecke_alpha_bar_integral k0 hq N q /\
        place_spec_d0_j k k0 hq N v red sp /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) Q /\
        curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
          {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
               hecke_alpha_bar k0 N q x IN Q} /\
        j0 IN v /\
        &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) Q
               (ring_sub (modular_function_field_bar k0 hq (N * q))
                  (modular_jbar k0 hq) (laurent_const k0 j0))
        ==> &0 < curve_ord (x0_function_field k N)
                   (place_spec_reduce_fst k0 hq N q sp Q)
                   (ring_sub (x0_function_field k N) (modular_jq k)
                      (laurent_const k (red j0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_spec_reduce_fst] THEN
  ABBREV_TAC
   `w = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
             hecke_alpha_bar k0 N q x IN Q}` THEN
  REWRITE_TAC[place_spec_d0_j] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(j0:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> rand(concl th) =
                     `w:(((1->num)->B)#((1->num)->B)->bool)->bool`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> rand(concl th) =
                     `Q:(((1->num)->B)#((1->num)->B)->bool)->bool`)) THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) =
    ring_sub (modular_function_field_bar k0 hq N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar (k0:B ring) hq N)
      (modular_jbar k0 hq) (laurent_const k0 j0) IN
    ring_carrier(modular_function_field_bar k0 hq N) /\
    ~(ring_sub (modular_function_field_bar k0 hq N)
        (modular_jbar k0 hq) (laurent_const k0 j0) =
      ring_0(modular_function_field_bar k0 hq N))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[modular_function_field_bar] THEN
        ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
        ASM SET_TAC[]];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_0 (modular_function_field_bar (k0:B ring) hq N) =
        ring_0 (modular_function_field_bar k0 hq (N * q))`
      ASSUME_TAC THENL
       [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                    SUBFIELD_GENERATED];
        ALL_TAC] THEN
      UNDISCH_TAC
       `&0 < curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) Q
              (ring_sub (modular_function_field_bar k0 hq (N * q))
                 (modular_jbar k0 hq) (laurent_const k0 j0))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_ord; INT_LT_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    `hecke_alpha_bar (k0:B ring) N q`;
    `Q:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_sub (modular_function_field_bar (k0:B ring) hq N)
       (modular_jbar k0 hq) (laurent_const k0 j0)`]
   CURVE_ORD_POS_RESTRICT_ALONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hecke_alpha_bar_integral; integral_extension;
                                GSYM modular_function_field_bar]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) =
    ring_sub (modular_function_field_bar k0 hq N)`]) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar]);;

(* At Q with affine first reduction, some a in v makes j - a vanish at Q and *)
(* j - red a at the first reduction.                                         *)
let PLACE_SPEC_EXISTS_ORD_J_FUN_SUB_POS_REDUCE_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) Q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        valuation_subring k0 v /\
        hecke_alpha_bar_integral k0 hq N q /\
        place_spec_d0_j k k0 hq N v red sp /\
        place_spec_d0_j_pole k k0 hq N v sp /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) Q /\
        curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
          {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
               hecke_alpha_bar k0 N q x IN Q} /\
        modular_jq k IN place_spec_reduce_fst k0 hq N q sp Q /\
        laurent_qexpand k N (modular_jq k) IN
        place_spec_reduce_fst k0 hq N q sp Q
        ==> ?a. a IN v /\
                &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) Q
                       (ring_sub (modular_function_field_bar k0 hq (N * q))
                          (modular_jbar k0 hq) (laurent_const k0 a)) /\
                &0 < curve_ord (x0_function_field k N)
                       (place_spec_reduce_fst k0 hq N q sp Q)
                       (ring_sub (x0_function_field k N) (modular_jq k)
                          (laurent_const k (red a)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_spec_reduce_fst] THEN
  ABBREV_TAC
   `w = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
             hecke_alpha_bar k0 N q x IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`;
    `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `modular_jbar (k0:B ring) hq`; `modular_jq (k:A ring)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    PLACE_SPEC_EXISTS_ORD_SUB_POS_OF_MEM) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[place_spec_d0_j; place_spec_d0_j_pole]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> rand(concl th) =
                     `w:(((1->num)->B)#((1->num)->B)->bool)->bool`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> rand(concl th) =
                     `Q:(((1->num)->B)#((1->num)->B)->bool)->bool`)) THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar (k0:B ring) hq N)
      (modular_jbar k0 hq) (laurent_const k0 a) IN
    ring_carrier(modular_function_field_bar k0 hq N) /\
    ~(ring_sub (modular_function_field_bar k0 hq N)
        (modular_jbar k0 hq) (laurent_const k0 a) =
      ring_0(modular_function_field_bar k0 hq N))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[modular_function_field_bar] THEN
        ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
        ASM SET_TAC[]];
      DISCH_TAC THEN
      UNDISCH_TAC
       `&0 < curve_ord (modular_function_field_bar (k0:B ring) hq N) w
              (ring_sub (modular_function_field_bar k0 hq N)
                 (modular_jbar k0 hq) (laurent_const k0 a))` THEN
      ASM_REWRITE_TAC[curve_ord; INT_LT_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    `hecke_alpha_bar (k0:B ring) N q`;
    `Q:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_sub (modular_function_field_bar (k0:B ring) hq N)
       (modular_jbar k0 hq) (laurent_const k0 a)`]
   CURVE_ORD_POS_RESTRICT_ALONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hecke_alpha_bar_integral; integral_extension;
                                GSYM modular_function_field_bar]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_alpha_bar] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change;
              RING_SUB_SUBFIELD_GENERATED]);;

the_interface := modcurve_placespecord_saved_interface;;
