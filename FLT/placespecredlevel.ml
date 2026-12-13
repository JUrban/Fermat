(* ========================================================================= *)
(* Place specialization at level N: red is surjective onto k for a place  *)
(* specialization of level N with N <> 0, through a place of              *)
(* x0_function_field k N where j - b has positive order (over the         *)
(* level-1 place of the point b).                                         *)
(* ========================================================================= *)

let placespecredlevel_saved_interface = !the_interface;;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/decomposition.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/green.ml";;
needs "100/perfect.ml";;
needs "FLT/modcurve_placespecdef.ml";;
needs "FLT/modcurve_charlplace.ml";;
needs "FLT/ecssjperfect.ml";;
needs "FLT/fibremodelspplace.ml";;
type_invention_error := true;;
type_invention_error := true;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General (char-free): for b in k there is a place of x0_function_field  *)
(* k N (N <> 0) where j - b has positive order: a place over the prime    *)
(* ideal of the level-1 place of b (CURVE_PLACE_OVER_PRIME_IDEAL_EXISTS). *)
(* ------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_EXISTS_PLACE_ORD_JQ_SUB_POS = prove
 (`!(k:A ring) N b.
        field k /\ ~(N = 0) /\ b IN ring_carrier k
        ==> ?w. curve_place (k,x0_function_field k N) (laurent_const k) w /\
                &0 < curve_ord (x0_function_field k N) w
                       (ring_sub (x0_function_field k N) (modular_jq k)
                          (laurent_const k b))`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] CHAR_L_GEOM_PLACE_OF_POINT_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `b:A`]
    CHAR_L_GEOM_PLACE_OF_POINT_ORD_JQ_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`char_l_geom_place_of_point (k:A ring) b`,
           `w1:((((1->num)->A)#((1->num)->A)->bool)->bool)`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) 1) SUBSET
    ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE] THEN
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n s. s SUBSET ring_carrier(x0_function_field (k:A ring) n)
          ==> subring_generated (x0_function_field k n) s =
              subring_generated (laurent_field k) s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x0_function_field] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `valuation_subring (x0_function_field (k:A ring) 1) w1 /\
    (!c. c IN ring_carrier k ==> laurent_const k c IN w1)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
  SUBGOAL_THEN `w1 SUBSET ring_carrier(x0_function_field (k:A ring) 1)`
  ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (k:A ring) b IN ring_carrier(x0_function_field k 1) /\
    modular_jq k IN ring_carrier(x0_function_field k 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_sub (x0_function_field (k:A ring) 1) (modular_jq k)
          (laurent_const k b)` THEN
  SUBGOAL_THEN `z IN ring_carrier(x0_function_field (k:A ring) 1)`
  ASSUME_TAC THENL [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (x0_function_field (k:A ring) 1))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord (x0_function_field (k:A ring) 1) w1 z = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN w1 /\ ~(ring_inv (x0_function_field (k:A ring) 1) z IN w1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) 1`;
                   `laurent_const (k:A ring)`;
                      `w1:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                         `z:(((1->num)->A)#((1->num)->A)->bool)`]
      CURVE_PLACE_UNIT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) 1`;
                   `laurent_const (k:A ring)`;
                      `w1:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                         `z:(((1->num)->A)#((1->num)->A)->bool)`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `m1 = {y | y IN w1 /\
              (y = ring_0 (x0_function_field (k:A ring) 1) \/
               ~(ring_inv (x0_function_field k 1) y IN w1))}` THEN
  SUBGOAL_THEN
   `(w1:((((1->num)->A)#((1->num)->A)->bool)->bool)) SUBSET
    ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (subring_generated (x0_function_field (k:A ring) N) w1) m1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `subring_generated (x0_function_field (k:A ring) N) w1 =
      subring_generated (x0_function_field k 1) w1`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_0 (x0_function_field (k:A ring) N) =
                ring_0 (x0_function_field k 1)` ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `w1:((((1->num)->A)#((1->num)->A)->bool)->bool) subring_of
     x0_function_field (k:A ring) N`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (x0_function_field (k:A ring) 1) w1` THEN
    REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `w1:((((1->num)->A)#((1->num)->A)->bool)->bool) subring_of
       laurent_field (k:A ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `w1:((((1->num)->A)#((1->num)->A)->bool)->bool) subring_of
        x0_function_field (k:A ring) 1` THEN
      REWRITE_TAC[x0_function_field; SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `w1:((((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET
       ring_carrier(x0_function_field (k:A ring) N)` THEN
    ASM_REWRITE_TAC[x0_function_field; SUBRING_OF_SUBFIELD_GENERATED_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`; `modular_jq (k:A ring)`;
                 `w1:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                    `m1:(((1->num)->A)#((1->num)->A)->bool)->bool`]
                       CURVE_PLACE_OVER_PRIME_IDEAL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 X0_FUNCTION_FIELD_FINITE_OVER_JQ] THEN
    EXISTS_TAC `z:(((1->num)->A)#((1->num)->A)->bool)` THEN
    EXPAND_TAC "m1" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `v:((((1->num)->A)#((1->num)->A)->bool)->bool)`
     STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:((((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
     ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (x0_function_field (k:A ring) N) (modular_jq k)
      (laurent_const k b) = z`
  SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[x0_function_field; RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:(((1->num)->A)#((1->num)->A)->bool)) IN m1` ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:(((1->num)->A)#((1->num)->A)->bool)`) THEN
     ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `valuation_subring (x0_function_field (k:A ring) N) v`
  ASSUME_TAC THENL [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv (x0_function_field (k:A ring) N) z IN v)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~ring_unit (subring_generated (x0_function_field (k:A ring) N) v) z` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_UNIT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:(((1->num)->A)#((1->num)->A)->bool)) IN
     ring_carrier(x0_function_field k N)` ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                    `v:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                       `z:(((1->num)->A)#((1->num)->A)->bool)`]
    CURVE_PLACE_UNIT_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                    `v:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                       `z:(((1->num)->A)#((1->num)->A)->bool)`]
    CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* For N <> 0, red is surjective; the level-1 case is *)
(* PLACE_SPECIALIZATION_RED_SURJECTIVE. *)
(* ------------------------------------------------------------------------- *)
let PLACE_SPECIALIZATION_RED_SURJECTIVE_OF_LEVEL = prove
 (`!(k:A ring) (k0:B ring) hq N q v m red sp sppic.
        field k /\ ~(N = 0) /\ valuation_subring k0 v /\
        ring_homomorphism (subring_generated k0 v,k) red /\
        place_specialization k k0 hq N q v m red sp sppic
        ==> !b. b IN ring_carrier k ==> ?a. a IN v /\ red a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a:B. a IN v ==> (red:B->A) a IN ring_carrier k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_homomorphism (subring_generated (k0:B ring) v,(k:A ring))
                        (red:B->A)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `b:A`]
    X0_FUNCTION_FIELD_EXISTS_PLACE_ORD_JQ_SUB_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w':((((1->num)->A)#((1->num)->A)->bool)->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [place_specialization] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "place_specialization")) THEN
  SUBGOAL_THEN
   `?w. curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) w = w'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[place_spec_d4]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?a. a IN v /\
        &0 < curve_ord (modular_function_field_bar k0 hq N) w
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) (laurent_const (k0:B ring) a))` THENL
  [(FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN
      `&0 < curve_ord (x0_function_field k N) w'
              (ring_sub (x0_function_field k N) (modular_jq k)
                 (laurent_const (k:A ring) ((red:B->A) a)))`
     ASSUME_TAC THENL
      [UNDISCH_TAC `place_spec_d0_j (k:A ring) (k0:B ring) hq N v red sp` THEN
       REWRITE_TAC[place_spec_d0_j] THEN
       DISCH_THEN(MP_TAC o SPECL
          [`w:((((1->num)->B)#((1->num)->B)->bool)->bool)`; `a:B`]) THEN
             ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `field_extension (k,x0_function_field k N) (laurent_const (k:A ring))`
     ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
     FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
     FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
     SUBGOAL_THEN
      `!x. x IN ring_carrier k
           ==> laurent_const (k:A ring) x IN ring_carrier(x0_function_field k
              N)`
     ASSUME_TAC THENL
      [UNDISCH_TAC `ring_homomorphism (k,x0_function_field k N)
                      (laurent_const (k:A ring))` THEN
       REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
       ALL_TAC] THEN
     SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N)`
     ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD];
        ALL_TAC]) THEN
   (ABBREV_TAC
      `X = ring_sub (x0_function_field (k:A ring) N) (modular_jq k)
             (laurent_const k b)` THEN
     ABBREV_TAC
      `Y = ring_sub (x0_function_field (k:A ring) N) (modular_jq k)
             (laurent_const k ((red:B->A) a))` THEN
     SUBGOAL_THEN
      `(X:(((1->num)->A)#((1->num)->A)->bool)) IN
         ring_carrier(x0_function_field (k:A ring) N) /\
       (Y:(((1->num)->A)#((1->num)->A)->bool)) IN
          ring_carrier(x0_function_field k N)`
     STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC]
         THEN
     SUBGOAL_THEN
      `~((X:(((1->num)->A)#((1->num)->A)->bool)) = ring_0 (x0_function_field
         (k:A ring) N)) /\
       ~((Y:(((1->num)->A)#((1->num)->A)->bool)) = ring_0 (x0_function_field k
          N))`
     STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
       RULE_ASSUM_TAC(REWRITE_RULE[CURVE_ORD_0; INT_LT_REFL]) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     SUBGOAL_THEN
      `ring_add (x0_function_field (k:A ring) N) X
         (ring_neg (x0_function_field k N) Y) =
       laurent_const k (ring_sub k ((red:B->A) a) b)`
     ASSUME_TAC THENL
      [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                      `laurent_const (k:A ring)`] RING_HOMOMORPHISM_SUB) THEN
       ASM_REWRITE_TAC[] THEN
       DISCH_THEN(fun th -> MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN
                            SIMP_TAC[th; ASSUME `(red:B->A) a IN ring_carrier
                               k`;
                                     ASSUME `(b:A) IN ring_carrier k`]) THEN
       MATCH_MP_TAC(RING_RULE
        `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                     z IN ring_carrier r
                     ==> ring_add r (ring_sub r x z) (ring_neg r (ring_sub r x
                        y)) =
                         ring_sub r y z`) THEN
       ASM_SIMP_TAC[];
       ALL_TAC] THEN
     SUBGOAL_THEN
      `~(laurent_const (k:A ring) (ring_sub k ((red:B->A) a) b) =
         ring_0 (x0_function_field k N))`
     ASSUME_TAC THENL
      [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                      `laurent_const (k:A ring)`;
                      `ring_sub (k:A ring) ((red:B->A) a) b`]
         RING_MONOMORPHISM_EQ_0) THEN
       ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                    `laurent_const (k:A ring)`;
                       `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                          `X:(((1->num)->A)#((1->num)->A)->bool)`;
                    `ring_neg (x0_function_field (k:A ring) N)
                       (Y:(((1->num)->A)#((1->num)->A)->bool))`]
       CURVE_ORD_ADD) THEN
     MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                    `laurent_const (k:A ring)`;
                       `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                    `ring_sub (k:A ring) ((red:B->A) a) b`] CURVE_ORD_CONST)
                       THEN
     MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                    `laurent_const (k:A ring)`;
                       `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                          `Y:(((1->num)->A)#((1->num)->A)->bool)`]
                             CURVE_ORD_NEG) THEN
     UNDISCH_TAC `&0 < curve_ord (x0_function_field (k:A ring) N) w' X` THEN
     UNDISCH_TAC `&0 < curve_ord (x0_function_field (k:A ring) N) w' Y` THEN
     ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; RING_SUB] THEN INT_ARITH_TAC);
   SUBGOAL_THEN
      `curve_ord (x0_function_field k N) w' (modular_jq (k:A ring)) < &0`
     MP_TAC THENL
      [FIRST_X_ASSUM(SUBST1_TAC o SYM o
         check (fun th -> is_eq(concl th) && rand(concl th) =
            `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`)) THEN
       UNDISCH_TAC `place_spec_d0_j_pole (k:A ring) (k0:B ring) hq N v sp` THEN
       REWRITE_TAC[place_spec_d0_j_pole] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[INT_NOT_LT];
       ALL_TAC] THEN
     REWRITE_TAC[INT_NOT_LT; GSYM INT_NOT_LE] THEN
     MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                    `laurent_const (k:A ring)`;
                       `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`]
       CURVE_PLACE_IMP) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQ_IN_X0_FUNCTION_FIELD) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     SUBGOAL_THEN `laurent_const (k:A ring) b IN w'` ASSUME_TAC THENL
      [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
     SUBGOAL_THEN
      `laurent_const (k:A ring) b IN ring_carrier(x0_function_field k N)`
     ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
     SUBGOAL_THEN
      `ring_sub (x0_function_field k N) (modular_jq k)
         (laurent_const (k:A ring) b) IN w'`
     ASSUME_TAC THENL
      [MP_TAC(ISPECL
        [`k:A ring`; `x0_function_field (k:A ring) N`;
         `laurent_const (k:A ring)`;
            `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`;
         `ring_sub (x0_function_field k N) (modular_jq k)
            (laurent_const (k:A ring) b)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
       ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE];
       ALL_TAC] THEN
     MP_TAC(ISPECL
      [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
       `w':((((1->num)->A)#((1->num)->A)->bool)->bool)`; `modular_jq (k:A
          ring)`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     SUBGOAL_THEN
      `modular_jq (k:A ring) =
       ring_add (x0_function_field k N)
        (ring_sub (x0_function_field k N) (modular_jq k) (laurent_const k b))
        (laurent_const k b)`
     SUBST1_TAC THENL
      [CONV_TAC SYM_CONV THEN
       MATCH_MP_TAC(RING_RULE
        `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_add r (ring_sub r x y) y = x`) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     ASM_SMT_TAC[subring_of]]);;

the_interface := placespecredlevel_saved_interface;;
