(* ========================================================================= *)
(* The arithmetic and geometric automorphisms of a Laurent base change      *)
(* commute.                                                                  *)
(* ARITHMETIC_RING_AUT_GEOM_AUT: for sg in the Galois group of l over the    *)
(* rationals, acting on Laurent series over l coefficientwise, and the base  *)
(* change automorphism base_change_aut l h f0 s0 (FLT/jonehecke.ml) of an    *)
(* automorphism s0 of f0, the two maps commute on laurent_base_change.       *)
(* Proof: both composites are ring maps of the base change field that agree *)
(* on its generators (constants and the coefficient image of f0), so they   *)
(* agree on the generated subfield (RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_-    *)
(* GENERATED); the coefficient map preserves the base change since it is a  *)
(* monomorphism mapping the generators into themselves.                      *)
(* Numeral priority: real, pinned after the needs; the                       *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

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
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "FLT/modcurve_basechangegal.ml";;

type_invention_error := true;;

let modcurve_arithgeomaut_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The arithmetic automorphism (sg acting on coefficients) commutes with the *)
(* geometric automorphism base_change_aut l h f0 s0 on the base change.      *)
(* ------------------------------------------------------------------------- *)

let ARITHMETIC_RING_AUT_GEOM_AUT = prove
 (`!(l:B ring) (h:real->B)
    (f0:(((1->num)->real)#((1->num)->real)->bool)ring) (sg:B->B) s0 x.
        field l /\ ring_homomorphism(rational_field,l) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        sg IN group_carrier(galois_group(rational_field,l) h) /\
        ring_automorphism
          (subring_generated (laurent_field rational_field)
                             (ring_carrier f0)) s0 /\
        x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
        ==> laurent_coeffmap (l,l) sg (base_change_aut l h f0 s0 x) =
            base_change_aut l h f0 s0 (laurent_coeffmap (l,l) sg x)`,
  REWRITE_TAC[IN_GALOIS_GROUP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
    `s0:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
   BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP; is_base_change_aut_of] THEN
  UNDISCH_TAC
   `(x:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(laurent_base_change (rational_field,l) (h:real->B) f0)` THEN
  REWRITE_TAC[laurent_base_change] THEN
  ABBREV_TAC
   `X = IMAGE (laurent_const (l:B ring)) (ring_carrier l) UNION
        IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
              (ring_carrier
                (f0:(((1->num)->real)#((1->num)->real)->bool)ring))` THEN
  ABBREV_TAC `bb = subfield_generated (laurent_field (l:B ring)) X` THEN
  ABBREV_TAC `s = base_change_aut (l:B ring) (h:real->B) f0 s0` THEN
  ABBREV_TAC `t = laurent_coeffmap (l,l) (sg:B->B)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier l ==> sg c IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field(l:B ring),laurent_field l) t`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(bb:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bb" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f0
        ==> y IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f0
        ==> (s0:(((1->num)->real)#((1->num)->real)->bool)->
                (((1->num)->real)#((1->num)->real)->bool)) y IN
            ring_carrier f0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`;
      `ring_carrier
        (f0:(((1->num)->real)#((1->num)->real)->bool)ring)`]
     CARRIER_SUBRING_GENERATED_SUBRING) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subfield_of]; DISCH_TAC] THEN
    UNDISCH_TAC
     `ring_automorphism
       (subring_generated (laurent_field rational_field)
         (ring_carrier
           (f0:(((1->num)->real)#((1->num)->real)->bool)ring)))
       (s0:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool))` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_endomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l
        ==> (t:(((1->num)->B)#((1->num)->B)->bool)->
               (((1->num)->B)#((1->num)->B)->bool))
            (laurent_const l c) = laurent_const (l:B ring) (sg c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Local copy of chartringspan.ml LAURENT_COEFFMAP_FIXED_COMPOSE. *)
  SUBGOAL_THEN
   `!y. y IN ring_carrier f0
        ==> (t:(((1->num)->B)#((1->num)->B)->bool)->
               (((1->num)->B)#((1->num)->B)->bool))
            (laurent_coeffmap (rational_field,l) h y) =
            laurent_coeffmap (rational_field,l) (h:real->B) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `y IN ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
                   `y:((1->num)->real)#((1->num)->real)->bool`]
                  LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`;
                   `laurent_coeffmap (rational_field,l) (h:real->B) y`]
                  LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXPAND_TAC "t" THEN
    MATCH_MP_TAC(ISPEC `l:B ring` LAURENT_COEFF_EQ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
    ASM_SMT_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `X SUBSET ring_carrier(laurent_field(l:B ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[LAURENT_CONST; LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE t X SUBSET (X:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    REWRITE_TAC[IMAGE_UNION; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE t (ring_carrier bb) SUBSET
    ring_carrier(bb:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bb" THEN
    MP_TAC(ISPECL
     [`laurent_field(l:B ring)`; `laurent_field(l:B ring)`;
      `t:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `X:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL
       [`laurent_field(l:B ring)`; `laurent_field(l:B ring)`;
        `t:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field(l:B ring))`) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1; FIELD_NONTRIVIAL];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(bb,bb)
      (t:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`t:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_field(l:B ring)`; `laurent_field(l:B ring)`;
      `X:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `IMAGE t (ring_carrier bb) SUBSET
      ring_carrier(bb:(((1->num)->B)#((1->num)->B)->bool)ring)` THEN
    EXPAND_TAC "bb" THEN REWRITE_TAC[ring_homomorphism] THEN
    REWRITE_TAC(tl(CONJUNCTS SUBFIELD_GENERATED)) THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(bb,bb)
      (s:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(bb,bb)
      ((t:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) o s) /\
    ring_homomorphism(bb,bb)
      ((s:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) o t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN X
        ==> (t:(((1->num)->B)#((1->num)->B)->bool)->
               (((1->num)->B)#((1->num)->B)->bool)) (s z) = s (t z)`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated bb X =
    (bb:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bb" THEN REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o
     (s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`;
    `(s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o
     (t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`;
    `bb:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `bb:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `X:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[o_THM]);;

the_interface := modcurve_arithgeomaut_saved_interface;;
