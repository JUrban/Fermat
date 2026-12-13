(* ========================================================================= *)
(* Galois descent for stable subspaces of Laurent series: for a finite       *)
(* Galois extension l of Q, a finite-dimensional l-subspace V of l((q))      *)
(* that is stable under the coefficientwise Galois action has an l-basis     *)
(* of series with rational coefficients.                                     *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end, then the interface is        *)
(* restored.                                                                 *)
(* ========================================================================= *)

let laurentgaloisdescent_saved_interface = !the_interface;;

type_invention_error := false;;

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
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/curvebcnewplaces.ml";;
needs "FLT/galoisdescentbasis.ml";;

type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_FIXED_COEFFMAP_RATIONAL: for a Galois extension l of Q, a         *)
(* Laurent series over l fixed coefficientwise by every element of the       *)
(* Galois group is the image of a Laurent series over Q.                     *)
(* ------------------------------------------------------------------------- *)

let LAURENT_FIXED_COEFFMAP_RATIONAL = prove
 (`!(l:B ring) (h:real->B) f.
        galois_extension(rational_field,l) h /\
        f IN ring_carrier(laurent_field l) /\
        (!s. s IN group_carrier(galois_group(rational_field,l) h)
             ==> laurent_coeffmap (l,l) s f = f)
        ==> ?g. g IN ring_carrier(laurent_field rational_field) /\
                laurent_coeffmap (rational_field,l) h g = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `fixed_field l (group_carrier(galois_group(rational_field,l) h)) =
    IMAGE (h:real->B) (ring_carrier rational_field)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_EXTENSION_EQ_FIXED_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:B->B. ring_automorphism l s /\
             (!r. r IN ring_carrier rational_field ==> s((h:real->B) r) = h r)
             ==> (\x. if x IN ring_carrier l then s x else x) IN
                 group_carrier(galois_group(rational_field,l) h)`
  (LABEL_TAC "restr") THENL
   [X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
      REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
      EXISTS_TAC `\x. if x IN ring_carrier l then (g:B->B) x else x` THEN
      REWRITE_TAC[] THEN
      MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
         (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
       [`ring_homomorphism(l,l) (s:B->B)`;
        `ring_homomorphism(l,l) (g:B->B)`] THEN
      REPEAT CONJ_TAC THEN GEN_TAC THEN
      REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[]) THEN ASM_SMT_TAC[];
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `s:B->B` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_RANGE_OF_FIXED THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:B) IN fixed_field l (group_carrier(galois_group(rational_field,l) h))`
    MP_TAC THENL
     [REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t:B->B` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
      STRIP_TAC THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
  USE_THEN "restr" (MP_TAC o SPEC `s:B->B`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    GEN_REWRITE_RULE I [ring_automorphism]) THEN
  SUBGOAL_THEN
   `!i. (s:B->B)(laurent_coeff l i f) =
        laurent_coeff l i (laurent_coeffmap (l,l)
          (\x:B. if x IN ring_carrier l then s x else x) f)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
      `\x:B. if x IN ring_carrier l then (s:B->B) x else x`;
      `f:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP) THEN
    SIMP_TAC[LAURENT_COEFF_IN_CARRIER; ASSUME `field(l:B ring)`;
      ASSUME `(f:((1->num)->B)#((1->num)->B)->bool) IN
              ring_carrier(laurent_field l)`;
      ASSUME `ring_homomorphism(l,l)
               (\x:B. if x IN ring_carrier l then (s:B->B) x else x)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,l)
      (\x:B. if x IN ring_carrier l then (s:B->B) x else x) f = f`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `l:B ring` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_GALOIS_STABLE_SUBSPACE_RATIONAL_BASIS: a finite-dimensional       *)
(* l-subspace V of l((q)) (the span of a finite set) stable under the        *)
(* coefficientwise action of the Galois group of the finite Galois extension *)
(* l of Q has an l-basis of images of rational series. Via                   *)
(* MODULE_EXISTS_BASIS_FORALL_SEMILINEAR_APPLY_EQ_OF_ISGALOIS                *)
(* (FLT/galoisdescentbasis.ml) for the submodule V of the algebra module     *)
(* l((q)), with the action laurent_coeffmap (l,l) s.                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GALOIS_STABLE_SUBSPACE_RATIONAL_BASIS = prove
 (`!(l:B ring) (h:real->B) V.
        finite_extension(rational_field,l) h /\
        galois_extension(rational_field,l) h /\
        (?S0. FINITE S0 /\ S0 SUBSET ring_carrier(laurent_field l) /\
              ring_span (l,laurent_field l) (laurent_const l) S0 = V) /\
        (!s x. s IN group_carrier(galois_group(rational_field,l) h) /\
               x IN V
               ==> laurent_coeffmap (l,l) s x IN V)
        ==> ?Y. FINITE Y /\
                Y SUBSET ring_carrier(laurent_field rational_field) /\
                ring_independent (l,laurent_field l) (laurent_const l)
                 (IMAGE (laurent_coeffmap (rational_field,l) h) Y) /\
                ring_span (l,laurent_field l) (laurent_const l)
                 (IMAGE (laurent_coeffmap (rational_field,l) h) Y) = V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  SUBGOAL_THEN
   `submodule l (algebra_module (l,laurent_field l) (laurent_const l))
      (V:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    SIMP_TAC[GSYM MODULE_SPAN_ALGEBRA_MODULE; SUBMODULE_MODULE_SPAN;
             MODULE_ALGEBRA_MODULE; ASSUME
             `ring_homomorphism(l,laurent_field l) (laurent_const(l:B ring))`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(V:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
    ring_carrier(laurent_field l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[RING_SPAN_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(submodule_generated l
      (algebra_module (l,laurent_field l) (laurent_const l)) V)) =
    (V:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_ALGEBRA_MODULE;
                 MODULE_SPAN_EQ_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:B->B) z. ring_homomorphism(l,l) s /\
                 z IN ring_carrier(laurent_field l) /\
                 (!i. s(laurent_coeff l i z) = laurent_coeff l i z)
                 ==> laurent_coeffmap (l,l) s z = z`
  (LABEL_TAC "fixc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:B->B) t z. ring_homomorphism(l,l) s /\ ring_homomorphism(l,l) t /\
                   z IN ring_carrier(laurent_field l)
                   ==> laurent_coeffmap (l,l) (s o t) z =
                       laurent_coeffmap (l,l) s (laurent_coeffmap (l,l) t z)`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) ((s:B->B) o t)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real->B`; `rational_field`; `l:B ring`;
    `FST(submodule_generated l
      (algebra_module (l,laurent_field l) (laurent_const l))
      (V:(((1->num)->B)#((1->num)->B)->bool)->bool))`;
    `SND(submodule_generated l
      (algebra_module (l,laurent_field l) (laurent_const l))
      (V:(((1->num)->B)#((1->num)->B)->bool)->bool))`;
    `laurent_coeffmap (l:B ring,l)`]
   MODULE_EXISTS_BASIS_FORALL_SEMILINEAR_APPLY_EQ_OF_ISGALOIS) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_ALGEBRA_MODULE];
      REWRITE_TAC[finite_free_module] THEN
      MP_TAC(ISPECL
       [`ring_matroid (l,laurent_field l) (laurent_const (l:B ring))`;
        `S0:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       MATROID_SUBSET_CONTAINS_BASIS) THEN
      ASM_SIMP_TAC[RING_MATROID; RING_MATROID_INDEPENDENT] THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:(((1->num)->B)#((1->num)->B)->bool)->bool`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c0:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(c0:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET V`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_SPAN_SUPERSET; SUBSET_TRANS]; ALL_TAC] THEN
      ASM_SIMP_TAC[SUBMODULE_GENERATED_BASIS_EQ];
      X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(l,l) (s:B->B)` ASSUME_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_homomorphism(laurent_field l,laurent_field l)
          (laurent_coeffmap (l,l) (s:B->B))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBMODULE_GENERATED] THEN
      REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_NEG;
                    RING_HOMOMORPHISM_ADD; SUBSET];
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBMODULE_GENERATED; algebra_module] THEN
      MAP_EVERY X_GEN_TAC
       [`s:B->B`; `a:B`; `v:((1->num)->B)#((1->num)->B)->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(l,l) (s:B->B)` ASSUME_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(v:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field l)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_homomorphism(laurent_field l,laurent_field l)
          (laurent_coeffmap (l,l) (s:B->B))`
      (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                              LAURENT_COEFFMAP_CONST]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "fixc" MATCH_MP_TAC THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "comp" MATCH_MP_TAC THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; SUBSET];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `ring_carrier(l:B ring)` THEN
      ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_RING_CARRIER] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REPEAT STRIP_TAC THEN USE_THEN "fixc" MATCH_MP_TAC THEN
        ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
                      LAURENT_COEFF_IN_CARRIER; SUBSET]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET V`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`;
      `algebra_module (l,laurent_field l) (laurent_const (l:B ring))`;
      `V:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     SUBMODULE_GENERATED_OF_SUBMODULE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `module_basis l (submodule_generated l
        (algebra_module (l,laurent_field l) (laurent_const l)) V)
        (b:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
    UNDISCH_TAC
     `group_carrier(FST(submodule_generated l
        (algebra_module (l,laurent_field l) (laurent_const l)) V)) =
      (V:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
    ASM_REWRITE_TAC[module_basis] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `laurent_field(l:B ring)`; `laurent_const(l:B ring)`;
    `V:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `b:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   SUBMODULE_GENERATED_BASIS_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `{g | g IN ring_carrier(laurent_field rational_field) /\
         laurent_coeffmap (rational_field,l) (h:real->B) g IN b}` THEN
  SUBGOAL_THEN
   `IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
      {g | g IN ring_carrier(laurent_field rational_field) /\
           laurent_coeffmap (rational_field,l) h g IN b} = b`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                   `x:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_FIXED_COEFFMAP_RATIONAL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[LAURENT_COEFFMAP_INJECTIVE];
    SET_TAC[]]);;

prioritize_real();;

the_interface := laurentgaloisdescent_saved_interface;;
