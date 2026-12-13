(* ========================================================================= *)
(* Points of J_0(n) over an algebraic extension k of Q are defined over a    *)
(* finite extension of Q.                                                    *)
(* LAURENT_BASE_CHANGE_PIC0_FIXED: for a subfield f0 of the rational Laurent  *)
(* field whose base change to k is a curve over k, every Pic0 class of the    *)
(* base change is fixed by the coefficient action of each ring automorphism   *)
(* of k that fixes some L, a finite extension of Q in k: elements, places and *)
(* Pic0 classes are fixed by the automorphisms that fix a finite subset of k, *)
(* and a finite set of algebraic elements generates a finite extension of Q.  *)
(* The local lets QH498_FIX_ELEM, QH498_FIX_PLACE, QH498_FIX_PIC0 and        *)
(* QH498_FINITE_FIELD_OF_FINITE are copies of the local lets of              *)
(* LAURENT_BASE_CHANGE_PIC0_TORSION_FIXED (FLT/jonetorsion5.ml); the         *)
(* torsion hypothesis of that theorem is not needed here. No new             *)
(* definitions.                                                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;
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
needs "Multivariate/complex_field.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "100/perfect.ml";;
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
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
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
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_ffbar.ml";;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := true;;

let jzerofixfield_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Pic0 classes of a base change are defined over a finite extension          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_PIC0_FIXED =
  let QH498_FIX_ELEM = prove
   (`!(k:B ring) (h:real->B)
      (f0:(((1->num)->real)#((1->num)->real)->bool)ring) x.
       field k /\ ring_homomorphism(rational_field,k) h /\
       ring_carrier f0 SUBSET ring_carrier(laurent_field rational_field) /\
       x IN ring_carrier(laurent_base_change (rational_field,k) h f0)
       ==> ?b. FINITE b /\ b SUBSET ring_carrier k /\
               !sg. ring_automorphism k sg /\
                    (!r. r IN ring_carrier rational_field ==> sg(h r) = h r) /\
                    (!c. c IN b ==> sg c = c)
                    ==> laurent_coeffmap (k,k) sg x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[laurent_base_change] THEN
    SPEC_TAC(`x:((1->num)->B)#((1->num)->B)->bool`,
             `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN
    SUBGOAL_THEN `field(laurent_field(k:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!sg. ring_automorphism k sg
           ==> ring_homomorphism(k,k) (sg:B->B) /\
               ring_homomorphism(laurent_field k,laurent_field k)
                                (laurent_coeffmap (k,k) sg)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(k,k) (sg:B->B)` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms];
        ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN STRIP_TAC THENL
       [EXISTS_TAC `{x':B}` THEN
        ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING] THEN
        X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->B`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
        EXISTS_TAC `{}:B->bool` THEN
        REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
        X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->B`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `x' IN ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
         [ASM SET_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC(ISPEC `k:B ring` LAURENT_COEFF_EQ) THEN
        ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
        ASM_MESON_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD]];
      EXISTS_TAC `{}:B->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_0];
      EXISTS_TAC `{}:B->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_1];
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `laurent_coeffmap (k,k) (sg:B->B) x = x` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG];
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `laurent_coeffmap (k,k) (sg:B->B) x = x` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_INV; FIELD_UNIT];
      MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
                           `y:((1->num)->B)#((1->num)->B)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                        (X_CHOOSE_THEN `b':B->bool` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `b UNION b':B->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      X_GEN_TAC `sg:B->B` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      SUBGOAL_THEN `laurent_coeffmap (k,k) (sg:B->B) x = x /\
                    laurent_coeffmap (k,k) (sg:B->B) y = y` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_ADD];
      MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
                           `y:((1->num)->B)#((1->num)->B)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                        (X_CHOOSE_THEN `b':B->bool` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `b UNION b':B->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      X_GEN_TAC `sg:B->B` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      SUBGOAL_THEN `laurent_coeffmap (k,k) (sg:B->B) x = x /\
                    laurent_coeffmap (k,k) (sg:B->B) y = y` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]) in
  let QH498_FIX_PLACE = prove
   (`!(k:A ring) (l:B ring) (hk:A->B) (P:(A->A)->bool) (S:(A->A)->B->B) v.
       curve_over (k,l) hk /\ curve_place (k,l) hk v /\
       (!sg. P sg
             ==> ring_automorphism l (S sg) /\ ring_automorphism k sg /\
                 !c. c IN ring_carrier k ==> S sg (hk c) = hk (sg c)) /\
       (!x. x IN ring_carrier l
            ==> ?b. FINITE b /\ b SUBSET ring_carrier k /\
                    !sg. P sg /\ (!c. c IN b ==> sg c = c) ==> S sg x = x)
       ==> ?b. FINITE b /\ b SUBSET ring_carrier k /\
               !sg. P sg /\ (!c. c IN b ==> sg c = c) ==> IMAGE (S sg) v = v`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `bf:B->A->bool`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hk:A->B`; `v:B->bool`]
      CURVE_ORD_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ABBREV_TAC `W = {w | curve_place (k,l) (hk:A->B) w /\
                         ~(curve_ord l w (t:B) = &0)}` THEN
    SUBGOAL_THEN `FINITE(W:(B->bool)->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (t:B) = &1` THEN
        ASM_SIMP_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CURVE_OVER_IMP) THEN
      REWRITE_TAC[curve_has_principal_divisors] THEN
      DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support(d:(B->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; frag_support] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w:B->bool. w IN W ==> curve_place (k,l) (hk:A->B) w`
    ASSUME_TAC THENL [EXPAND_TAC "W" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. ?x. curve_place (k,l) (hk:A->B) w
              ==> x IN ring_carrier l /\ (~(w = v) ==> ~(x IN v <=> x IN w))`
    MP_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (hk:A->B) w` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      ASM_CASES_TAC `w:B->bool = v` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EXTENSION; NOT_FORALL_THM]) THEN
      DISCH_THEN(X_CHOOSE_TAC `x:B`) THEN EXISTS_TAC `x:B` THEN
      ASM SET_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `xf:(B->bool)->B` (LABEL_TAC "xf"))] THEN
    EXISTS_TAC `UNIONS (IMAGE (bf:B->A->bool) (t INSERT IMAGE
        (xf:(B->bool)->B) W))` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FORALL_IN_IMAGE;
                   FORALL_IN_INSERT] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE; FORALL_IN_INSERT] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `sg:A->A` THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; EXISTS_IN_INSERT] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_automorphism l ((S:(A->A)->B->B) sg) /\ ring_automorphism k
         (sg:A->A) /\
      (!c. c IN ring_carrier k ==> S sg ((hk:A->B) c) = hk (sg c))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(S:(A->A)->B->B) sg t = t` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:B->bool. w IN W ==> (S:(A->A)->B->B) sg (xf w) = xf w` ASSUME_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(xf:(B->bool)->B) w IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!c. c IN (bf:B->A->bool) (xf(w:B->bool)) ==> (sg:A->A) c =
          c`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k,l) (hk:A->B) (IMAGE ((S:(A->A)->B->B) sg)
        (v:B->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `sg:A->A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE ((S:(A->A)->B->B) sg) (v:B->bool) IN
        (W:(B->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hk:A->B`;
        `(S:(A->A)->B->B) sg`; `v:B->bool`; `t:B`] CURVE_ORD_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\
            (S:(A->A)->B->B) sg x = S sg y ==> x = y`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                    ring_monomorphism];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    ABBREV_TAC `u = IMAGE ((S:(A->A)->B->B) sg) (v:B->bool)` THEN
    USE_THEN "xf" (MP_TAC o SPEC `u:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(S:(A->A)->B->B) sg (xf(u:B->bool)) = xf u` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((xf:(B->bool)->B) u IN v <=> xf u IN u)` THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET]) in
  let QH498_FIX_PIC0 = prove
   (`!(k:A ring) (l:B ring) (hk:A->B) (P:(A->A)->bool) (S:(A->A)->B->B) y.
       field_extension (k,l) hk /\ curve_over (k,l) hk /\
       (!sg. P sg
             ==> ring_automorphism l (S sg) /\ ring_automorphism k sg /\
                 !c. c IN ring_carrier k ==> S sg (hk c) = hk (sg c)) /\
       (!x. x IN ring_carrier l
            ==> ?b. FINITE b /\ b SUBSET ring_carrier k /\
                    !sg. P sg /\ (!c. c IN b ==> sg c = c) ==> S sg x = x) /\
       y IN group_carrier(curve_pic0 (k,l) hk)
       ==> ?b. FINITE b /\ b SUBSET ring_carrier k /\
               !sg. P sg /\ (!c. c IN b ==> sg c = c)
                    ==> IMAGE (frag_extend (frag_of o IMAGE (S sg))) y = y`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    UNDISCH_TAC `y IN group_carrier(curve_pic0 (k,l) (hk:A->B))` THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!w. ?b. curve_place (k,l) (hk:A->B) w
              ==> FINITE b /\ b SUBSET ring_carrier k /\
                  !sg. P sg /\ (!c. c IN b ==> sg c = c)
                       ==> IMAGE ((S:(A->A)->B->B) sg) w = w`
    MP_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (hk:A->B) w` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC QH498_FIX_PLACE THEN EXISTS_TAC `l:B ring` THEN
      EXISTS_TAC `hk:A->B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `bp:(B->bool)->A->bool`)] THEN
    SUBGOAL_THEN
     `frag_support d SUBSET {w | curve_place (k,l) (hk:A->B) w}` ASSUME_TAC
    THENL
     [UNDISCH_TAC
       `d IN group_carrier(free_abelian_group
              {w | curve_place (k,l) (hk:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    EXISTS_TAC `UNIONS (IMAGE (bp:(B->bool)->A->bool) (frag_support d))` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_FRAG_SUPPORT; FORALL_IN_IMAGE] THEN
      ASM SET_TAC[];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `sg:A->A` THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_automorphism l ((S:(A->A)->B->B) sg) /\ ring_automorphism k
         (sg:A->A) /\
      (!c. c IN ring_carrier k ==> S sg ((hk:A->B) c) = hk (sg c))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_extend (frag_of o IMAGE ((S:(A->A)->B->B) sg)) d = d`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
      MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `w:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (hk:A->B) w` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hk:A->B`;
      `(S:(A->A)->B->B) sg`; `sg:A->A`; `d:(B->bool)frag`]
      CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[]) in
  let QH498_FINITE_FIELD_OF_FINITE = prove
   (`!(k:B ring) (h:real->B) b.
       algebraic_extension (rational_field,k) h /\
       FINITE b /\ b SUBSET ring_carrier k
       ==> ?L. L subfield_of k /\
               IMAGE h (ring_carrier rational_field) SUBSET L /\ b SUBSET L /\
               finite_extension (rational_field,subring_generated k L) h`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `g = IMAGE (h:real->B) (ring_carrier rational_field) UNION b`
        THEN
    EXISTS_TAC `ring_carrier(subring_generated k (g:B->bool))` THEN
    SUBGOAL_THEN
     `finite_extension (rational_field,subring_generated k (g:B->bool)) h`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      MATCH_MP_TAC FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION THEN
      ASM_SMT_TAC[algebraic_extension; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->bool) SUBSET ring_carrier(subring_generated k g)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
      EXPAND_TAC "g" THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
      ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism;
                    ring_homomorphism];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[subfield_of; SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
      ASM_SMT_TAC[finite_extension; field_extension];
      EXPAND_TAC "g" THEN UNDISCH_TAC
       `(g:B->bool) SUBSET ring_carrier(subring_generated k g)` THEN
      EXPAND_TAC "g" THEN SET_TAC[];
      EXPAND_TAC "g" THEN UNDISCH_TAC
       `(g:B->bool) SUBSET ring_carrier(subring_generated k g)` THEN
      EXPAND_TAC "g" THEN SET_TAC[]]) in
 prove
 (`!(k:B ring) (h:real->B)
    (f0:(((1->num)->real)#((1->num)->real)->bool)ring) c.
     algebraic_extension (rational_field,k) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     field_extension (k,laurent_base_change (rational_field,k) h f0)
         (laurent_const k) /\
     curve_over (k,laurent_base_change (rational_field,k) h f0)
         (laurent_const k) /\
     c IN group_carrier(curve_pic0 (k,laurent_base_change
              (rational_field,k) h f0) (laurent_const k))
     ==> ?L. L subfield_of k /\
             IMAGE h (ring_carrier rational_field) SUBSET L /\
             finite_extension (rational_field,subring_generated k L) h /\
             !sg. ring_automorphism k sg /\ (!x. x IN L ==> sg x = x)
                  ==> IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) c = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ ring_homomorphism(rational_field,k) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `laurent_base_change (rational_field,k:B ring)
      (h:real->B) (f0:(((1->num)->real)#((1->num)->real)->bool)ring)`;
    `laurent_const (k:B ring)`;
    `\sg:B->B. ring_automorphism k sg /\
               (!r. r IN ring_carrier rational_field ==> sg(h r) = h r)`;
    `\sg:B->B. laurent_coeffmap (k,k) sg`;
    `c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
    QH498_FIX_PIC0) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
      ASM_SMT_TAC[ring_automorphism; ring_isomorphism;
                    ring_isomorphisms];
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
        `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
        `x:((1->num)->B)#((1->num)->B)->bool`]
        QH498_FIX_ELEM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subfield_of; subring_of];
        REWRITE_TAC[GSYM CONJ_ASSOC]]];
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `b:B->bool`]
    QH498_FINITE_FIELD_OF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier rational_field ==> (sg:B->B)(h r) = h r`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for J_0(n)                                                    *)
(* ------------------------------------------------------------------------- *)

(* k any algebraic extension of Q via h; every ring automorphism of k fixing *)
(* L fixes the class c.                                                      *)
let JZERO_EXISTS_FINITE_FIXING_FIELD = prove
 (`!(k:B ring) (h:real->B) n c.
     algebraic_extension (rational_field,k) h /\ ~(n = 0) /\
     c IN group_carrier(jzero k h n)
     ==> ?L. L subfield_of k /\
             IMAGE h (ring_carrier rational_field) SUBSET L /\
             finite_extension (rational_field,subring_generated k L) h /\
             !sg. ring_automorphism k sg /\ (!x. x IN L ==> sg x = x)
                  ==> IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) c = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ ring_homomorphism(rational_field,k) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `x0_function_field_full rational_field n`;
                 `c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
    LAURENT_BASE_CHANGE_PIC0_FIXED) THEN
  REWRITE_TAC[GSYM modular_function_field_bar; GSYM jzero] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
               CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

the_interface := jzerofixfield_saved_interface;;
