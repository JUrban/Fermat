(* ========================================================================= *)
(* The Galois stabilizer of a point of the Jacobian J0 of the full modular   *)
(* curve is open: for a field k with a homomorphism h from the rationals,    *)
(* every element of the base change of a subfield of the rational Laurent    *)
(* field is fixed by the automorphisms of k fixing a finite subset of k,     *)
(* hence so is every place (a uniformizer and separating functions) and      *)
(* every degree-zero divisor class, and the stabilizer of a class is an open *)
(* subgroup of the Galois group in the Krull topology.                       *)
(* ========================================================================= *)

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

let jzeroopenstab_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Every element of the base change to k of a subfield f0 of the rational    *)
(* Laurent field is fixed by the coefficient maps of the ring automorphisms  *)
(* of k that fix some finite subset of k.                                    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_FINITE_FIXING = prove
 (`!(k:B ring) (h:real->B) f0 z.
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        z IN ring_carrier(laurent_base_change (rational_field,k) h f0)
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !sg. ring_automorphism k sg /\ (!c. c IN s ==> sg c = c)
                     ==> laurent_coeffmap (k,k) sg z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(laurent_base_change (rational_field,k) (h:real->B) f0)
    SUBSET
    {z | z IN ring_carrier(laurent_field k) /\
         ?s. FINITE s /\ s SUBSET ring_carrier k /\
             !sg. ring_automorphism k sg /\ (!c. c IN s ==> sg c = c)
                  ==> laurent_coeffmap (k,k) sg z = z}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `z:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `!sg. ring_automorphism k sg ==> ring_homomorphism(k:B ring,k) sg`
  ASSUME_TAC THENL
   [MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. ring_automorphism k sg
         ==> ring_homomorphism(laurent_field k,laurent_field k)
                              (laurent_coeffmap (k:B ring,k) sg)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
  REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `{c:B}` THEN
      ASM_SIMP_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
      X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `sg:B->B`; `c:B`]
        LAURENT_COEFFMAP_CONST) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `x IN ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
       [ASM_SMT_TAC[subfield_of; subring_of; SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`;
                       `x:((1->num)->real)#((1->num)->real)->bool`]
          LAURENT_COEFFMAP) THEN
        ASM_SIMP_TAC[FIELD_RATIONAL_FIELD];
        EXISTS_TAC `{}:B->bool` THEN
        REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
        X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
        MATCH_MP_TAC LAURENT_ARITHMETIC_GALOIS_COEFFEMB THEN
        EXISTS_TAC `f0:((((1->num)->real)#((1->num)->real)->bool)ring)` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[subring_of] THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[IN_ELIM_THM] THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[RING_0] THEN EXISTS_TAC `{}:B->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    REWRITE_TAC[RING_1] THEN EXISTS_TAC `{}:B->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `s1:B->bool`)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `s1:B->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(laurent_field k,laurent_field k)
                       (laurent_coeffmap (k:B ring,k) sg)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
                         `y:((1->num)->B)#((1->num)->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `s1:B->bool`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `s2:B->bool`))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `s1 UNION s2:B->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; IN_UNION] THEN
    X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(laurent_field k,laurent_field k)
                       (laurent_coeffmap (k:B ring,k) sg)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
                         `y:((1->num)->B)#((1->num)->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `s1:B->bool`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `s2:B->bool`))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `s1 UNION s2:B->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; IN_UNION] THEN
    X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(laurent_field k,laurent_field k)
                       (laurent_coeffmap (k:B ring,k) sg)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `s1:B->bool`)) THEN
    ASM_SIMP_TAC[RING_INV] THEN EXISTS_TAC `s1:B->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(laurent_field k,laurent_field k)
                       (laurent_coeffmap (k:B ring,k) sg)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x = ring_0(laurent_field(k:B ring))` THENL
     [ASM_REWRITE_TAC[RING_INV_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th;
                                       FIELD_UNIT]) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A place w of a curve with principal divisors is fixed by every semilinear *)
(* ring automorphism that fixes a suitable finite set of functions: a        *)
(* uniformizer at w and, for each other zero v of it, one function in        *)
(* exactly one of w and v.                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_IMAGE_EQ_OF_FINITE_FIXING = prove
 (`!k l (h:A->B) w.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        curve_place (k,l) h w
        ==> ?xs. FINITE xs /\ xs SUBSET ring_carrier l /\
                 !s t. ring_automorphism l s /\ ring_automorphism k t /\
                       (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
                       (!x. x IN xs ==> s x = x)
                       ==> IMAGE s w = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!v. curve_place (k,l) (h:A->B) v ==> v SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`curve_uniformizer l (w:B->bool)`,`u:B`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l (w:B->bool) u = &1` THEN
    ASM_REWRITE_TAC[curve_ord] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `Z = {v | curve_place (k,l) (h:A->B) v /\ &0 < curve_ord l v u /\
             ~(v = w)}` THEN
  SUBGOAL_THEN `FINITE (Z:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    ASM_SMT_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. !v. v IN Z
            ==> (g:(B->bool)->B) v IN ring_carrier l /\
                (g v IN w <=> ~(g v IN v))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `v:B->bool` THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier l` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(v:B->bool = w)` THEN UNDISCH_TAC
     `(w:B->bool) SUBSET ring_carrier l` THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(u:B) INSERT IMAGE (g:(B->bool)->B) Z` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; INSERT_SUBSET] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:B->B`; `t:A->A`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s:B->B) w)` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l (IMAGE (s:B->B) w) u = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `w:B->bool`;
                   `u:B`] CURVE_ORD_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `IMAGE (s:B->B) w = w` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (s:B->B) w IN Z` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. x IN ring_carrier l /\ (x IN w <=> ~(x IN IMAGE (s:B->B) w)) /\
        s x = x`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(g:(B->bool)->B) (IMAGE (s:B->B) w)` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. y IN ring_carrier l /\ z IN ring_carrier l /\ (s:B->B) y = s z
          ==> y = z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                  ring_monomorphism];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN IMAGE (s:B->B) w` MP_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hence a place of the base change is fixed by the coefficient maps of the  *)
(* automorphisms of k that fix some finite subset of k, and so is every      *)
(* degree-zero divisor class.                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_PLACE_FINITE_FIXING = prove
 (`!(k:B ring) (h:real->B) f0 w.
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        field_extension (k,laurent_base_change (rational_field,k) h f0)
                        (laurent_const k) /\
        curve_has_principal_divisors
         (k,laurent_base_change (rational_field,k) h f0) (laurent_const k) /\
        curve_place (k,laurent_base_change (rational_field,k) h f0)
                    (laurent_const k) w
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !sg. ring_automorphism k sg /\ (!c. c IN s ==> sg c = c)
                     ==> IMAGE (laurent_coeffmap (k,k) sg) w = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `laurent_base_change (rational_field,k) (h:real->B) f0`;
    `laurent_const (k:B ring)`; `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   CURVE_PLACE_IMAGE_EQ_OF_FINITE_FIXING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?S. !x. x IN xs
            ==> FINITE ((S:(((1->num)->B)#((1->num)->B)->bool)->B->bool) x) /\
                S x SUBSET ring_carrier k /\
                !sg. ring_automorphism k sg /\ (!c. c IN S x ==> sg c = c)
                     ==> laurent_coeffmap (k,k) sg x = x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_FINITE_FIXING THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS (IMAGE (S:(((1->num)->B)#((1->num)->B)->bool)->B->bool) xs)` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; UNIONS_SUBSET] THEN
  X_GEN_TAC `sg:B->B` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `sg:B->B` THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM] THEN
  TRY(CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]]) THEN
  X_GEN_TAC `c:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN ASM_REWRITE_TAC[]);;

let LAURENT_BASE_CHANGE_PIC0_FINITE_FIXING = prove
 (`!(k:B ring) (h:real->B) f0 y.
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        field_extension (k,laurent_base_change (rational_field,k) h f0)
                        (laurent_const k) /\
        curve_has_principal_divisors
         (k,laurent_base_change (rational_field,k) h f0) (laurent_const k) /\
        y IN group_carrier
              (curve_pic0 (k,laurent_base_change (rational_field,k) h f0)
                          (laurent_const k))
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !sg. ring_automorphism k sg /\ (!c. c IN s ==> sg c = c)
                     ==> IMAGE (frag_extend
                                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                               y = y`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = laurent_base_change (rational_field,k) (h:real->B) f0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (L:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  UNDISCH_TAC
   `y IN group_carrier(curve_pic0 (k:B ring,L) (laurent_const k))` THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d ==> curve_place (k:B ring,L) (laurent_const k) w`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier(free_abelian_group
        {w | curve_place (k:B ring,L) (laurent_const k) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?S. !w. w IN frag_support d
            ==> FINITE ((S:((((1->num)->B)#((1->num)->B)->bool)->bool)->B->bool)
                        w) /\
                S w SUBSET ring_carrier k /\
                !sg. ring_automorphism k sg /\ (!c. c IN S w ==> sg c = c)
                     ==> IMAGE (laurent_coeffmap (k,k) sg) w = w`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN EXPAND_TAC "L" THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_PLACE_FINITE_FIXING THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS (IMAGE (S:((((1->num)->B)#((1->num)->B)->bool)->bool)->B->bool)
                  (frag_support d))` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; UNIONS_SUBSET;
               FINITE_FRAG_SUPPORT] THEN
  X_GEN_TAC `sg:B->B` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism L (laurent_coeffmap (k:B ring,k) sg)`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k:B ring)`; `laurent_coeffmap (k:B ring,k) sg`;
    `sg:B->B`; `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_PIC0_IMAGE_COSET) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group of k over the rationals acts on the degree-zero Picard   *)
(* group of the base change by the coefficient maps (acting on places by     *)
(* IMAGE), and the stabilizer of a class is open in the Krull topology.      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_PIC0_GALOIS_ACTION = prove
 (`!(k:B ring) (h:real->B) f0.
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        field_extension (k,laurent_base_change (rational_field,k) h f0)
                        (laurent_const k)
        ==> group_action (galois_group(rational_field,k) h)
             (group_carrier
               (curve_pic0 (k,laurent_base_change (rational_field,k) h f0)
                           (laurent_const k)))
             (\sg. IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = laurent_base_change (rational_field,k) (h:real->B) f0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (L:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k:B ring,L) (laurent_const k) w
        ==> w SUBSET ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(L:(((1->num)->B)#((1->num)->B)->bool)ring)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[curve_place; valuation_subring; subring_of];
      EXPAND_TAC "L" THEN REWRITE_TAC[laurent_base_change] THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k:B ring,k) I z = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap; I_THM] THEN
    ASM_SIMP_TAC[LAURENT_OF_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s1 s2 z. ring_homomorphism(k,k) s1 /\ ring_homomorphism(k,k) s2 /\
              z IN ring_carrier(laurent_field k)
              ==> laurent_coeffmap (k:B ring,k) (s1 o s2) z =
                  laurent_coeffmap (k,k) s1 (laurent_coeffmap (k,k) s2 z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `s2:B->B`;
                   `z:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[laurent_coeffmap] THEN ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x. y IN group_carrier(curve_pic0 (k:B ring,L) (laurent_const k)) /\
          x IN y
          ==> x IN group_carrier(free_abelian_group
                     {w | curve_place (k,L) (laurent_const k) w})`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
        STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[]
      THEN
        SPEC_TAC(`x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`,`x:((((1->
          num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RIGHT_COSET THEN
    ASM_REWRITE_TAC[curve_principal_divisors] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x w. x IN group_carrier(free_abelian_group
                 {w | curve_place (k:B ring,L) (laurent_const k) w}) /\
          w IN frag_support x
          ==> w SUBSET ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[group_action; GALOIS_GROUP; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`sg:B->B`;
     `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k:B ring)`; `laurent_coeffmap (k:B ring,k) sg`;
      `sg:B->B`] CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
    SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN EXPAND_TAC "L" THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN y
          ==> frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) I))
                          x = x`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
    DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `w SUBSET ring_carrier(laurent_field(k:B ring))` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `!z. z IN ring_carrier(laurent_field k)
          ==> laurent_coeffmap (k:B ring,k) I z = z` THEN
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!f w:A->bool. (!z. z IN w ==> f z = z) ==> IMAGE f w = w`) THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`g1:B->B`; `g2:B->B`;
      `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k:B ring,k) g1 /\ ring_homomorphism(k,k) g2`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ONCE_REWRITE_TAC[GSYM(REWRITE_RULE[FUN_EQ_THM; o_THM]
      FRAG_EXTEND_IMAGE_COMPOSE)] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `w SUBSET ring_carrier(laurent_field(k:B ring))` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE; o_THM] THEN
    ASM_SMT_TAC[]]);;

let LAURENT_BASE_CHANGE_PIC0_OPEN_STABILIZER = prove
 (`!(k:B ring) (h:real->B) f0 y.
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        field_extension (k,laurent_base_change (rational_field,k) h f0)
                        (laurent_const k) /\
        curve_has_principal_divisors
         (k,laurent_base_change (rational_field,k) h f0) (laurent_const k) /\
        y IN group_carrier
              (curve_pic0 (k,laurent_base_change (rational_field,k) h f0)
                          (laurent_const k))
        ==> open_in (krull_topology(rational_field,k) h)
             {sg | sg IN group_carrier(galois_group(rational_field,k) h) /\
                   IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) y =
                   y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `f0:((((1->num)->real)#((1->num)->real)->bool)ring)`;
                 `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
    LAURENT_BASE_CHANGE_PIC0_FINITE_FIXING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `f0:((((1->num)->real)#((1->num)->real)->bool)ring)`]
    LAURENT_BASE_CHANGE_PIC0_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] SUBGROUP_OF_GROUP_STABILIZER)) THEN
  ASM_REWRITE_TAC[group_stabilizer] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[OPEN_IN_KRULL_TOPOLOGY_SUBGROUP] THEN
  EXISTS_TAC `s:B->bool` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; GALOIS_GROUP] THEN
  X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The stabilizer of a point of J0 under the Galois group is open.           *)
(* ------------------------------------------------------------------------- *)

(* The stabilizer of y is open (Krull topology): k any field with a          *)
(* homomorphism h from the rationals, y IN group_carrier(jzero k h n), the   *)
(* Galois group galois_group(rational_field,k) h with krull_topology, acting *)
(* by sg |-> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)     *)
(* sg))) as in FLT/jzerohecke.ml.                                            *)
let JZERO_IS_OPEN_STABILIZER = prove
 (`!(k:B ring) (h:real->B) n y.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
        y IN group_carrier(jzero k h n)
        ==> open_in (krull_topology(rational_field,k) h)
             {sg | sg IN group_carrier(galois_group(rational_field,k) h) /\
                   IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) y =
                   y}`,
  REWRITE_TAC[jzero] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_PIC0_OPEN_STABILIZER THEN
  EXISTS_TAC `x0_function_field_full rational_field n` THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
               MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

the_interface := jzeroopenstab_saved_interface;;
