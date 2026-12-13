(* ========================================================================= *)
(* Arithmetic Galois descent for degree-zero classes on J_0(N): for a        *)
(* subgroup H of the absolute Galois group of k over the rationals and a     *)
(* class x of jzero k h n fixed by every element of H there is a degree-     *)
(* zero divisor d of the modular curve fixed by every element of H whose     *)
(* class is x. The proof normalizes the principal divisors s(D) - D (leading *)
(* coefficient 1), checks the cocycle identity by comparing orders and       *)
(* leading coefficients at the cusp infinity, and applies Hilbert 90 in a    *)
(* finite-index form (a coboundary of a cocycle that is trivial on a finite- *)
(* index subgroup), with the finite-index subgroup given by the              *)
(* automorphisms that fix the finitely many coefficients that determine D.   *)
(* ========================================================================= *)

let jzerogaloisrep_saved_interface = !the_interface;;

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
needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_real();;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
needs "FLT/curvefinitefield.ml";;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
prioritize_complex();;
needs "FLT/modcurve_x1.ml";;
needs "FLT/modcurve_ffbar.ml";;
needs "FLT/jzeroopenstab.ml";;
type_invention_error := false;;
prioritize_real();;
needs "FLT/curveweilpair.ml";;
needs "FLT/modcurve_cuspinftybar.ml";;
needs "FLT/modcurve_sharpmonic.ml";;
needs "Library/ringtheory_lemmas.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Transversals and Hilbert 90 for a cocycle trivial on a subgroup           *)
(* ------------------------------------------------------------------------- *)

(* A finite set of left cosets of a subgroup N has a finite transversal.     *)
let LEFT_TRANSVERSAL_EXISTS_FINITE = prove
 (`!(G:A group) N.
        N subgroup_of G /\
        FINITE(IMAGE (\x. left_coset G x N) (group_carrier G))
        ==> ?R. FINITE R /\ R SUBSET group_carrier G /\
                (!x. x IN group_carrier G
                     ==> ?j. j IN R /\ group_mul G (group_inv G j) x IN N) /\
                (!i j. i IN R /\ j IN R /\
                       group_mul G (group_inv G i) j IN N
                       ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\C:A->bool. @r. r IN C)
                    (IMAGE (\x. left_coset G x N) (group_carrier G))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN `(N:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> (@r. r IN left_coset G x N) IN left_coset G x N /\
              (@r. r IN left_coset G x N) IN group_carrier G /\
              group_mul G (group_inv G x) (@r. r IN left_coset G x N) IN N`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_LEFT_COSET_SELF];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_MUL; SUBSET];
      ASM_MESON_TAC[IN_LEFT_COSET]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; EXISTS_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (@r. r IN left_coset G x N)) (x:A) =
      group_inv G (group_mul G (group_inv G x) (@r. r IN left_coset G x N))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
      ASM_MESON_TAC[IN_SUBGROUP_INV]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    DISCH_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:A`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `left_coset (G:A group) (@r. r IN left_coset G (x:A) N)
        N` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LEFT_COSET_EQ]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `left_coset (G:A group) (@r. r IN left_coset G (y:A) N)
        N` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LEFT_COSET_EQ]; ALL_TAC] THEN
    ASM_MESON_TAC[LEFT_COSET_EQ]]);;

(* Hilbert 90 in finite-index form: a multiplicative cocycle c of a group G  *)
(* acting by field automorphisms on l, trivial on a subgroup N of finite     *)
(* index whose fixed elements separate the cosets of N, is a coboundary: c x *)
(* = act x b / b for some nonzero b. The proof uses Artin independence of    *)
(* characters (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT) on a finite            *)
(* transversal instead of the fixed field of N.                              *)
let HILBERT_90_FINITE_INDEX = prove
 (`!(G:A group) N (l:B ring) act c.
        field l /\ N subgroup_of G /\
        FINITE(IMAGE (\x. left_coset G x N) (group_carrier G)) /\
        (!x. x IN group_carrier G ==> ring_automorphism l (act x)) /\
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN ring_carrier l
                 ==> act (group_mul G x y) z = act x (act y z)) /\
        (!x. x IN group_carrier G
             ==> c x IN ring_carrier l /\ ~(c x = ring_0 l)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> c(group_mul G x y) = ring_mul l (c x) (act x (c y))) /\
        (!t. t IN N ==> c t = ring_1 l) /\
        (!x. x IN group_carrier G /\ ~(x IN N)
             ==> ?z. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                     (!t. t IN N ==> act t z = z) /\ ~(act x z = z))
        ==> ?b. b IN ring_carrier l /\ ~(b = ring_0 l) /\
                !x. x IN group_carrier G
                    ==> act x b = ring_mul l (c x) b`,
  let glem = prove
   (`!G x y:A. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G x (group_mul G (group_inv G x) y) = y /\
                   group_mul G (group_inv G x) (group_mul G x y) = y`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV;
             GROUP_MUL_LID]) in
  let flem = prove
   (`!l a b:B. field l /\ a IN ring_carrier l /\ ~(a = ring_0 l) /\
               b IN ring_carrier l /\ ~(b = ring_0 l)
               ==> ring_inv l (ring_mul l (ring_inv l a) b) =
                   ring_mul l a (ring_inv l b)`,
    FIELD_TAC) in
  let flem2 = prove
   (`!l a b u w:B.
        field l /\ a IN ring_carrier l /\ ~(a = ring_0 l) /\
        u IN ring_carrier l /\ w IN ring_carrier l /\ b = ring_mul l a u
        ==> ring_mul l u w = ring_mul l (ring_inv l a) (ring_mul l b w)`,
    let flem3 = prove
     (`!l a u w:B.
          field l /\ a IN ring_carrier l /\ ~(a = ring_0 l) /\
          u IN ring_carrier l /\ w IN ring_carrier l
          ==> ring_mul l u w =
              ring_mul l (ring_inv l a) (ring_mul l (ring_mul l a u) w)`,
      FIELD_TAC) in
    MESON_TAC[flem3]) in
  let pick2 = check (fun th -> length(fst(strip_forall(concl th))) = 2 &&
                     can (find_term ((=) `ring_mul (l:B ring)`)) (concl th))
  and pick3 = check (fun th -> length(fst(strip_forall(concl th))) = 3) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(N:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> ring_homomorphism(l,l) ((act:A->B->B) x) /\
            (!u v. u IN ring_carrier l /\ v IN ring_carrier l /\
                   act x u = act x v ==> u = v)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_automorphism l ((act:A->B->B) x)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier G /\ z IN ring_carrier l
          ==> (act:A->B->B) x z IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `N:A->bool`] LEFT_TRANSVERSAL_EXISTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `S = {z | z IN ring_carrier l /\ ~(z = ring_0 l) /\
             !t. t IN N ==> (act:A->B->B) t z = z}` THEN
  SUBGOAL_THEN `S subgroup_of unit_group(l:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[ASSUME `field(l:B ring)`; FIELD_UNIT; RING_1; RING_MUL; RING_INV;
             FIELD_INV_EQ_0; FIELD_MUL_EQ_0; FIELD_NONTRIVIAL] THEN
    REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL;
                  FIELD_HOMOMORPHISM_INV; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN S /\
        ~(ring_sum l R (\i. ring_mul l (c i) ((act:A->B->B) i z)) =
          ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MESON[] `(?z:B. P z /\ ~Q z) <=> ~(!z. P z ==> Q z)`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`act:A->B->B`; `subgroup_generated (unit_group l) (S:B->bool)`;
      `l:B ring`; `R:A->bool`; `c:A->B`]
     GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT) THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (unit_group l) S) = (S:B->bool)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ ~c ==> ~(a ==> c)`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`i:A`; `j:A`] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `!x:A. x IN group_carrier G /\ ~(x IN N)
              ==> ?z:B. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                        (!t. t IN N ==> act t z = z) /\ ~(act x z = z)` THEN
      DISCH_THEN(MP_TAC o SPEC `group_mul G (group_inv G i) (j:A)`) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SUBSET]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `z:B` THEN CONJ_TAC THENL
       [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(act:A->B->B) j z =
        act i (act (group_mul G (group_inv G i) j) z)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `(j:A) = group_mul G i (group_mul G (group_inv G i) j)`
        (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
         [SUBGOAL_THEN `(i:A) IN group_carrier G /\ (j:A) IN group_carrier G`
          STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[glem]];
          ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SUBSET]];
        ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SUBSET]];
      ASM_SMT_TAC[SUBSET];
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
       `!x:A. x IN group_carrier G
              ==> ?j. j IN R /\ group_mul G (group_inv G j) x IN N` THEN
      DISCH_THEN(MP_TAC o SPEC `group_id G:A`) THEN REWRITE_TAC[GROUP_ID] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:A` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `j:A` THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = ring_sum l R (\i. ring_mul l (c i) ((act:A->B->B) i z))` THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (act:A->B->B) x b = ring_mul l (ring_inv l (c x)) b`
  (fun th -> ASSUME_TAC th THEN MP_TAC th) THENL
   [ALL_TAC;
    DISCH_TAC THEN
    EXISTS_TAC `ring_inv l b:B` THEN
    MP_TAC(ISPECL [`l:B ring`; `b:B`] FIELD_INV_EQ_0) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) ((act:A->B->B) x)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `(act:A->B->B) x`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(c:A->B) x IN ring_carrier l /\ ~(c x = ring_0 l)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN MATCH_MP_TAC flem THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ !t. t IN N ==> (act:A->B->B) t z = z`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:B) IN S` THEN EXPAND_TAC "S" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `p = \i. @j. j IN R /\
               group_mul G (group_inv G j) (group_mul G x i:A) IN N` THEN
  SUBGOAL_THEN
   `!i. i IN R
        ==> (p:A->A) i IN R /\
            group_mul G (group_inv G (p i)) (group_mul G x i:A) IN N`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN EXPAND_TAC "p" THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[GROUP_MUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i IN R /\ j IN R /\ (p:A->A) i = p j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:A`; `j:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`i:A`; `j:A`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:A`) THEN FIRST_ASSUM(MP_TAC o SPEC `j:A`) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `q = (p:A->A) j` THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(i:A) IN group_carrier G /\ (j:A) IN group_carrier G /\
                  (q:A) IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G i) (j:A) =
      group_mul G (group_inv G (group_mul G (group_inv G q) (group_mul G x i)))
                  (group_mul G (group_inv G q) (group_mul G x j))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL; GROUP_INV;
                   GSYM GROUP_MUL_ASSOC; glem];
      ASM_SMT_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (p:A->A) R = R` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `IMAGE (f:A->A) s SUBSET s /\ (!y. y IN s ==> ?x. x IN s /\ f x = y)
      ==> IMAGE f s = s`) THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A->bool`; `p:A->A`] SURJECTIVE_IFF_INJECTIVE) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN R
        ==> ring_mul l ((act:A->B->B) x (c i)) (act x (act i z)) =
            ring_mul l (ring_inv l (c x)) (ring_mul l (c(p i)) (act (p i) z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:A` o check (fun th ->
      can (find_term ((=) `p:A->A`)) (concl th) && is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1)) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `j = (p:A->A) i` THEN
    ABBREV_TAC `t = group_mul G (group_inv G j) (group_mul G x (i:A))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(i:A) IN group_carrier G /\ (j:A) IN group_carrier G /\
                  (t:A) IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G x (i:A) = group_mul G j t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN
      MP_TAC(ISPECL [`G:A group`; `j:A`; `group_mul G x (i:A)`] glem) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(act:A->B->B) t z = z /\ (c:A->B) t = ring_1 l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:A->B->B) j (ring_1 l) = ring_1 l /\
                  (c:A->B) j IN ring_carrier l /\ (c:A->B) x IN ring_carrier l
                      /\
                  ~(c x = ring_0 l) /\ (c:A->B) i IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:A->B->B) x ((c:A->B) i) IN ring_carrier l /\
                  (act:A->B->B) j z IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:A->B->B) x (act i z) = act j z` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(act:A->B->B) (group_mul G x i) z` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM(MATCH_MP_TAC o pick3) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS `(act:A->B->B) j (act t z)` THEN CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o pick3) THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->B) j = ring_mul l (c x) (act x (c i))` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(c:A->B) (group_mul G x i)` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS `ring_mul l ((c:A->B) j) (act j (c t))` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC RING_MUL_RID THEN FIRST_ASSUM ACCEPT_TAC;
          CONV_TAC SYM_CONV THEN FIRST_ASSUM(MATCH_MP_TAC o pick2) THEN
          ASM_REWRITE_TAC[]];
        FIRST_ASSUM(MATCH_MP_TAC o pick2) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC flem2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) ((act:A->B->B) x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "b" THEN
  MP_TAC(ISPECL
   [`\i. ring_mul l ((c:A->B) i) ((act:A->B->B) i z)`; `R:A->bool`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism(l,l) ((act:A->B->B) x)`))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l R (\i. ring_mul l (ring_inv l ((c:A->B) x))
                      (ring_mul l (c((p:A->A) i)) ((act:A->B->B) (p i) z)))`
                          THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) && can (find_term ((=) `ring_inv (l:B ring)`))
          (concl th)
         && can (find_term ((=) `p:A->A`)) (concl th)
      then MP_TAC(SPEC `i:A` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`(c:A->B) i`; `(act:A->B->B) i z`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(l,l) ((act:A->B->B) x)`))) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`;
    `\i. ring_mul l ((c:A->B) ((p:A->A) i)) ((act:A->B->B) (p i) z)`;
    `ring_inv l ((c:A->B) x)`; `R:A->bool`] RING_SUM_LMUL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `p:A->A`; `\j. ring_mul l ((c:A->B) j) ((act:A->B->B) j z)`;
    `R:A->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[]);;

(* The automorphisms in a Galois subgroup H that fix a finite subset s of an *)
(* algebraic extension form a subgroup of finite index in H.                 *)
let GALOIS_SUBGROUP_FIXING_FINITE_SET_FINITE_COSETS = prove
 (`!(h:A->B) k l H s.
        algebraic_extension(k,l) h /\ H subgroup_of galois_group(k,l) h /\
        FINITE s /\ s SUBSET ring_carrier l
        ==> {f | f IN H /\ !c. c IN s ==> f c = c} subgroup_of
            subgroup_generated (galois_group(k,l) h) H /\
            FINITE(IMAGE (\x. left_coset
                               (subgroup_generated (galois_group(k,l) h) H) x
                               {f | f IN H /\ !c. c IN s ==> f c = c}) H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = subgroup_generated (galois_group(k,l) (h:A->B)) H` THEN
  SUBGOAL_THEN
   `group_carrier G = (H:(B->B)->bool) /\ group_id G = I /\
    group_mul G = ((o):(B->B)->(B->B)->B->B) /\
    group_inv G = (inverse:(B->B)->B->B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ASSUME `H subgroup_of galois_group(k,l) (h:A->B)`] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H:(B->B)->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B->B. x IN H ==> x permutes ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `H subgroup_of galois_group(k,l) (h:A->B)` THEN
    SIMP_TAC[subgroup_of; GALOIS_GROUP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B->B. x IN H /\ y IN H ==> x o y IN H /\ inverse(x:B->B) IN H`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(I:B->B) IN H` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; I_THM; o_THM] THEN
    SIMP_TAC[] THEN ASM_SMT_TAC[PERMUTES_INVERSES; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B->B. x IN H
             ==> left_coset G x {f | f IN H /\ !c. c IN s ==> f c = c} =
                 {y | y IN H /\ !c. c IN s ==> y c = x c}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `y:B->B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:B->B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[o_THM];
      STRIP_TAC THEN EXISTS_TAC `inverse (x:B->B) o (y:B->B)` THEN
      ASM_SIMP_TAC[o_THM] THEN
      SUBGOAL_THEN `(x:B->B) permutes ring_carrier l` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[PERMUTES_INVERSES_o; PERMUTES_INVERSES; o_ASSOC; I_O_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\g:B->B. {y | y IN H /\ !c. c IN s ==> y c = g c})
          {g | (!c. c IN s ==>
                    g c IN UNIONS (IMAGE (\c. {f c | f IN
                       group_carrier(galois_group(k,l) (h:A->B))}) s)) /\
               (!c. ~(c IN s) ==> g c = ARB)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_ORBIT_FINITE THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `RESTRICTION s (x:B->B)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN EXISTS_TAC `c:B` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:B->B` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `H subgroup_of galois_group(k,l) (h:A->B)` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Laurent series: orders, leading coefficients and coefficient maps         *)
(* ------------------------------------------------------------------------- *)

(* The order of the unit Laurent series is zero.                             *)
let LAURENT_ORD_1 = prove
 (`!k:A ring. field k ==> laurent_ord k (ring_1(laurent_field k)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_1(laurent_field k) = laurent_const k (ring_1 k:A)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    ASM_SIMP_TAC[LAURENT_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_const k (ring_1 k:A)`] LAURENT_ORD) THEN
  ASM_SIMP_TAC[LAURENT_CONST; RING_1] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `ring_0(laurent_field k) = laurent_const k (ring_0 k:A)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0:int)`) THEN
    ASM_SIMP_TAC[LAURENT_CONST; RING_1; RING_0; FIELD_NONTRIVIAL];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* A coefficient map of a field homomorphism maps the leading coefficient of *)
(* a nonzero Laurent series to the leading coefficient of its image.         *)
let LAURENT_COEFFMAP_LEAD_COEFF = prove
 (`!(k:A ring) (k':B ring) (h:A->B) z.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        z IN ring_carrier(laurent_field k) /\ ~(z = ring_0(laurent_field k))
        ==> laurent_coeff k' (laurent_ord k' (laurent_coeffmap (k,k') h z))
                          (laurent_coeffmap (k,k') h z) =
            h(laurent_coeff k (laurent_ord k z) z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_ORD_COEFFMAP; LAURENT_COEFFMAP]);;

(* The orders of the image s x of x under a semilinear automorphism s of a   *)
(* function field are the multiplicities of the image divisor of the divisor *)
(* of x.                                                                     *)
let CURVE_ORD_IMAGE_DIVISOR = prove
 (`!k l (h:A->B) s t d x.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        x IN ring_carrier l /\
        (!w. curve_place (k,l) h w ==> curve_ord l w x = dest_frag d w)
        ==> !w. curve_place (k,l) h w
                ==> curve_ord l w (s x) =
                    dest_frag (frag_extend (frag_of o IMAGE s) d) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s':B->B) w)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`s:B->B`; `t:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `w = IMAGE (s:B->B) (IMAGE s' w)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `d:(B->bool)frag`; `IMAGE (s':B->B) w`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `IMAGE (s':B->B) w`; `x:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A divisor of the base change to k of a subfield of the rational Laurent   *)
(* field is fixed by the coefficient maps of the automorphisms of k that fix *)
(* a suitable finite subset of k.                                            *)
let LAURENT_BASE_CHANGE_DIVISOR_FINITE_FIXING = prove
 (`!(k:B ring) (h:real->B) f0 d.
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        field_extension (k,laurent_base_change (rational_field,k) h f0)
                        (laurent_const k) /\
        curve_has_principal_divisors
          (k,laurent_base_change (rational_field,k) h f0) (laurent_const k) /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place (k,laurent_base_change (rational_field,k) h f0)
                                 (laurent_const k) w})
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !sg. ring_automorphism k sg /\ (!c. c IN s ==> sg c = c)
                     ==> frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg)) d =
                         d`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = laurent_base_change (rational_field,k) (h:real->B) f0` THEN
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
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS (IMAGE (S:((((1->num)->B)#((1->num)->B)->bool)->bool)->B->bool)
                  (frag_support d))` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; UNIONS_SUBSET;
               FINITE_FRAG_SUPPORT] THEN
  X_GEN_TAC `sg:B->B` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

(* Two nonzero functions of such a base change with the same orders at every *)
(* place and the same leading coefficient are equal, given a place of degree *)
(* one (the cusp infinity in the application). Its proof keeps a local copy  *)
(* clem of LAURENT_COEFF_CONST_MUL (FLT/mf_constredgauss.ml), outside the    *)
(* needs closure.                                                            *)
let CURVE_LAURENT_EQ_OF_ORD_LEAD_EQ = prove
 (`!(k:B ring) (h:real->B) f0 v f g.
        field k /\ ring_homomorphism(rational_field,k) h /\
        field_extension (k,laurent_base_change (rational_field,k) h f0)
                        (laurent_const k) /\
        curve_has_principal_divisors
          (k,laurent_base_change (rational_field,k) h f0) (laurent_const k) /\
        curve_place (k,laurent_base_change (rational_field,k) h f0)
                    (laurent_const k) v /\
        curve_place_degree (k,laurent_base_change (rational_field,k) h f0)
                           (laurent_const k) v = 1 /\
        f IN ring_carrier(laurent_base_change (rational_field,k) h f0) /\
        ~(f = ring_0(laurent_field k)) /\
        g IN ring_carrier(laurent_base_change (rational_field,k) h f0) /\
        ~(g = ring_0(laurent_field k)) /\
        (!w. curve_place (k,laurent_base_change (rational_field,k) h f0)
                         (laurent_const k) w
             ==> curve_ord (laurent_base_change (rational_field,k) h f0) w f =
                 curve_ord (laurent_base_change (rational_field,k) h f0) w g) /\
        laurent_coeff k (laurent_ord k f) f =
        laurent_coeff k (laurent_ord k g) g
        ==> f = g`,
  let dlem = prove
   (`!r x y:A. field r /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
               y IN ring_carrier r /\ ~(y = ring_0 r)
               ==> x = ring_mul r (ring_div r x y) y`,
    FIELD_TAC)
  and alem = prove
   (`!r a u:A. field r /\ a IN ring_carrier r /\ u IN ring_carrier r /\
               ~(u = ring_0 r) /\ u = ring_mul r a u ==> a = ring_1 r`,
    FIELD_TAC) in
  let clem = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
       field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
       ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c) z)
           =
           ring_mul k c (laurent_coeff k i z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    SUBGOAL_THEN
     `?n. !j:int. j < --(&n) ==> laurent_coeff k j z = ring_0 (k:A ring)`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "zb")) THENL
     [EXISTS_TAC `num_of_int(abs b)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
    SUBGOAL_THEN
     `!j:int. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
      ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                   `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
          LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
      SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
        (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
          (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO]
          THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
      ANTS_TAC THENL
       [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
         THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = laurent_base_change (rational_field,k) (h:real->B) f0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 L = ring_0(laurent_field (k:B ring)) /\
    ring_mul L = ring_mul(laurent_field (k:B ring)) /\
    ring_carrier L SUBSET ring_carrier(laurent_field (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[laurent_base_change; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]
        THEN
    REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(L:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ABBREV_TAC
   `q = ring_div L f (g:((1->num)->B)#((1->num)->B)->bool)` THEN
  SUBGOAL_THEN `(q:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier L /\
                ~(q = ring_0 L) /\ ring_mul L q g = f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                     `f:((1->num)->B)#((1->num)->B)->bool`;
                     `g:((1->num)->B)#((1->num)->B)->bool`] FIELD_DIV_EQ_0) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC `ring_0 L = ring_0(laurent_field (k:B ring))` THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC dlem THEN
      UNDISCH_TAC `ring_0 L = ring_0(laurent_field (k:B ring))` THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `q IN IMAGE (laurent_const k) (ring_carrier (k:B ring))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `v:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       CURVE_CONSTANTS_BASE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0] THEN
    DISJ2_TAC THEN X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN EXPAND_TAC "q" THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `f:((1->num)->B)#((1->num)->B)->bool`;
                   `g:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. laurent_coeff k i (f:((1->num)->B)#((1->num)->B)->bool) =
        ring_mul k a (laurent_coeff k i g)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) o
      check (fun th -> concl th =
        `ring_mul L q (g:((1->num)->B)#((1->num)->B)->bool) = f`)) THEN
    REWRITE_TAC[ASSUME `ring_mul L = ring_mul(laurent_field (k:B ring))`;
                ASSUME `q = laurent_const k (a:B)`] THEN
    MATCH_MP_TAC clem THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:B = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(q:((1->num)->B)#((1->num)->B)->bool = ring_0 L)` THEN
    ASM_REWRITE_TAC[] THEN
    SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_0; ASSUME `field(k:B ring)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:((1->num)->B)#((1->num)->B)->bool) IN
                ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord k (f:((1->num)->B)#((1->num)->B)->bool) =
                laurent_ord k g` ASSUME_TAC THENL
   [REWRITE_TAC[laurent_ord] THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; LAURENT_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `a:B = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC alem THEN
    EXISTS_TAC `laurent_coeff k (laurent_ord k g)
                  (g:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `g:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_ORD) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      UNDISCH_TAC `laurent_coeff k (laurent_ord k f) f =
                   laurent_coeff k (laurent_ord k g)
                     (g:((1->num)->B)#((1->num)->B)->bool)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> concl th =
        `ring_mul L q (g:((1->num)->B)#((1->num)->B)->bool) = f`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `laurent_const k (ring_1 k) = ring_1(laurent_field (k:B ring))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_LID THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Descent of Galois-fixed classes on J_0(N)                                 *)
(* ------------------------------------------------------------------------- *)

(* A principal divisor of the modular function field over k is the divisor   *)
(* of a function with leading coefficient 1.                                 *)
let JZGR_EXISTS_NORMALIZED = prove
 (`!(k:B ring) (h:real->B) n e.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
        e IN curve_principal_divisors (k,modular_function_field_bar k h n)
                                      (laurent_const k)
        ==> ?f. f IN ring_carrier(modular_function_field_bar k h n) /\
                ~(f = ring_0(laurent_field k)) /\
                (!w. curve_place (k,modular_function_field_bar k h n)
                                 (laurent_const k) w
                     ==> curve_ord (modular_function_field_bar k h n) w f =
                         dest_frag e w) /\
                laurent_coeff k (laurent_ord k f) f = ring_1 k`,
  let clem = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
       field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
       ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c) z)
           =
           ring_mul k c (laurent_coeff k i z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    SUBGOAL_THEN
     `?n. !j:int. j < --(&n) ==> laurent_coeff k j z = ring_0 (k:A ring)`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "zb")) THENL
     [EXISTS_TAC `num_of_int(abs b)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
    SUBGOAL_THEN
     `!j:int. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
      ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                   `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
          LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
      SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
        (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
          (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO]
          THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
      ANTS_TAC THENL
       [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
         THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  let ilem = prove
   (`!r a:A. field r /\ a IN ring_carrier r /\ ~(a = ring_0 r)
             ==> ring_mul r (ring_inv r a) a = ring_1 r /\
                 ~(ring_inv r a = ring_0 r)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = modular_function_field_bar k (h:real->B) n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k,L) (laurent_const (k:B ring)) /\
    ring_0 L = ring_0(laurent_field (k:B ring)) /\
    ring_mul L = ring_mul(laurent_field (k:B ring)) /\
    ring_carrier L SUBSET ring_carrier(laurent_field (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION; ASSUME `field(k:B ring)`;
             ASSUME `ring_homomorphism(rational_field,k) (h:real->B)`] THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(L:(((1->num)->B)#((1->num)->B)->bool)ring) /\
                ring_homomorphism(k,L) (laurent_const (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,L) (laurent_const (k:B ring))` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_TAC `e IN curve_principal_divisors (k,L) (laurent_const (k:B ring))`
      THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x:((1->num)->B)#((1->num)->B)->bool) IN
                ring_carrier(laurent_field k) /\
                ~(x = ring_0(laurent_field (k:B ring)))` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = laurent_coeff k (laurent_ord k x)
                    (x:((1->num)->B)#((1->num)->B)->bool)` THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:B ring`; `x:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_ORD) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `a:B`] ilem) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `u = laurent_const k (ring_inv k (a:B))` THEN
  SUBGOAL_THEN `(u:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier L /\
                ~(u = ring_0 L)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul L (laurent_const k (ring_inv k a))
                     (laurent_const k (a:B)) = ring_1 L` MP_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_INV];
        ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL;
                      RING_HOMOMORPHISM_IN_CARRIER]]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul L u (x:((1->num)->B)#((1->num)->B)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_0 L = ring_0(laurent_field (k:B ring))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `u:((1->num)->B)#((1->num)->B)->bool`;
                   `x:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `ring_inv k (a:B)`] CURVE_ORD_CONST) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_INV]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ADD_LID] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. laurent_coeff k i (ring_mul L u x) =
        ring_mul k (ring_inv k a)
          (laurent_coeff k i (x:((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[ASSUME `ring_mul L = ring_mul(laurent_field (k:B ring))`] THEN
    MATCH_MP_TAC clem THEN ASM_SMT_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord k (ring_mul L u x) =
                laurent_ord k (x:((1->num)->B)#((1->num)->B)->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[laurent_ord] THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; LAURENT_COEFF_IN_CARRIER; RING_INV];
    ASM_REWRITE_TAC[]]);;

(* A class x in jzero k h n fixed by a subgroup H of the Galois group of k   *)
(* over the rationals is the class of a degree-zero divisor fixed by H, for  *)
(* k algebraic over the rationals (stated for any subgroup H). Its proof     *)
(* keeps a local copy lcomp of LAURENT_COEFFMAP_COMPOSE                      *)
(* (FLT/mf_ssdiamond.ml), outside the needs closure.                         *)
let JZERO_EXISTS_ARITHMETIC_GALOIS_SMUL_EQ_PIC0_MK_EQ = prove
 (`!(k:B ring) (h:real->B) n H x.
        field k /\ ring_homomorphism(rational_field,k) h /\
        algebraic_extension(rational_field,k) h /\ ~(n = 0) /\
        H subgroup_of galois_group(rational_field,k) h /\
        x IN group_carrier(jzero k h n) /\
        (!sg. sg IN H
              ==> IMAGE (frag_extend
                          (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x =
                  x)
        ==> ?d. d IN group_carrier
                      (free_abelian_group
                        {w | curve_place (k,modular_function_field_bar k h n)
                                         (laurent_const k) w}) /\
                curve_divisor_degree (k,modular_function_field_bar k h n)
                                     (laurent_const k) d = &0 /\
                (!sg. sg IN H
                      ==> frag_extend
                            (frag_of o IMAGE (laurent_coeffmap (k,k) sg)) d =
                          d) /\
                right_coset
                  (free_abelian_group
                    {w | curve_place (k,modular_function_field_bar k h n)
                                     (laurent_const k) w})
                  (curve_principal_divisors
                     (k,modular_function_field_bar k h n) (laurent_const k)
                   INTER
                   {e | curve_divisor_degree
                          (k,modular_function_field_bar k h n)
                          (laurent_const k) e = &0})
                  d = x`,
  let lcomp = prove
     (`!(k:A ring) (k':B ring) (k'':C ring) (h:A->B) (h':B->C) z.
          field k /\ field k' /\ field k'' /\
          ring_homomorphism(k,k') h /\ ring_homomorphism(k',k'') h' /\
          z IN ring_carrier(laurent_field k)
          ==> laurent_coeffmap (k',k'') h' (laurent_coeffmap (k,k') h z) =
              laurent_coeffmap (k,k'') (h' o h) z`,
      REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[laurent_coeffmap] THEN
      AP_TERM_TAC THEN ABS_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`;
                     `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFFMAP) THEN
      ASM_REWRITE_TAC[laurent_coeffmap; o_THM] THEN SIMP_TAC[]) in
  let INST_TAC t =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      try STRIP_ASSUME_TAC(MATCH_MP th (ASSUME t)) with Failure _ -> ALL_TAC)
      ths) in
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero] THEN STRIP_TAC THEN
  ABBREV_TAC `L = modular_function_field_bar (k:B ring) h n` THEN
  SUBGOAL_THEN
   `field_extension (k,L) (laurent_const (k:B ring)) /\
    curve_has_principal_divisors (k,L) (laurent_const k) /\
    ring_carrier (x0_function_field_full rational_field n) subfield_of
    laurent_field rational_field /\
    ring_0 L = ring_0(laurent_field (k:B ring)) /\
    ring_1 L = ring_1(laurent_field (k:B ring)) /\
    ring_mul L = ring_mul(laurent_field (k:B ring)) /\
    ring_carrier L SUBSET ring_carrier(laurent_field (k:B ring)) /\
    curve_place (k,L) (laurent_const k) (cusp_infty_bar k h n) /\
    curve_place_degree (k,L) (laurent_const k) (cusp_infty_bar k h n) = 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    SIMP_TAC[ASSUME `field(k:B ring)`; ASSUME `~(n = 0)`;
             ASSUME `ring_homomorphism(rational_field,k) (h:real->B)`;
             MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
             MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS;
             CUSP_INFTY_BAR_CURVE_PLACE] THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(L:(((1->num)->B)#((1->num)->B)->bool)ring) /\
                ring_homomorphism(k,L) (laurent_const (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,L) (laurent_const (k:B ring))` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN H
         ==> ring_automorphism k (sg:B->B) /\ ring_homomorphism(k,k) sg /\
             ring_automorphism L (laurent_coeffmap (k,k) sg) /\
             (!c. c IN ring_carrier k
                  ==> laurent_coeffmap (k,k) sg (laurent_const k c) =
                      laurent_const k (sg c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_automorphism k (sg:B->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `H subgroup_of galois_group(rational_field,k) (h:real->B)`
      THEN
      DISCH_THEN(MP_TAC o SPEC `sg:B->B` o CONJUNCT1 o
                 REWRITE_RULE[subgroup_of; SUBSET]) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[modular_function_field_bar] THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[ASSUME `field(k:B ring)`;
               ASSUME `ring_homomorphism(k:B ring,k) sg`;
               LAURENT_COEFFMAP_CONST]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `x IN group_carrier(curve_pic0 (k:B ring,L) (laurent_const k))` THEN
  SIMP_TAC[CURVE_PIC0;
           ASSUME `field(L:(((1->num)->B)#((1->num)->B)->bool)ring)`;
           IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!sg. sg IN H
         ==> frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)) D IN
             group_carrier(free_abelian_group
                {w | curve_place (k:B ring,L) (laurent_const k) w}) /\
             frag_sub
              (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)) D)
              D IN curve_principal_divisors (k,L) (laurent_const k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(sg:B->B) IN H`))) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)) D IN
      group_carrier(free_abelian_group
         {w | curve_place (k:B ring,L) (laurent_const k) w})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `sg:B->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PIC0_COSET_EQ_PRINCIPAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`;
                   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
      CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. !sg. sg IN H
             ==> c sg IN ring_carrier L /\
                 ~(c sg = ring_0(laurent_field (k:B ring))) /\
                 (!w. curve_place (k,L) (laurent_const k) w
                      ==> curve_ord L w (c sg) =
                          dest_frag
                           (frag_sub
                             (frag_extend
                               (frag_of o IMAGE (laurent_coeffmap (k,k) sg)) D)
                             D) w) /\
                 laurent_coeff k (laurent_ord k (c sg)) (c sg) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `n:num`;
      `frag_sub (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
                   sg)) D) D`] JZGR_EXISTS_NORMALIZED) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `x0_function_field_full rational_field n`;
                 `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
    LAURENT_BASE_CHANGE_DIVISOR_FINITE_FIXING) THEN
  REWRITE_TAC[GSYM modular_function_field_bar] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x y. x IN H /\ y IN H ==> ((x:B->B) o y) IN H` ASSUME_TAC
  THENL
   [UNDISCH_TAC `H subgroup_of galois_group(rational_field,k) (h:real->B)` THEN
    REWRITE_TAC[subgroup_of; GALOIS_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support D ==> w SUBSET ring_carrier(laurent_field (k:B ring))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(L:(((1->num)->B)#((1->num)->B)->bool)ring)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_place (k:B ring,L) (laurent_const k) w` MP_TAC THENL
     [UNDISCH_TAC
       `D IN group_carrier(free_abelian_group
          {w | curve_place (k:B ring,L) (laurent_const k) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      SMT_TAC[curve_place; valuation_subring; subring_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN H /\ y IN H
          ==> frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) (x o y))) D =
              frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) x))
               (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) y)) D)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k:B ring,k) x /\ ring_homomorphism(k,k) y`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM(REWRITE_RULE[FUN_EQ_THM; o_THM]
      FRAG_EXTEND_IMAGE_COMPOSE)] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!f g:A->A w. (!z. z IN w ==> f z = g z) ==> IMAGE f w = IMAGE g w`) THEN
    X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC lcomp THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN H /\ y IN H
          ==> (c:(B->B)->((1->num)->B)#((1->num)->B)->bool) (x o y) =
              ring_mul L (c x) (laurent_coeffmap (k:B ring,k) x (c y))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `((x:B->B) o (y:B->B)) IN H` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    INST_TAC `(x:B->B) IN H` THEN INST_TAC `(y:B->B) IN H` THEN
    INST_TAC `((x:B->B) o (y:B->B)) IN H` THEN
    MP_TAC(ISPECL [`L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_coeffmap (k:B ring,k) x`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y`]
      RING_AUTOMORPHISM_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                   `x0_function_field_full rational_field n`;
                   `cusp_infty_bar (k:B ring) h n`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool)
                     ((x:B->B) o (y:B->B))`;
                   `ring_mul L ((c:(B->B)->((1->num)->B)#((1->num)->B)->bool) x)
                     (laurent_coeffmap (k:B ring,k) x (c y))`]
      CURVE_LAURENT_EQ_OF_ORD_LEAD_EQ) THEN
    REWRITE_TAC[GSYM modular_function_field_bar] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
SUBGOAL_THEN
   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) x IN
    ring_carrier(laurent_field (k:B ring)) /\
    c y IN ring_carrier(laurent_field (k:B ring)) /\
    laurent_coeffmap (k:B ring,k) x (c y) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_carrier L SUBSET ring_carrier(laurent_field (k:B ring))`)
    THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
                         ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `ring_mul L = ring_mul (laurent_field (k:B ring))`)]
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) x`;
                   `laurent_coeffmap (k:B ring,k) x
                     ((c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y)`]
      FIELD_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) x`;
                   `laurent_coeffmap (k:B ring,k) x
                     ((c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y)`]
      CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `laurent_coeffmap (k:B ring,k) x`; `x:B->B`;
                   `frag_sub (frag_extend (frag_of o IMAGE
                      (laurent_coeffmap (k:B ring,k) y)) D) D`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y`]
      CURVE_ORD_IMAGE_DIVISOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `frag_sub (frag_extend (frag_of o IMAGE
           (laurent_coeffmap (k:B ring,k) y)) D) D IN
        curve_principal_divisors (k,L) (laurent_const k)` THEN
      REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FRAG_EXTEND_SUB; DEST_FRAG_SUB] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
REWRITE_TAC[ASSUME `ring_mul L = ring_mul (laurent_field (k:B ring))`] THEN
  MP_TAC(ISPECL [`k:B ring`;
                 `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) x`;
                 `laurent_coeffmap (k:B ring,k) x
                   ((c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y)`]
    LAURENT_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`;
                 `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) x`;
                 `laurent_coeffmap (k:B ring,k) x
                   ((c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y)`]
    LAURENT_COEFF_MUL_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `x:B->B`;
                 `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) y`]
    LAURENT_COEFFMAP_LEAD_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_HOMOMORPHISM_1; ASSUME `ring_homomorphism(k:B ring,k) x`;
           RING_MUL_LID; RING_1] THEN
REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
                (ASSUME `ring_homomorphism(k:B ring,k) x`)] THEN
  SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN H /\ (!a. a IN s ==> t a = a)
        ==> (c:(B->B)->((1->num)->B)#((1->num)->B)->bool) t = ring_1 L`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN
    INST_TAC `(t:B->B) IN H` THEN
    SUBGOAL_THEN
     `frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) t)) D = D`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                   `x0_function_field_full rational_field n`;
                   `cusp_infty_bar (k:B ring) h n`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) t`;
                   `ring_1 L:((1->num)->B)#((1->num)->B)->bool`]
      CURVE_LAURENT_EQ_OF_ORD_LEAD_EQ) THEN
    REWRITE_TAC[GSYM modular_function_field_bar] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
REWRITE_TAC[GSYM(ASSUME `ring_1 L = ring_1 (laurent_field (k:B ring))`)] THEN
  CONJ_TAC THENL [REWRITE_TAC[RING_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `ring_0 L = ring_0 (laurent_field (k:B ring))`)]
    THEN MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEST_FRAG_SUB; INT_SUB_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `ring_1 L = ring_1 (laurent_field (k:B ring))`] THEN
  ASM_SIMP_TAC[LAURENT_ORD_1] THEN
  SUBGOAL_THEN `ring_1(laurent_field k) = laurent_const k (ring_1 k:B)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    ASM_SIMP_TAC[LAURENT_CONST];
    ASM_SIMP_TAC[LAURENT_CONST; RING_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `k:B ring`; `H:(B->B)->bool`;
                 `s:B->bool`]
    GALOIS_SUBGROUP_FIXING_FINITE_SET_FINITE_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
                    (galois_group(rational_field,k) (h:real->B)) H) = H /\
    group_mul(subgroup_generated (galois_group(rational_field,k) h) H) = (o)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ASSUME `H subgroup_of galois_group(rational_field,k) (h:real->B)`]
    THEN REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (galois_group(rational_field,k) (h:real->B)) H`;
    `{f | f IN H /\ !a. a IN s ==> f a = (a:B)}`;
    `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_coeffmap (k:B ring,k)`;
    `c:(B->B)->((1->num)->B)#((1->num)->B)->bool`] HILBERT_90_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [CONJ_TAC THENL
   [X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN INST_TAC `(x:B->B) IN H` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`;
                         `z:((1->num)->B)#((1->num)->B)->bool`] THEN
    STRIP_TAC THEN INST_TAC `(x:B->B) IN H` THEN INST_TAC `(y:B->B) IN H` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC lcomp THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN INST_TAC `(x:B->B) IN H` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `ring_mul L = ring_mul (laurent_field (k:B ring))`)]
    THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM;
                GSYM(ASSUME `ring_1 L = ring_1 (laurent_field (k:B ring))`)]
    THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:B->B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a:B. a IN s /\ ~((x:B->B) a = a)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  INST_TAC `(x:B->B) IN H` THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k /\ (x:B->B) a IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b c:B. b IN ring_carrier k /\ c IN ring_carrier k /\
            laurent_const k b = laurent_const k c ==> b = c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:B ring) (&0:int)`) THEN
    ASM_SIMP_TAC[LAURENT_CONST];
    ALL_TAC] THEN
  EXISTS_TAC `laurent_const (k:B ring) a` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ring_0(laurent_field k) = laurent_const k (ring_0 k:B)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `a = ring_0 k:B` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    UNDISCH_TAC `~((x:B->B) a = a)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                  (ASSUME `ring_homomorphism(k:B ring,k) x`)];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN
    INST_TAC `(t:B->B) IN H` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:B->B) a = a)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
  DISCH_THEN(X_CHOOSE_THEN `b:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `b:((1->num)->B)#((1->num)->B)->bool`
   (REWRITE_RULE[curve_has_principal_divisors]
     (ASSUME `curve_has_principal_divisors (k:B ring,L) (laurent_const k)`)))
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!X w0. X IN group_carrier(free_abelian_group
              {w | curve_place (k:B ring,L) (laurent_const k) w}) /\
        ~(curve_place (k,L) (laurent_const k) w0)
        ==> dest_frag X w0 = &0`
  (LABEL_TAC "z") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC
      `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub D E IN group_carrier(free_abelian_group
      {w | curve_place (k:B ring,L) (laurent_const k) w})`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`D IN group_carrier(free_abelian_group
         {w | curve_place (k:B ring,L) (laurent_const k) w})`;
      `E IN group_carrier(free_abelian_group
         {w | curve_place (k:B ring,L) (laurent_const k) w})`] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
      `E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`] FRAG_SUPPORT_SUB)
    THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `frag_sub D E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
  THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN INST_TAC `(sg:B->B) IN H` THEN
    SUBGOAL_THEN
     `frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)) E IN
      group_carrier(free_abelian_group
         {w | curve_place (k:B ring,L) (laurent_const k) w})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `sg:B->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EQ; FUN_EQ_THM; DEST_FRAG_SUB] THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    ASM_CASES_TAC `curve_place (k:B ring,L) (laurent_const k) w` THENL
     [ALL_TAC;
      REMOVE_THEN "z" (fun th -> MAP_EVERY (fun t ->
        MP_TAC(SPECL [t; `w:(((1->num)->B)#((1->num)->B)->bool)->bool`] th))
       [`D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
        `E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
        `frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)) D`;
        `frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)) E`])
      THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`;
                   `E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
                   `b:((1->num)->B)#((1->num)->B)->bool`]
      CURVE_ORD_IMAGE_DIVISOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:(((1->num)->B)#((1->num)->B)->bool)->bool`)
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM(ASSUME `ring_mul L = ring_mul (laurent_field (k:B ring))`)]
    THEN
    MP_TAC(ISPECL [`k:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `(c:(B->B)->((1->num)->B)#((1->num)->B)->bool) sg`;
                   `b:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `curve_ord L w (b:((1->num)->B)#((1->num)->B)->bool) =
                  dest_frag E w` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k:B ring,L) (laurent_const k) w}`;
    `curve_principal_divisors (k:B ring,L) (laurent_const k) INTER
     {e | curve_divisor_degree (k,L) (laurent_const k) e = &0}`;
    `frag_sub D E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`] RIGHT_COSET_EQ) THEN
  ANTS_TAC THENL
   [SIMP_TAC[CURVE_PIC0_SUBGROUP;
             ASSUME `field(L:(((1->num)->B)#((1->num)->B)->bool)ring)`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_sub (x:A frag) y) (frag_neg x) = frag_neg y`] THEN
  SUBGOAL_THEN
   `E IN curve_principal_divisors (k:B ring,L) (laurent_const k) INTER
         {e | curve_divisor_degree (k,L) (laurent_const k) e = &0}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; curve_principal_divisors] THEN
    EXISTS_TAC `b:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_neg E =
    group_inv (free_abelian_group
                {w | curve_place (k:B ring,L) (laurent_const k) w}) E`
  SUBST1_TAC THENL [REWRITE_TAC[FREE_ABELIAN_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_INV THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP]]);;

the_interface := jzerogaloisrep_saved_interface;;
