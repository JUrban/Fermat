(* ========================================================================= *)
(* Valuation subrings of Q-bar over a prime q: a DVR between the elements    *)
(* fixed by the inertia group and v, and the finite flat model over such     *)
(* a DVR of the inertia displacement quotient, and the points over Z_(q)     *)
(* that reduce to the counit.                                                *)
(* No new constants, no helpers.                                             *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs; prioritize_real at         *)
(* the end and the interface is restored as the last line.                   *)
(* ========================================================================= *)

let dvrsubringinertia_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/hopf.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/power_basis_extension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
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
needs "ANT/dedekind_absolute.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/representations.ml";;
needs "FLT/qbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_inertiadisplacement.ml";;
type_invention_error := false;;
prioritize_real();;
needs "FLT/localfield.ml";;
needs "FLT/hopf_point_lifting.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* For a valuation subring v of Q-bar with q in its maximal ideal m and a    *)
(* finite set S of elements of v fixed by the inertia group of v, there is   *)
(* a DVR O with S SUBSET O SUBSET v, Z_(q) SUBSET O, q irreducible in O and  *)
(* every element of O in m a nonunit of O. Q-bar is given by char 0 +        *)
(* Galois over the prime field (as in FLT/qbar.ml), without the hypothesis   *)
(* algebraically_closed_field k. Proof: QBAR_INERTIA_GROUP_FIXED_DVR after   *)
(* ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA (the two forms of       *)
(* the inertia group agree).                                                 *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_EXISTS_DVR_SUBRING_INERTIA_FIXED = prove
 (`!(k:A ring) q v m S.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     prime q /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\ ring_of_num k q IN m /\
     FINITE S /\ S SUBSET v /\
     (!f x. f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m) /\ x IN S
            ==> f x = x)
     ==> ?O. S SUBSET O /\ O SUBSET v /\
             rat_localized_at k q SUBSET O /\
             O subring_of k /\ DVR(subring_generated k O) /\
             ring_irreducible (subring_generated k O) (ring_of_num k q) /\
             (!x. x IN O /\ x IN m ==> ~ring_unit (subring_generated k O) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int (k:A ring) n IN m <=> &q divides n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_RESIDUE_CHAR_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `p:num = q` (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&q:int`) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN
    ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_localized_at k q SUBSET (v:A->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    REWRITE_TAC[rat_localized_at; SUBSET; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `a:int`; `b:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `~(ring_of_int (k:A ring) b IN m)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_int (k:A ring) b = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INT_0; INTEGER_RULE `!d:int. d divides &0`];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_INT] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_inv k (ring_of_int k b):A`]
           VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_INT; RING_INV_INV; FIELD_UNIT;
                 FIELD_INV_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `S:A->bool`]
    QBAR_INERTIA_GROUP_FIXED_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:A->bool` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC SUBSET_TRANS
   `v INTER ring_carrier(subfield_generated k {}):A->bool` THEN
  ASM_REWRITE_TAC[SUBSET_INTER] THEN
  ASM_SMT_TAC[RAT_LOCALIZED_AT_DVR]);;

(* ------------------------------------------------------------------------- *)
(* For q odd, a finite flat cocommutative Hopf algebra over Z_(q) whose      *)
(* Q-bar points are a Galois module M, a valuation subring v of Q-bar over   *)
(* q and a subgroup W of J that contains every inertia displacement g(y) -   *)
(* y (y IN M), every point over Z_(q) that reduces to the counit modulo m    *)
(* maps into W. Proof:                                                       *)
(* FINITEFLAT_INERTIA_DISPLACEMENT_QUOTIENT_EXISTS_DVR gives a point x over  *)
(* the DVR that reduces to the counit, so x is the identity by               *)
(* POINT_EQ_ONE_OF_POW_EQ_ONE_OF_SUB_COUNIT_MEM_MAXIMALIDEAL, and the coset  *)
(* of the image of the point is trivial.                                     *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := dvrsubringinertia_saved_interface;;
