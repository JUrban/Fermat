(* ========================================================================= *)
(* Finite flat Hopf algebras over Z_(q): the reduction kernel of the points. *)
(* With r = Z_(q) = subring_generated k (rat_localized_at k q), H a finite   *)
(* flat Hopf algebra over r and its points in an algebraically closed        *)
(* field k of characteristic 0: the points that reduce to the counit         *)
(* modulo a valuation above q form a subgroup K, the inertia group moves     *)
(* every point only inside K, and the quotient by K has as many elements     *)
(* as there are ring homomorphisms from H to an algebraically closed         *)
(* field of characteristic q.                                                *)
(* No new constants.                                                         *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs; prioritize_real at         *)
(* the end and the interface is restored as the last line.                   *)
(* ========================================================================= *)

let hopfreductionkernel_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Library/galois.ml";;
needs "Library/group_cohomology.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/decomposition.ml";;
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
needs "Algebra/completion.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/different.ml";;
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
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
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
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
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
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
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
needs "100/fourier.ml";;
needs "FLT/qbar.ml";;
needs "FLT/galrep.ml";;
prioritize_real();;
needs "FLT/valuationtr14.ml";;
needs "FLT/valuationtr28.ml";;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
needs "FLT/modcurve_inertiadisplacement.ml";;
needs "FLT/hopfgaloiscount.ml";;
type_invention_error := false;;
needs "FLT/etalebasechangepoints_state.ml";;
needs "Library/agm.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Lemmas: points of finite algebras in valuation subrings, prime            *)
(* subfields, algebraic closures of the same prime characteristic, ring      *)
(* homomorphism counts, and the residue reduction of Hopf points (a          *)
(* homomorphism, surjective, inertia-invariant on the kernel cosets).        *)
(* TENSOR_RING_MAP_INJECTIVE_OF_FLAT_LEFT is the top-level form of the       *)
(* local let TENSOR_RING_MAP_INJECTIVE_FLAT_LEFT of FLT/subalgflat.ml.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_POINT_IN_VALUATION_SUBRING = prove
 (`!(k:A ring) R (s:B ring) (h:A->B) v p x.
        valuation_subring k v /\ R SUBSET v /\
        finite_algebra (subring_generated k R,s) h /\
        algebra_homomorphism (subring_generated k R,s,k) (h,(\x. x)) p /\
        x IN ring_carrier s
        ==> p x IN v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_IN THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `R:A->bool`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) R`; `s:B ring`;
                 `subring_generated (k:A ring) R`; `k:A ring`; `h:A->B`;
                 `I:A->A`; `I:A->A`; `p:B->A`; `x:B`]
    INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [algebra_homomorphism]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  REWRITE_TAC[integral_extension] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID]);;
let HOPF_POINTS_RESIDUE_REDUCTION_HOMOMORPHISM = prove
 (`!(k:A ring) R (s:B ring) h d e i v m.
        valuation_subring k v /\ R SUBSET v /\
        maximal_ideal (subring_generated k v) m /\
        hopf_algebra (subring_generated k R,s) h (d,e,i) /\
        finite_algebra (subring_generated k R,s) h
        ==> group_homomorphism
             (hopf_point_group (subring_generated k R,s,k) (h,(\x. x))
                (d,e,i),
              hopf_point_group
               (subring_generated k R,s,
                quotient_ring (subring_generated k v) m)
               (h,ring_coset (subring_generated k v) m) (d,e,i))
             (\p. RESTRICTION (ring_carrier s)
                    (ring_coset (subring_generated k v) m o p)) /\
            (!p. p IN hopf_points (subring_generated k R,s,k) (h,(\x. x))
                 ==> (RESTRICTION (ring_carrier s)
                        (ring_coset (subring_generated k v) m o p) =
                      group_id
                       (hopf_point_group
                         (subring_generated k R,s,
                          quotient_ring (subring_generated k v) m)
                         (h,ring_coset (subring_generated k v) m)
                         (d,e,i)) <=>
                      !x. x IN ring_carrier s
                          ==> ring_sub k (p x) (e x) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:A ring) R) SUBSET v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (k:A ring) R,k) (\x. x) /\
    ring_homomorphism(subring_generated (k:A ring) R,subring_generated k v)
     (\x. x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; IMAGE_ID;
                 RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:A ring) v) m` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (k:A ring) v,
                      quotient_ring (subring_generated k v) m)
                     (ring_coset (subring_generated k v) m) /\
    ring_homomorphism(subring_generated (k:A ring) R,
                      quotient_ring (subring_generated k v) m)
                     (ring_coset (subring_generated k v) m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    MP_TAC(ISPECL
     [`subring_generated (k:A ring) R`; `subring_generated (k:A ring) v`;
      `quotient_ring (subring_generated (k:A ring) v) m`; `\x:A. x`;
      `ring_coset (subring_generated (k:A ring) v) m`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    REWRITE_TAC[o_DEF; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) R`; `s:B ring`; `k:A ring`; `h:A->B`;
    `\x:A. x`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `v:A->bool`]
   HOPF_POINT_GROUP_INTO_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_ID] THEN REWRITE_TAC[hopf_points; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FINITE_ALGEBRA_POINT_IN_VALUATION_SUBRING THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `R:A->bool`; `s:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) R`; `s:B ring`;
    `subring_generated (k:A ring) v`;
    `quotient_ring (subring_generated (k:A ring) v) m`; `h:A->B`;
    `\x:A. x`; `ring_coset (subring_generated (k:A ring) v) m`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
    `ring_coset (subring_generated (k:A ring) v) m`]
   HOPF_POINT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `(\p. RESTRICTION (ring_carrier s)
             (ring_coset (subring_generated (k:A ring) v) m o p)) o
      (\p:B->A. p)` THEN
    REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `hopf_point_group (subring_generated (k:A ring) R,s:B ring,
                        subring_generated k v) (h:A->B,(\x. x))
                       (d:B->(B#B->A)->bool,e:B->A,i:B->B)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
    EXISTS_TAC `\p:B->A. p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:B->A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HOPF_POINT_GROUP] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s ==> (p:B->A) x IN v /\ (e:B->A) x IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC FINITE_ALGEBRA_POINT_IN_VALUATION_SUBRING THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `R:A->bool`; `s:B ring`; `h:A->B`]
      THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:B->A) IN hopf_points
                     (subring_generated k R,s,k) (h,(\x:A. x))` THEN
      SIMP_TAC[hopf_points; IN_ELIM_THM];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN
  REWRITE_TAC[RESTRICTION; o_THM] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:B`);
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`)] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                 `(p:B->A) x`; `(e:B->A) x`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_SUB_SUBRING_GENERATED]);;
let HOPF_POINTS_RESIDUE_REDUCTION_INERTIA_INVARIANT = prove
 (`!(k:A ring) R (s:B ring) (h:A->B) v m g p.
     field k /\ valuation_subring k v /\ R SUBSET v /\
     maximal_ideal (subring_generated k v) m /\
     finite_algebra (subring_generated k R,s) h /\
     g IN group_carrier
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) m) /\
     p IN hopf_points (subring_generated k R,s,k) (h,(\x. x))
     ==> RESTRICTION (ring_carrier s)
           (ring_coset (subring_generated k v) m o hopf_point_action s g p) =
         RESTRICTION (ring_carrier s)
           (ring_coset (subring_generated k v) m o p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    VALUATION_SUBRING_INERTIA_GROUP_CLAUSES) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[RESTRICTION; o_THM; hopf_point_action] THEN
  X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:B->A) x IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_POINT_IN_VALUATION_SUBRING THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `R:A->bool`; `s:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(p:B->A) IN hopf_points (subring_generated k R,s,k) (h,(\x. x))` THEN
    SIMP_TAC[hopf_points; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) ((p:B->A) x) IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                 `(g:A->A) ((p:B->A) x)`; `(p:B->A) x`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN ASM_SIMP_TAC[]);;

prioritize_real();;

the_interface := hopfreductionkernel_saved_interface;;
