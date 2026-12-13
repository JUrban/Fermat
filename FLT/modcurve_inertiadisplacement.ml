(* ========================================================================= *)
(* A lemma for finite flat quotients of a finite flat Hopf algebra by        *)
(* inertia displacements.                                                    *)
(*                                                                           *)
(* HOPF_POINT_GROUP_INTO_SUBRING (points with values in a subring).          *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is restored *)
(* as the last line.                                                         *)
(* ========================================================================= *)

let modcurve_inertiadisplacement_saved_interface = !the_interface;;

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
needs "ANT/integral.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ideal_arith.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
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
needs "FLT/finflat.ml";;
needs "FLT/qbar.ml";;
needs "FLT/integralfinite.ml";;
prioritize_real();;
prioritize_num();;
needs "FLT/hopfgaloiscount.ml";;
type_invention_error := true;;

prioritize_num();;

let HOPF_POINT_GROUP_INTO_SUBRING = prove
 (`!r s w (h:A->B) (u:A->D) d e i t.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        t subring_of w /\ IMAGE u (ring_carrier r) SUBSET t /\
        (!p x. p IN hopf_points (r,s,w) (h,u) /\ x IN ring_carrier s
               ==> p x IN t)
        ==> hopf_points (r,s,subring_generated w t) (h,u) =
            hopf_points (r,s,w) (h,u) /\
            group_isomorphism
             (hopf_point_group (r,s,subring_generated w t) (h,u) (d,e,i),
              hopf_point_group (r,s,w) (h,u) (d,e,i)) (\p. p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated w t) (u:A->D)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_points (r,s,subring_generated w t) (h,u) =
    hopf_points (r,s,w) (h:A->B,u:A->D)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `p:B->D` THEN
    EQ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC
       `(p:B->D) IN hopf_points (r:A ring,s:B ring,subring_generated w t)
                                       (h:A->B,u:A->D)` THEN
      ASM_SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism;
                   RING_HOMOMORPHISM_INTO_SUBRING_EQ];
      FIRST_X_ASSUM(MP_TAC o SPEC `p:B->D`) THEN
      UNDISCH_TAC
       `(p:B->D) IN hopf_points (r:A ring,s:B ring,w) (h:A->B,u:A->D)` THEN
      ASM_SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism;
                   RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
      SET_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `subring_generated w t:D ring`;
                 `w:D ring`; `h:A->B`; `u:A->D`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `\x:D. x`]
                HOPF_POINT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `subring_generated w t:D ring`;
                 `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`; `e:B->A`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`;
                 `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`; `e:B->A`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IMAGE_ID] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `\p:B->D. RESTRICTION (ring_carrier s) ((\x:D. x) o p)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_HOPF_POINTS; EXTENSIONAL; IN_ELIM_THM] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[]);;

prioritize_real();;

the_interface := modcurve_inertiadisplacement_saved_interface;;
