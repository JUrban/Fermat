(* ========================================================================= *)
(* Hopf-Galois point counts: for a bialgebra s finite over r, a              *)
(* Hopf-Galois algebra map pim from s to s' and an algebraically             *)
(* closed field w, the w-points of s number those of s' times those of       *)
(* the Hopf kernel: the points of s' act through the coaction freely         *)
(* on the points of s and transitively on the fibres of restriction to       *)
(* the Hopf kernel, which is onto.                                           *)
(* ========================================================================= *)

needs "Library/card.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/flatness.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/completion.ml";;
needs "Library/ring_det.ml";;
needs "Algebra/dimension.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "ANT/decomposition.ml";;
needs "FLT/finflat.ml";;
needs "FLT/integralextend.ml";;

let hopfgaloiscount_saved_interface = !the_interface;;
prioritize_num();;

(* A finite algebra has finitely many points in a field.                     *)
let FINITE_ALGEBRA_HOPF_POINTS_FINITE = prove
 (`!(r:A ring) (s:B ring) (w:D ring) (h:A->B) (u:A->D).
        field w /\ finite_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> FINITE (hopf_points (r,s,w) (h,u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?g. FINITE g /\ g SUBSET ring_carrier s /\
        ring_span (r,s) (h:A->B) g = ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `finitely_generated_module r (algebra_module (r,s) (h:A->B))` THEN
    ASM_SIMP_TAC[GSYM MODULE_SPAN_ALGEBRA_MODULE] THEN
    REWRITE_TAC[algebra_module; finitely_generated_module;
                RING_ADDITIVE_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
    `g:B->bool`] HOPF_POINTS_CARD_LE) THEN
  ASM_SIMP_TAC[ring_spanning]);;

the_interface := hopfgaloiscount_saved_interface;;
