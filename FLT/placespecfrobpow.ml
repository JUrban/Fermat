(* ========================================================================= *)
(* Place specializations and Frobenius elements of a power of q. A Frobenius *)
(* element at a place of Qbar lying over q exists over (rational_field,k) h; *)
(* a Frobenius element for q EXP n is ITER n of a q-Frobenius composed with  *)
(* an inertia element; so for a place specialization sp                      *)
(* (FLT/modcurve_placespecdef.ml) the moved place of s has image the n-th    *)
(* iterate of the geometric Frobenius on places, and both reductions of a    *)
(* moved place of level N * q are moved by the n-th power of arith_frob_c.   *)
(* No new definitions.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

type_invention_error := false;;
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
needs "Elliptic/ecgalq.ml";;
needs "Elliptic/eczero.ml";;
needs "FLT/valuation_dim.ml";;
needs "FLT/curvebctorsion.ml";;
needs "FLT/modcurve_placespecdef.ml";;
needs "FLT/modcurve_gluegalois.ml";;
type_invention_error := true;;

let placespecfrobpow_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements over the rationals                                      *)
(* ------------------------------------------------------------------------- *)

(* QBAR_IS_FROBENIUS_AT_RATIONAL_EXISTS: for an algebraic closure k of the    *)
(* rationals (via h) and a place (v,m) of k lying over the prime p there is a *)
(* p-Frobenius element over (rational_field,k) h (IS_FROBENIUS_AT_EXISTS over *)
(* the prime subfield, GALOIS_GROUP_RATIONAL).                                *)
let QBAR_IS_FROBENIUS_AT_RATIONAL_EXISTS = prove
 (`!(k:B ring) (h:real->B) p v m.
        algebraically_closed_field k /\
        algebraic_extension(rational_field,k) h /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> ?f. is_frobenius_at (rational_field,k) h (v,m) p f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(rational_field,subfield_generated k {})
                   (h:real->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_RATIONAL_FIELD;
                 FIELD_SUBFIELD_GENERATED] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k {},k) (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_CHAR_0_GALOIS THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real->B`; `I:B->B`; `rational_field`;
                   `subfield_generated (k:B ring) {}`; `k:B ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`; `v:B->bool`; `m:B->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
  ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL]);;

(* ------------------------------------------------------------------------- *)
(* Place specializations and Frobenius powers                                 *)
(* ------------------------------------------------------------------------- *)

the_interface := placespecfrobpow_saved_interface;;
