(* ========================================================================= *)
(* Valuation subrings, continued: the residue field at a place of an         *)
(* algebraic closure of Q over q as an algebraic closure of GF(q^2), tame    *)
(* characters of powers, and residues fixed by inertia.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
type_invention_error := true;;

(* tame_character of FLT/qbar.ml for any valuation subring v of              *)
(* a field k with maximal ideal m and any ring endomorphism f of k, with no  *)
(* other hypotheses. Conclusion: the tame character of z^n at f is the n-th  *)
(* power                                                                     *)
(* of the tame character of z at f in the residue field, for every z in k    *)
(* and every n (z = 0 and n = 0 included).                                   *)
let TAME_CHARACTER_POW_LEFT = prove
 (`!(k:A ring) v m z (f:A->A) n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_homomorphism(k,k) f /\ z IN ring_carrier k
        ==> tame_character (k,v,m) (ring_pow k z n) f =
            ring_pow (quotient_ring (subring_generated k v) m)
                     (tame_character (k,v,m) z f) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  REWRITE_TAC[tame_character] THEN
  SUBGOAL_THEN
   `ring_div k ((f:A->A)(ring_pow k z n)) (ring_pow k z n) =
    ring_pow k (ring_div k (f z) z) n`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    SUBGOAL_THEN `(f:A->A) z IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; RING_INV_POW; GSYM RING_MUL_POW; RING_INV];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_div k ((f:A->A) z) z` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_MESON_TAC[RING_DIV; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `(w:A) IN v` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `ring_pow k (w:A) n IN v` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[RING_POW_IN_SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[ring_pow] THENL
   [SUBGOAL_THEN `ring_1 k:A IN v` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_1; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow k (w:A) n IN v)` (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `~(w:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (w:A) IN v` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `~((w:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `w = ring_mul k (ring_pow k (w:A) (SUC p))
                     (ring_pow k (ring_inv k w) p)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_pow; GSYM RING_MUL_ASSOC; RING_POW; RING_INV;
                   GSYM RING_MUL_POW; FIELD_MUL_RINV; RING_POW_ONE;
                   RING_MUL_RID];
      ALL_TAC] THEN
    ASM_SMT_TAC[subring_of; RING_POW_IN_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_POW; RING_POW_ZERO; RING_0]);;
