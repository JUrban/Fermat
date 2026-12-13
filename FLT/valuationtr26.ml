(* ========================================================================= *)
(* Valuation subrings, continued: conjugacy of the extensions of a valuation *)
(* in finite and infinite Galois extensions, uniqueness of a Galois-stable   *)
(* one in an algebraic closure, and the pullback of a valuation subring of   *)
(* an algebraic closure of Q along an embedding.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/valuationtr14.ml";;
type_invention_error := true;;

let valuationtr26_saved_interface = !the_interface;;
prioritize_num();;

(* A field q algebraic over its prime subfield is algebraic over every field *)
(* k mapped into it by a field extension j (general lemma).                  *)
let ALGEBRAIC_EXTENSION_FROM_PRIME_SUBFIELD = prove
 (`!(j:A->B) k q.
        field_extension(k,q) j /\
        algebraic_extension(subfield_generated q {},q) I
        ==> algebraic_extension(k,q) j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `q:B ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated q (IMAGE (j:A->B) (ring_carrier k))) =
    IMAGE j (ring_carrier k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->B) = I o j` SUBST1_TAC THENL
   [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `I:B->B`; `k:A ring`;
                 `subfield_generated q (IMAGE (j:A->B) (ring_carrier k))`;
                 `q:B ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension] THEN
    ASM_MESON_TAC[FIELD_SUBFIELD_GENERATED;
                  RING_ISOMORPHISM_IMP_MONOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated (q:B ring) {}`;
                 `subfield_generated q (IMAGE (j:A->B) (ring_carrier k))`;
                 `q:B ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_IMAGE] THEN
    EXISTS_TAC `ring_0 k:A` THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_0];
    ASM_MESON_TAC[]]);;

the_interface := valuationtr26_saved_interface;;
