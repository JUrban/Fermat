(* ========================================================================= *)
(* A lemma on the nonzero elements of a field under a field extension that   *)
(* the proofs of this repository use beside Library/fieldtheory.ml.          *)
(* ========================================================================= *)

needs "Library/fieldtheory.ml";;

let FIELD_EXTENSION_IMAGE_NONZERO = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> h x IN ring_carrier l /\ ~(h x = ring_0 l)`,
  REWRITE_TAC[field_extension; ring_monomorphism] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((x:A) = ring_0 k)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_0]);;
