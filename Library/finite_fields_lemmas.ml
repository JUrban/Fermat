(* ========================================================================= *)
(* A lemma on the power map of an extension of a finite field that the       *)
(* proofs of this repository use beside Library/finite_fields.ml.            *)
(* ========================================================================= *)

needs "Library/finite_fields.ml";;

let FIELD_EXTENSION_POW_CARD_RING_ENDOMORPHISM = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ FINITE (ring_carrier k)
        ==> ring_endomorphism l (\x. ring_pow l x (CARD (ring_carrier k)))`,
  REWRITE_TAC[field_extension] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `1`]
    RING_ENDOMORPHISM_POW_CARD) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; EXP_1]);;
