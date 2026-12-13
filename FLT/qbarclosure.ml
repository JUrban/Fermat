(* ========================================================================= *)
(* An algebraic closure of Q. qbar_setting k, this file's one constant, says *)
(* that k is an algebraically closed field of characteristic 0, Galois over  *)
(* its prime subfield k0 = subfield_generated k {}. For such a k, Galois     *)
(* over k0 is the same as algebraic over k0, since normality and             *)
(* separability are automatic in characteristic 0 (QBAR_SETTING_ALGEBRAIC):  *)
(* qbar_setting k says that k is an algebraic closure of Q, and it is the    *)
(* hypothesis of FLT/complexconj.ml's QBAR_COMPLEX_CONJUGATION. Such a k     *)
(* exists on the type real#num, as an algebraic closure of the prime field   *)
(* of real_ring (QBAR_SETTING_EXISTS).                                       *)
(*                                                                           *)
(* Needs: Library/galois.ml (galois_extension; the algebraic closures of     *)
(* Library/fieldtheory.ml come with it).                                     *)
(*                                                                           *)
(* QBAR_SETTING_EXISTS holds a proof-local copy (prime_closure) of           *)
(* ALGEBRAIC_CLOSURE_PRIME_SUBFIELD_EXISTS (FLT/localfield_kummer.ml),       *)
(* statement and proof.                                                      *)
(* ========================================================================= *)

needs "Library/galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The setting: an algebraically closed field of characteristic 0, Galois    *)
(* over its prime subfield (qbar_setting).                                   *)
(* ------------------------------------------------------------------------- *)

let qbar_setting = new_definition
 `qbar_setting (k:A ring) <=>
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I`;;

(* For an algebraically closed k of characteristic 0, Galois over the        *)
(* prime subfield k0 is algebraic over k0: GALOIS_IMP_ALGEBRAIC_EXTENSION    *)
(* one way; the other by ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION and       *)
(* SEPARABLE_EXTENSION_CHAR0, k0 having characteristic 0                     *)
(* (RING_CHAR_SUBFIELD_GENERATED).                                           *)

let QBAR_SETTING_ALGEBRAIC = prove
 (`!k:A ring.
        qbar_setting k <=>
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I`,
  GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b ==> (c <=> d)) ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
  STRIP_TAC THEN EQ_TAC THEN REWRITE_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_TAC THEN REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]]);;

(* H_QBAR at real#num: the prime field of real_ring (FIELD_REAL_RING,        *)
(* REAL_RING_CHAR) has an algebraic closure on the type real#num             *)
(* (prime_closure, a copy of ALGEBRAIC_CLOSURE_PRIME_SUBFIELD_EXISTS:        *)
(* ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH, whose prime subfield is the image     *)
(* of that prime field), and QBAR_SETTING_ALGEBRAIC gives the Galois form.   *)

let QBAR_SETTING_EXISTS = prove
 (`?k:(real#num)ring. qbar_setting k`,
  let prime_closure = prove
   (`!c:C ring.
          field c
          ==> ?k:(C#num)ring.
                  ring_char k = ring_char c /\ algebraically_closed_field k /\
                  algebraic_extension(subfield_generated k {},k) I`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `subfield_generated c {}:C ring`
      ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:(C#num)ring` (X_CHOOSE_THEN `f:C->C#num`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `k:(C#num)ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
      MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (f:C->C#num) (ring_carrier(subfield_generated c {})) =
      ring_carrier(subfield_generated k {})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated c {}:C ring`; `k:(C#num)ring`;
                     `f:C->C#num`] PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[algebraic_extension] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    X_GEN_TAC `x:C#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:C->C#num`; `subfield_generated c {}:C ring`;
                   `k:(C#num)ring`; `x:C#num`] ALGEBRAIC_OVER_RANGE) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[algebraic_extension]) in
  MP_TAC(ISPEC `real_ring` prime_closure) THEN
  REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR; QBAR_SETTING_ALGEBRAIC] THEN
  MESON_TAC[]);;
