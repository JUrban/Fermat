(* ========================================================================= *)
(* Galois descent of automorphisms of Laurent series base changes.           *)
(*                                                                           *)
(* Let f0 be a subfield of laurent_field rational_field, l a field with its  *)
(* structure map hl from rational_field, qb an algebraically closed          *)
(* algebraic extension of rational_field by hq and iota: l -> qb a ring      *)
(* homomorphism. LAURENT_BASE_CHANGE_AUTOMORPHISM_DESCENT: if theta is a     *)
(* ring automorphism of laurent_base_change (rational_field,qb) hq f0        *)
(* (FLT/modcurve_x0.ml) that fixes the constants laurent_const qb c and      *)
(* commutes with the arithmetic Galois action laurent_coeffmap (qb,qb) tu of *)
(* every ring automorphism tu of qb fixing iota(l) pointwise, then there is  *)
(* a ring automorphism sg of laurent_base_change (rational_field,l) hl f0    *)
(* fixing the constants laurent_const l c with theta(laurent_coeffmap        *)
(* (l,qb) iota f) = laurent_coeffmap (l,qb) iota (sg f).                     *)
(*                                                                           *)
(* Proof (helper lemmas as local lets): an element of qb fixed by every      *)
(* such tu is in the image of iota (GD_QBAR_FIXED); an element of the base   *)
(* change over qb fixed by every such tu has coordinates in iota(l) with     *)
(* respect to a finite subset of f0 that is linearly independent over qb     *)
(* (LAURENT_COEFFEMB_LINEAR_INDEPENDENT), so it comes from the base change   *)
(* over l (GD_DESCEND). sg f is chosen with laurent_coeffmap (l,qb) iota     *)
(* (sg f) = theta(laurent_coeffmap (l,qb) iota f), and sg is a ring          *)
(* automorphism since laurent_coeffmap (l,qb) iota is a monomorphism.        *)
(*                                                                           *)
(* The arithmetic Galois action. The action of a ring automorphism sg of l   *)
(* on laurent_base_change (rational_field,l) h f0 is laurent_coeffmap (l,l)  *)
(* sg. LAURENT_ARITHMETIC_GALOIS_COEFFEMB: it fixes the coefficient          *)
(* embedding laurent_coeffmap (rational_field,l) h x of every x in f0.       *)
(* LAURENT_ARITHMETIC_GALOIS_FIXED: it fixes every z in the base change      *)
(* whose coefficients are all fixed by sg.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/modcurve_x0.ml";;

(* ------------------------------------------------------------------------- *)
(* The arithmetic Galois action laurent_coeffmap (l,l) sg.                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ARITHMETIC_GALOIS_COEFFEMB = prove
 (`!(l:B ring) (h:real->B) f0 sg x.
        field l /\ ring_homomorphism(rational_field,l) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        ring_automorphism l sg /\ x IN ring_carrier f0
        ==> laurent_coeffmap (l,l) sg
              (laurent_coeffmap (rational_field,l) h x) =
            laurent_coeffmap (rational_field,l) h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier rational_field
        ==> (sg:B->B)((h:real->B) z) = h z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(sg:B->B) o (h:real->B)`; `h:real->B`;
                   `rational_field`; `l:B ring`; `{}:real->bool`]
      RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[MC_RATIONAL_FIELD_PRIME; NOT_IN_EMPTY; o_THM;
                FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `l:B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_IN_CARRIER]);;
