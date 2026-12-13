(* ========================================================================= *)
(* Lemmas on algebras, fields of fractions and valuation rings: algebras of  *)
(* finite type up to the values of the structure map, the universal          *)
(* property of a field of fractions, and the valuation subrings of the       *)
(* field of fractions of a Dedekind domain.                                  *)
(*                                                                           *)
(*   FINITE_TYPE_ALGEBRA_EQ                                                  *)
(*     an algebra of finite type stays one when its structure map is         *)
(*     replaced by a map with the same values on the carrier;                *)
(*   FIELD_OF_FRACTIONS_UNIVERSAL                                            *)
(*     a ring homomorphism from a domain r that sends every nonzero          *)
(*     element to a unit extends to a field of fractions of r;               *)
(*   DEDEKIND_VALUATION_SUBRINGS_EQ                                          *)
(*     two proper valuation subrings of a field K that contain a             *)
(*     Dedekind subring a with field of fractions K, and whose maximal       *)
(*     ideals have comparable contractions to a, are equal.                  *)
(*                                                                           *)
(* The same lemmas stand under the same names in the files on schemes where  *)
(* they were first proved (FLT/schememorphisms.ml,                           *)
(* FLT/genericfibredense.ml and FLT/smoothcurves.ml); this file gives        *)
(* them to users that need no schemes. It needs Library/ringtheory.ml,       *)
(* Algebra/algebras.ml and the files on Dedekind domains and valuation       *)
(* rings of ANT.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let valuation_algebra_lemmas_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/algebras.ml";;

let valuation_algebra_lemmas_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;

(* Generic lemmas on finite type algebras; finite type cancels an          *)
(* isomorphism on the left (FINITE_TYPE_ALGEBRA_ISOMORPHISM_CANCEL).       *)

let FINITE_TYPE_ALGEBRA_EQ = prove
 (`!r s (h:A->B) h'.
        finite_type_algebra (r,s) h /\
        (!x. x IN ring_carrier r ==> h' x = h x)
        ==> finite_type_algebra (r,s) h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_EQ]; ALL_TAC] THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (h':A->B) (ring_carrier r) = IMAGE h (ring_carrier r)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC IMAGE_EQ THEN ASM_REWRITE_TAC[]);;

type_invention_error := true;;

(* FIELD_OF_FRACTIONS_UNIVERSAL: if k is a field of fractions of r (by rho)  *)
(* and h is a ring homomorphism from r to s sending every nonzero element to *)
(* a unit, then some ring homomorphism g from k to s has g (rho x) = h x on  *)
(* r.                                                                        *)
let FIELD_OF_FRACTIONS_UNIVERSAL = prove
 (`!r k (rho:A->B) s (h:A->C).
        field_of_fractions (r,k) rho /\ ring_homomorphism (r,s) h /\
        (!x. x IN ring_carrier r /\ ~(x = ring_0 r) ==> ring_unit s (h x))
        ==> ?g. ring_homomorphism (k,s) g /\
                !x. x IN ring_carrier r ==> g (rho x) = h x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`] FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:((A#A)->bool)->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_of_fractions (r,fraction_ring r)
      (ring_fractionate (r:A ring) {a | ring_regular r a})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `rho:A->B`; `fraction_ring (r:A ring)`;
                 `ring_fractionate (r:A ring) {a | ring_regular r a}`]
                FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; STRIP_TAC] THEN
  EXISTS_TAC
   `(g0:((A#A)->bool)->C) o
    fraction_field_map (r,k) (rho:A->B) (fraction_ring r)
      (ring_fractionate (r:A ring) {a | ring_regular r a})` THEN
  ASM_SIMP_TAC[o_THM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `fraction_ring (r:A ring)` THEN
  ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

type_invention_error := false;;

the_interface := valuation_algebra_lemmas_saved_interface;;
type_invention_error := valuation_algebra_lemmas_saved_tie;;
