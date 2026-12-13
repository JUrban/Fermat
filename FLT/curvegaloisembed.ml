(* ========================================================================= *)
(* An embedding of a Galois cover of the t-line into an algebraically closed *)
(* field, with a valuation subring over a given place, with no new constant. *)
(* For m finite Galois over k(t) with t transcendental, a place w0 of m at   *)
(* which t - j0 is a nonunit, a place w of a field om over k with j          *)
(* transcendental and j - j0 a nonunit, and om' algebraically closed over    *)
(* om: a valuation subring vo of om' meeting om in w and a k-map i : m ->    *)
(* om' with i t = j and i^-1(vo) = w0.                                       *)
(*                                                                           *)
(* Route: the k-map k(t) -> om' with t |-> jo j                              *)
(* (CURVE_SUBFIELD_TRANSCENDENTAL_MAP: k(t) and k(jo j) are both k(X) by     *)
(* RATFUNC_SUBFIELD_ISOMORPHISM) extends to i0 : m -> om', since m is finite *)
(* over k(t) and om' is algebraically closed                                 *)
(* (ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM). VALUATION_SUBRING_EXTENSION      *)
(* gives vo over w. The comap v of vo along i0 is a place of m               *)
(* (CURVE_PLACE_FUNCTION_FIELD, VALUATION_SUBRING_PREIMAGE), proper since i0 *)
(* maps 1/(t - j0) to jo(1/(j - j0)), which is outside vo. A place of k(X)   *)
(* at which X - a is a nonzero nonunit is the place at a, over any field k   *)
(* (RATFUNC_PLACE_POINT_NONUNIT), so w0 and v agree on k(t)                  *)
(* (CURVE_SUBFIELD_POINT_RESTRICT_EQ), and Galois transitivity over k(t)     *)
(* (curvefundid.ml's CURVE_PLACE_GALOIS_TRANSITIVE with I) gives s with      *)
(* s(w0) = v; then i = i0 o s fixes k(t) and pulls vo back to w0.            *)
(*                                                                           *)
(* k(t) is subfield_generated m (t INSERT IMAGE hm (ring_carrier k)) with I; *)
(* a nonunit of a place w is an element of w that is 0 or has no inverse in  *)
(* w; a valuation subring of om' is a set vo with valuation_subring om' vo;  *)
(* a k-map m -> om' is a ring homomorphism i with i(hm c) = jo(ho c). Every  *)
(* hypothesis of the main statement is used; the place w of om enters only   *)
(* as a valuation subring containing ho(k).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "FLT/curvegaloiscover.ml";;

(* ------------------------------------------------------------------------- *)
(* Places of k(X) at a point and k(t) inside a field                         *)
(* ------------------------------------------------------------------------- *)

(* a k-map from k(x) inside l to l' sending x to x', for x and x'            *)
(* transcendental (both k(x) and k(x') are k(X))                             *)
let CURVE_SUBFIELD_TRANSCENDENTAL_MAP = prove
 (`!k l l' (h:A->B) (h':A->C) x x'.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        field_extension (k,l') h' /\ transcendental_over (k,l') h' x'
        ==> ?f. ring_homomorphism
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l')
                 f /\
                (!c. c IN ring_carrier k ==> f(h c) = h' c) /\
                f x = x'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:(((1->num)->A)#((1->num)->A)->bool)->B`
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1':B->(((1->num)->A)#((1->num)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `x':C`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:(((1->num)->A)#((1->num)->A)->bool)->C`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism (fraction_ring(poly_ring k (:1)),l')
      (g2:(((1->num)->A)#((1->num)->A)->bool)->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g2:(((1->num)->A)#((1->num)->A)->bool)->C`;
                   `fraction_ring(poly_ring (k:A ring) (:1))`; `l':C ring`;
                   `ring_carrier(subfield_generated l'
                      ((x':C) INSERT IMAGE (h':A->C) (ring_carrier k)))`]
      RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  EXISTS_TAC `(g2:(((1->num)->A)#((1->num)->A)->bool)->C) o
              (g1':B->(((1->num)->A)#((1->num)->A)->bool))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `(h:A->B) c =
      (g1:(((1->num)->A)#((1->num)->A)->bool)->B)
       (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
       ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
        (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (poly_const (k:A ring) c))) =
      ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
      ASM_REWRITE_TAC[POLY_CONST];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `x:B`)) THEN
    SUBGOAL_THEN
     `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
       ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
        (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (poly_var (k:A ring) one))) =
      ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
      ASM_REWRITE_TAC[POLY_VAR_UNIV];
      ASM_REWRITE_TAC[]]]);;
