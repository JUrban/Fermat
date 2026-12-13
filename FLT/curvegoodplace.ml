(* ========================================================================= *)
(* GOOD REDUCTION OF A FUNCTION FIELD: THE MAP OF PLACES AND ITS LAWS.       *)
(*                                                                           *)
(* Setting (as in FLT/curvereduction.ml). h: k -> l is the function          *)
(* field of a curve over an algebraically closed field k; v is a valuation   *)
(* ring of k with residue map s: v -> fb into a field (the kernel of s is    *)
(* the maximal ideal of v); (w,r) is a regular prolongation of v to l with   *)
(* residue field fb, the function field of a curve over the image kb of s;   *)
(* x is an element of w whose residue r x is transcendental over kb, with    *)
(* [l : k(x)] = [fb : kb(r x)] finite. The reduction is GOOD when the two    *)
(* curves have the same genus.                                               *)
(*                                                                           *)
(* A map pm from the places of l to the places of fb REDUCES DIVISORS when   *)
(* for every f of w with r f not 0 the image of the divisor of f is the      *)
(* divisor of r f:                                                           *)
(*      sum of ord_P f over the places P with pm P = y  =  ord_y (r f).      *)
(*                                                                           *)
(* Contents.                                                                 *)
(*  1. Places of l and the valuation ring v of the constants: inversion in   *)
(*     the maximal ideal of a place (CURVE_PLACE_IDEAL_SUB_INV); a place at  *)
(*     which x has no value in v is one at which 1 / x has a value in the    *)
(*     maximal ideal of v (CURVE_PLACE_VALUATION_CASES_NONUNIT).             *)
(*  2. What every map that reduces divisors has, with no hypothesis on       *)
(*     genera or degrees: the law on each fibre as a sum                     *)
(*     (REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM) and the pointwise law      *)
(*     (REGULAR_PROLONGATION_PLACE_MAP_POINTWISE): a function e of w that    *)
(*     is regular at all places over pm P has a value e(P) in v, its         *)
(*     residue r e is regular at pm P, and (r e)(pm P) = s(e(P)).            *)
(*  3. GOOD_REDUCTION_PLACE_MAP (Deuring): a good reduction has a map of     *)
(*     places pm that reduces divisors and that has, besides the pointwise   *)
(*     law,                                                                  *)
(*      - the pole law: r x is regular at pm P exactly when x has a value    *)
(*        in v at P (when x - a has positive order at P for some a in v);    *)
(*      - a coordinate over every place y of the residue curve: a function   *)
(*        z of w, regular at all places over y, whose residue has order 1    *)
(*        at y.                                                              *)
(*     The map is the centre map: the place of fb at which the residues of   *)
(*     the functions of w that vanish at P vanish.                           *)
(*  4. REGULAR_PROLONGATION_INTEGRAL_OVER_VALUATION_ADJOIN: an element of w  *)
(*     that is integral over k[x] is integral over v[x].                     *)
(*  5. Uniqueness, when the classes of degree 0 of l are divisible: two maps *)
(*     of places that reduce divisors agree on the places                    *)
(*     (GOOD_REDUCTION_PLACE_MAP_UNIQUE, on the general lemma                *)
(*     CURVE_PLACE_MAPS_EQ_OR_CONST_PRINCIPAL). So every map that reduces    *)
(*     divisors has the pole law and the coordinates of 3                    *)
(*     (GOOD_REDUCTION_PLACE_MAP_LAWS), and it commutes with automorphisms   *)
(*     of l and of fb that respect the prolongation                          *)
(*     (GOOD_REDUCTION_PLACE_MAP_SEMILINEAR).                                *)
(*                                                                           *)
(* How the proofs go. The map of 3 and its two centre clauses (the residue   *)
(* of e - a vanishes at pm P when e - a vanishes at P, for e integral over   *)
(* k[x] at the places where x has a value in v, and over k[1 / x] at the     *)
(* others) are REGULAR_PROLONGATION_PLACE_MAP_ORD_CENTRE; the lifts of the   *)
(* integral closures of kb[r x] and kb[1 / r x] that it asks for hold when   *)
(* the genera agree (REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE). The  *)
(* pole law is the centre clause at e = x and at e = 1 / x. The pointwise    *)
(* law is the law of a chart on one fibre (CHART_FIBRE_REGULAR_OF_DEGREE,    *)
(* CHART_FIBRE_POINTWISE of FLT/mg_x0model_fibres.ml). A coordinate          *)
(* over y is a lift of a uniformizer at y that is integral over kb[r x] or   *)
(* over kb[1 / r x] (CURVE_INTEGRAL_UNIFORMIZER_ALGCLOSED): by the pole law  *)
(* x, or 1 / x, is regular at every place over y, and so is the lift. For 4  *)
(* the valuation ring w is the only one over its restriction to k(x), so     *)
(* the minimal polynomial over k(x) of an element f of w has coefficients    *)
(* in w; they lie in k[x] when f is integral over it, and a polynomial in x  *)
(* over k that lies in w has coefficients in v. For 5 every principal       *)
(* divisor is the divisor of some f of w with r f not 0, so two maps that    *)
(* reduce divisors give the same map on principal divisors, hence (the       *)
(* classes being divisible) on divisors of degree 0, and a map that reduces  *)
(* divisors is not constant: the fibres over a zero and over a pole of r x   *)
(* are not empty.                                                            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let curvegoodplace_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;

let curvegoodplace_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. PLACES OF A FUNCTION FIELD AND A VALUATION RING OF THE CONSTANTS.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Inversion in the maximal ideal of a place: if y - c vanishes at P for a   *)
(* constant c that is not 0, then y is a unit at P and 1 / y - 1 / c         *)
(* vanishes at P.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_IDEAL_SUB_INV = prove
 (`!k l (h:A->B) P y c.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        y IN ring_carrier l /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        ring_sub l y (h c) IN
        {z | z IN P /\ (z = ring_0 l \/ ~(ring_inv l z IN P))}
        ==> ~(y = ring_0 l) /\ y IN P /\ ring_inv l y IN P /\
            ring_sub l (ring_inv l y) (h(ring_inv k c)) IN
            {z | z IN P /\ (z = ring_0 l \/ ~(ring_inv l z IN P))}`,
  let rr1 = RING_RULE
   `!(l:B ring) y a.
      y IN ring_carrier l /\ a IN ring_carrier l
      ==> ring_add l (ring_sub l y a) a = y`
  and rr3 = RING_RULE
   `!(l:B ring) y u.
      y IN ring_carrier l /\ u IN ring_carrier l
      ==> ring_sub l u y = ring_sub l (ring_0 l) (ring_sub l y u)`
  and rr4 = RING_RULE
   `!(l:B ring) a b y u.
      a IN ring_carrier l /\ b IN ring_carrier l /\ y IN ring_carrier l /\
      u IN ring_carrier l /\ ring_mul l a y = ring_1 l /\
      ring_mul l b u = ring_1 l
      ==> ring_sub l a b = ring_mul l (ring_mul l a b) (ring_sub l u y)`
  and rr5 = RING_RULE
   `!(l:B ring) y a.
      y IN ring_carrier l /\ a IN ring_carrier l
      ==> ring_sub l y (ring_sub l y a) = a` in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `M = {z | z IN P /\ (z = ring_0 (l:B ring) \/ ~(ring_inv l z IN P))}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated (l:B ring) P) M`
   ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`; `M:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "msr msub m0 m1 madd mmul munit mnonv" THEN
  SUBGOAL_THEN `(h:A->B) c IN P /\ h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) c IN M)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`]
      CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN P` ASSUME_TAC THENL
   [SUBGOAL_THEN `y = ring_add l (ring_sub l y ((h:A->B) c)) (h c)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC rr1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "msub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((y:B) IN M)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((h:A->B) c IN M)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) c = ring_sub l y (ring_sub l y (h c))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC rr5 THEN ASM_REWRITE_TAC[];
      USE_THEN "madd" (MP_TAC o SPECL [`y:B`; `ring_sub l y ((h:A->B) c)`])
      THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "munit" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "munit" (MP_TAC o SPEC `(h:A->B) c`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_inv l y) (ring_inv l ((h:A->B) c)) =
    ring_mul l (ring_mul l (ring_inv l y) (ring_inv l (h c)))
     (ring_sub l (h c) y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC rr4 THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  USE_THEN "mmul" (MP_TAC o SPECL
   [`ring_mul l (ring_inv l y) (ring_inv l ((h:A->B) c))`;
    `ring_sub l ((h:A->B) c) y`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) c) y = ring_sub l (ring_0 l) (ring_sub l y (h c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC rr3 THEN ASM_REWRITE_TAC[];
    USE_THEN "madd" (MP_TAC o SPECL [`ring_0 (l:B ring)`;
                                     `ring_sub l y ((h:A->B) c)`]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function that differs from a constant by a function regular at P is     *)
(* regular at P.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_MEM_OF_SUB_CONST = prove
 (`!k l (h:A->B) P f c.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ring_sub l f (h c) IN P
        ==> f IN P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `f = ring_add l (ring_sub l f ((h:A->B) c)) (h c)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `!(l:B ring) y a.
        y IN ring_carrier l /\ a IN ring_carrier l
        ==> ring_add l (ring_sub l y a) a = y`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For x transcendental over k, "x - a vanishes at P for some a of v" in the *)
(* two forms: by the maximal ideal of P and by the order at P.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_VALUE_IN_VALUATION_ORD = prove
 (`!k l (h:A->B) v P x.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_place (k,l) h P /\ transcendental_over (k,l) h x
        ==> ((?a. a IN v /\
                  ring_sub l x (h a) IN
                  {y | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))}) <=>
             (?a. a IN v /\ &0 < curve_ord l P (ring_sub l x (h a))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(a:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
    TRANSCENDENTAL_OVER_NE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_sub l x ((h:A->B) a)`]
    CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A place at which x has no value in v: there 1 / x has a value in the      *)
(* maximal ideal of v.                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_VALUATION_CASES_NONUNIT = prove
 (`!k l (h:A->B) v P x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        valuation_subring k v /\ curve_place (k,l) h P /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(?a. a IN v /\
              ring_sub l x (h a) IN
              {y | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))})
        ==> ?a. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
                ring_sub l (ring_inv l x) (h a) IN
                {y | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))}`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac vs pp xc xz fin nf" THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`;
                 `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_VALUATION_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p /\ q ==> F) ==> p \/ ~q`) THEN STRIP_TAC THEN
  USE_THEN "nf" MP_TAC THEN REWRITE_TAC[] THEN
  EXISTS_TAC `ring_inv k (a:A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_inv l (x:B)`; `a:A`] CURVE_PLACE_IDEAL_SUB_INV) THEN
  ASM_SIMP_TAC[RING_INV; RING_INV_INV; FIELD_UNIT]);;

(* ========================================================================= *)
(* 2. THE LAWS OF EVERY MAP OF PLACES THAT REDUCES DIVISORS.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The law on one fibre: the orders of f at the places over y add up to the  *)
(* order of the residue of f at y.                                           *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm.
        curve_has_principal_divisors (k,l) h /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm) d) y =
                     curve_ord fb y (r f))
        ==> !f y. f IN w /\ ~(r f = ring_0 fb) /\
                  curve_place (subfield_generated fb (IMAGE s v),fb) I y
                  ==> isum {P | curve_place (k,l) h P /\ pm P = y /\
                                ~(curve_ord l P f = &0)}
                           (\P. curve_ord l P f) =
                      curve_ord fb y (r f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pd rp dv" THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `y:C->bool`] THEN INTRO_TAC "gw rz py" THEN
  SUBGOAL_THEN `field (fb:C ring)` ASSUME_TAC THENL
   [USE_THEN "py" (MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "pd" (MP_TAC o SPEC `f:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dg")
     (CONJUNCTS_THEN2 (LABEL_TAC "dc") (K ALL_TAC)))) THEN
  USE_THEN "dv" (MP_TAC o SPECL [`f:B`; `D:(B->bool)frag`; `y:C->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `{x | x IN frag_support (D:(B->bool)frag) /\
         (pm:(B->bool)->(C->bool)) x = y} =
    {P | curve_place (k,l) (h:A->B) P /\ pm P = y /\
         ~(curve_ord l P (f:B) = &0)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dg" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise law: a function e of w that is regular at all places with   *)
(* the image pm P has a value in v at P, its residue is regular at pm P,     *)
(* and the value of the residue is the residue of the value.                 *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_PLACE_MAP_POINTWISE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm P)) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm) d) y =
                     curve_ord fb y (r f))
        ==> !P e. curve_place (k,l) h P /\ e IN w /\
                  (!P'. curve_place (k,l) h P' /\ pm P' = pm P ==> e IN P')
                  ==> r e IN pm P /\ curve_eval (k,l) h P e IN v /\
                      curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (pm P) (r e) =
                      s (curve_eval (k,l) h P e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac co vs rp ty dv" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "dn")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
   REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dg")] THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `e:B`] THEN INTRO_TAC "pp ew er" THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) P)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P'. curve_place (k,l) (h:A->B) P'
         ==> curve_place_degree (k,l) h P' = 1`
  (LABEL_TAC "d1") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN ring_carrier l /\ ~(f1 = ring_0 l)
           ==> FINITE {P':B->bool | curve_place (k,l) (h:A->B) P' /\
                                    pm P' = (pm:(B->bool)->(C->bool)) P /\
                                    ~(curve_ord l P' f1 = &0)}`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `f1:B` THEN STRIP_TAC THEN
    USE_THEN "pd" (MP_TAC o SPEC `f1:B` o
      GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support(d1:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P':B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN w /\ ~(r f1 = ring_0 (fb:C ring))
           ==> isum {P':B->bool | curve_place (k,l) (h:A->B) P' /\
                                  pm P' = (pm:(B->bool)->(C->bool)) P /\
                                  ~(curve_ord l P' f1 = &0)}
                    (\P'. curve_ord l P' f1) =
               curve_ord fb (pm P) (r f1)`
  (LABEL_TAC "sum") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN w /\
           (!P':B->bool. curve_place (k,l) (h:A->B) P' /\
                         pm P' = (pm:(B->bool)->(C->bool)) P
                         ==> f1 IN P')
           ==> (r:B->C) f1 IN pm P`
  (LABEL_TAC "reg") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`;
      `{P':B->bool | curve_place (k,l) (h:A->B) P' /\
                     pm P' = (pm:(B->bool)->(C->bool)) P}`]
     CHART_FIBRE_REGULAR_OF_DEGREE) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`;
    `{P':B->bool | curve_place (k,l) (h:A->B) P' /\
                   pm P' = (pm:(B->bool)->(C->bool)) P}`]
   CHART_FIBRE_POINTWISE) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `e:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val"))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`]
   CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`; `fb:C ring`;
    `I:C->C`; `(pm:(B->bool)->(C->bool)) P`;
    `{y:C | y IN (pm:(B->bool)->(C->bool)) P /\
            (y = ring_0 fb \/ ~(ring_inv fb y IN pm P))}`;
    `(r:B->C) e`; `(s:A->C) (curve_eval (k,l) (h:A->B) P e)`]
   CURVE_EVAL_UNIQUE) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `(pm:(B->bool)->(C->bool)) P`;
      `{y:C | y IN (pm:(B->bool)->(C->bool)) P /\
              (y = ring_0 fb \/ ~(ring_inv fb y IN pm P))}`]
     CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FUN_IN_IMAGE];
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      USE_THEN "val" MP_TAC THEN
      MATCH_MP_TAC(TAUT `(p ==> p') ==> p \/ q ==> p' \/ q`) THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_SIMP_TAC[]]]);;

(* ========================================================================= *)
(* 3. THE PLACE MAP OF A GOOD REDUCTION.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The chart at infinity: with x also 1 / x lies in w, its residue is        *)
(* 1 / r x, transcendental, of the same degrees; x is transcendental over k  *)
(* and l is finite over k(x).                                                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_TRANSCENDENTAL_INV = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
        ==> transcendental_over (k,l) h x /\
            x IN ring_carrier l /\ ~(x = ring_0 l) /\
            r x IN ring_carrier fb /\ ~(r x = ring_0 fb) /\
            ring_inv l x IN w /\ r(ring_inv l x) = ring_inv fb (r x) /\
            transcendental_over (subfield_generated fb (IMAGE s v),fb) I
             (ring_inv fb (r x)) /\
            finite_extension
             (subfield_generated fb (ring_inv fb (r x) INSERT IMAGE s v),fb)
             I /\
            extension_degree
             (subfield_generated l
               (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I =
            extension_degree
             (subfield_generated fb (ring_inv fb (r x) INSERT IMAGE s v),fb)
             I /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier (l:B ring) /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    REWRITE_TAC[transcendental_over] THEN ASM_SMT_TAC[ALGEBRAIC_OVER_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb /\ ~(r x = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (subfield_generated fb (IMAGE (s:A->C) v),
                                     fb) I ((r:B->C) x)` THEN
    REWRITE_TAC[transcendental_over] THEN
    ASM_SMT_TAC[ALGEBRAIC_OVER_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `fb:C ring`;
                 `x INSERT IMAGE (h:A->B) (ring_carrier k)`;
                 `(r:B->C) x INSERT IMAGE (s:A->C) v`]
    FINITE_EXTENSION_OF_EQ_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
                   REGULAR_PROLONGATION_RESIDUE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`] TRANSCENDENTAL_OVER_RING_INV) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`; `(r:B->C) x`]
    SUBFIELD_GENERATED_INSERT_INV) THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k)`; `x:B`]
    SUBFIELD_GENERATED_INSERT_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The centre map and its pole law. When r is onto the integral closures of  *)
(* the two charts, the map of places of                                      *)
(* REGULAR_PROLONGATION_PLACE_MAP_ORD_CENTRE reduces divisors, and the       *)
(* residue r x is regular at pm P exactly when x has a value in v at P.      *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_PLACE_MAP_ORD_POLE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> ?pm:(B->bool)->(C->bool).
              (!P. curve_place (k,l) h P
                   ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                                   (pm P)) /\
              (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                       d IN group_carrier
                            (free_abelian_group {P | curve_place (k,l) h P}) /\
                       (!P. curve_place (k,l) h P
                            ==> dest_frag d P = curve_ord l P f) /\
                       curve_place (subfield_generated fb (IMAGE s v),fb) I y
                       ==> dest_frag (frag_extend (frag_of o pm) d) y =
                           curve_ord fb y (r f)) /\
              (!P. curve_place (k,l) h P
                   ==> (r x IN pm P <=>
                        ?a. a IN v /\
                            &0 < curve_ord l P (ring_sub l x (h a))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP REGULAR_PROLONGATION_PLACE_MAP_ORD_CENTRE th)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `pm:(B->bool)->(C->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "dv")
     (CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "ci")))) THEN
  CONJ_TAC THENL [USE_THEN "ty" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "dv" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_RESIDUE_TRANSCENDENTAL_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     I x /\
    integral_element
     (subring_generated l
       (ring_inv l x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     I (ring_inv l x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_IMAGE);
      MP_TAC(ISPECL
       [`subring_generated l
          (ring_inv l x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `ring_inv l (x:B)`] INTEGRAL_ELEMENT_IMAGE)] THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; IN_INSERT; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) P)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`;
                 `x:B`] CURVE_PLACE_VALUE_IN_VALUATION_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`]
   CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?a. a IN v /\
        ring_sub l x ((h:A->B) a) IN
        {y | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))}` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "cf" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `a:A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `(r:B->C) x = ring_add fb (ring_sub fb (r x) ((s:A->C) a)) (s a)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `!(l:C ring) y a.
          y IN ring_carrier l /\ a IN ring_carrier l
          ==> ring_add l (ring_sub l y a) a = y`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `P:B->bool`; `x:B`]
      CURVE_PLACE_VALUATION_CASES_NONUNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nu") ASSUME_TAC))) THEN
    SUBGOAL_THEN `(s:A->C) a = ring_0 fb` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ci" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv l (x:B)`; `a:A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_INV; IN_ELIM_THM; RING_INV_INV;
                 FIELD_UNIT; FIELD_INV_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* Good reduction of a function field (Deuring): when the residue curve has  *)
(* the genus of the curve, there is a map pm of places that reduces          *)
(* divisors, with the pole law, the pointwise law and a coordinate over      *)
(* every place of the residue curve. In the divisor law d is any function    *)
(* with the orders of f on the places: pm sends what is not a place to the   *)
(* empty set, which is not a place.                                          *)
(* ------------------------------------------------------------------------- *)

let GOOD_REDUCTION_PLACE_MAP = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        curve_genus (subfield_generated fb (IMAGE s v),fb) I =
        curve_genus (k,l) h
        ==> ?pm. (!P. curve_place (k,l) h P
                      ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                                      (pm P)) /\
                 (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                          (!P. curve_place (k,l) h P
                               ==> dest_frag d P = curve_ord l P f) /\
                          curve_place (subfield_generated fb (IMAGE s v),fb)
                                      I y
                          ==> dest_frag (frag_extend (frag_of o pm) d) y =
                              curve_ord fb y (r f)) /\
                 (!P. curve_place (k,l) h P
                      ==> (r x IN pm P <=>
                           ?a. a IN v /\
                               &0 < curve_ord l P (ring_sub l x (h a)))) /\
                 (!P e. curve_place (k,l) h P /\ e IN w /\
                        (!P'. curve_place (k,l) h P' /\ pm P' = pm P
                              ==> e IN P')
                        ==> r e IN pm P /\ curve_eval (k,l) h P e IN v /\
                            curve_eval (subfield_generated fb (IMAGE s v),fb)
                                       I (pm P) (r e) =
                            s (curve_eval (k,l) h P e)) /\
                 (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                      ==> ?z. z IN w /\ curve_ord fb y (r z) = &1 /\
                              (!P. curve_place (k,l) h P /\ pm P = y
                                   ==> z IN P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM curve_genus]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lf") (LABEL_TAC "li")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_PLACE_MAP_ORD_POLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm0:(B->bool)->(C->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ty")
     (CONJUNCTS_THEN2 (LABEL_TAC "dv") (LABEL_TAC "po")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_RESIDUE_TRANSCENDENTAL_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm0:(B->bool)->(C->bool)`]
   REGULAR_PROLONGATION_PLACE_MAP_POINTWISE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pw")] THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* a coordinate over every place of the residue curve *)
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> ?z. z IN w /\ curve_ord fb y ((r:B->C) z) = &1 /\
                (!P. curve_place (k,l) (h:A->B) P /\
                     (pm0:(B->bool)->(C->bool)) P = y
                     ==> z IN P)`
  (LABEL_TAC "co") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(r:B->C) x IN y` THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(r:B->C) x`; `y:C->bool`] CURVE_INTEGRAL_UNIFORMIZER_ALGCLOSED) THEN
      ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:C` STRIP_ASSUME_TAC) THEN
      USE_THEN "lf" (MP_TAC o SPEC `t:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
                     `z:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "po" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `P:B->bool`; `x:B`]
        CURVE_PLACE_VALUE_IN_VALUATION_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
                     `a:A`] CURVE_PLACE_MEM_OF_SUB_CONST) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv fb ((r:B->C) x) IN y` ASSUME_TAC THENL
     [SUBGOAL_THEN `valuation_subring (fb:C ring) y` MP_TAC THENL
       [UNDISCH_TAC
         `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y` THEN
        SIMP_TAC[curve_place]; ALL_TAC] THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `(r:B->C) x` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `ring_inv fb ((r:B->C) x)`; `y:C->bool`]
     CURVE_INTEGRAL_UNIFORMIZER_ALGCLOSED) THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:C` STRIP_ASSUME_TAC) THEN
    USE_THEN "li" (MP_TAC o SPEC `t:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_inv l (x:B)`; `z:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `P:B->bool`; `x:B`]
      CURVE_PLACE_VALUATION_CASES_NONUNIT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `P:B->bool`; `x:B`]
        CURVE_PLACE_VALUE_IN_VALUATION_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "po" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1 o CONJUNCT2))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_inv l (x:B)`; `a:A`]
      CURVE_PLACE_MEM_OF_SUB_CONST) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  (* the map that sends what is not a place to the empty set *)
  SUBGOAL_THEN
   `?pm:(B->bool)->(C->bool).
        (!P. curve_place (k,l) (h:A->B) P ==> pm P = pm0 P) /\
        (!P. ~curve_place (k,l) h P ==> pm P = {})`
  (X_CHOOSE_THEN `pm:(B->bool)->(C->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "ne"))) THENL
   [EXISTS_TAC
     `\P:B->bool. if curve_place (k,l) (h:A->B) P
                  then (pm0:(B->bool)->(C->bool)) P else {}` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `pm:(B->bool)->(C->bool)` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    (* the divisor law, for any d with the orders of f on the places *)
    MAP_EVERY X_GEN_TAC [`f:B`; `d:(B->bool)frag`; `y:C->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B` o
      GEN_REWRITE_RULE I [curve_has_principal_divisors] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "pg")
       (CONJUNCTS_THEN2 (LABEL_TAC "pc") (K ALL_TAC)))) THEN
    USE_THEN "dv" (MP_TAC o SPECL [`f:B`; `p:(B->bool)frag`; `y:C->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
    SUBGOAL_THEN `~({}:C->bool = y)` ASSUME_TAC THENL
     [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `{}:C->bool`] CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN frag_support (d:(B->bool)frag) /\
           (pm:(B->bool)->(C->bool)) x = y} =
      {x | x IN frag_support (p:(B->bool)frag) /\
           (pm0:(B->bool)->(C->bool)) x = y}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
      X_GEN_TAC `P:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THENL
       [ASM_SIMP_TAC[];
        USE_THEN "pg" MP_TAC THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
        DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
       [USE_THEN "pg" MP_TAC THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    (* the pole law *)
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    (* the pointwise law *)
    MAP_EVERY X_GEN_TAC [`P:B->bool`; `e:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "reg"))) THEN
    USE_THEN "eq" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "pw" (MP_TAC o SPECL [`P:B->bool`; `e:B`]) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P':B->bool` THEN STRIP_TAC THEN
    USE_THEN "reg" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    (* the coordinates *)
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "eq" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ========================================================================= *)
(* 4. INTEGRAL OVER k[x] AND IN w IS INTEGRAL OVER v[x].                     *)
(* ========================================================================= *)

let REGULAR_PROLONGATION_INTEGRAL_OVER_VALUATION_ADJOIN = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x f.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        f IN w /\
        integral_element
         (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f
        ==> integral_element (subring_generated l (x INSERT IMAGE h v),l) I f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x INSERT IMAGE (h:A->B) (ring_carrier k)) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* k[x] is integrally closed, with field of fractions k(x) *)
  SUBGOAL_THEN
   `integrally_closed
     (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `ring_carrier (k:A ring)`; `x:B`]
      VALUATION_SUBRING_ADJOIN_INTEGRALLY_CLOSED) THEN
    ASM_REWRITE_TAC[valuation_subring; CARRIER_SUBRING_OF] THEN
    DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions
     (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),
      subfield_generated l (x INSERT IMAGE h (ring_carrier k))) (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     (I:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     (I:B->B) f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `I:B->B`; `f:B`]
     INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_O_ID] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions])
      THEN FIRST_ASSUM(ACCEPT_TAC o
        MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM);
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the minimal polynomial p of f over k(x) *)
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `f:B`] MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = minimal_polynomial
         (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
         I f` THEN
  STRIP_TAC THEN
  (* its coefficients lie in w: w is the only valuation ring over w on k(x) *)
  SUBGOAL_THEN `!j. coeff j (p:(1->num)->B) IN w` (LABEL_TAC "cw") THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `j:num`]
      REGULAR_PROLONGATION_MINPOLY_COEFF_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `vr:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `vr:B->bool`]
      REGULAR_PROLONGATION_EQ_OF_AGREE_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* they lie in k[x], which is integrally closed *)
  SUBGOAL_THEN
   `!j. coeff j (p:(1->num)->B) IN
        ring_carrier
         (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))`
  (LABEL_TAC "ck") THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) (ring_carrier k)`;
                   `f:B`; `j:num`]
      INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_COEFF_SUBFIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a polynomial in x over k that lies in w has coefficients in v *)
  SUBGOAL_THEN
   `!j. coeff j (p:(1->num)->B) IN
        ring_carrier (subring_generated l (x INSERT IMAGE (h:A->B) v))`
  (LABEL_TAC "cv") THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "ck"
     (MP_TAC o REWRITE_RULE[GSYM th; IN_IMAGE] o SPEC `j:num`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "ceq") ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `x:B`]
      SUBRING_GENERATED_ADJOIN_POLY_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
    EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:1->num` THEN
    SUBGOAL_THEN `(m:1->num) = (\u:1. m one)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
    REWRITE_TAC[GSYM COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `q:(1->num)->A`;
                   `(m:1->num) one`]
      REGULAR_PROLONGATION_COEFF_IN_OF_EVAL_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "cw" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* f is a root of the monic polynomial p over v[x] *)
  MP_TAC(ISPECL
   [`subring_generated l (x INSERT IMAGE (h:A->B) v)`; `l:B ring`;
    `I:B->B`; `f:B`;
    `poly_deg
      (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
      (p:(1->num)->B)`;
    `\i. coeff i (p:(1->num)->B)`] INTEGRAL_ELEMENT_FROM_RELATION) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[I_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `f:B`; `p:(1->num)->B`]
     POLY_EXTEND_MONIC_UNIVARIATE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ========================================================================= *)
(* 5. UNIQUENESS OF THE MAP OF PLACES.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two maps of places whose maps of divisors agree on the principal          *)
(* divisors: when the classes of degree 0 are divisible and all places have  *)
(* degree 1, the two maps agree on all places or the first one is constant.  *)
(* (A divisor d of degree 0 is n e plus a principal divisor for every n, so  *)
(* the two images of d differ by a multiple of every n; then apply this to   *)
(* the difference of two places.)                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_MAPS_EQ_OR_CONST_PRINCIPAL =
  let int_lemma = prove
   (`!a:int. (!n. ~(n = 0) ==> (&n:int) divides a) ==> a = &0`,
    GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `num_of_int(abs a) + 1`) THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC)
  and pow_lemma = prove
   (`!k l (h:A->B) d n.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d) n =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0})
              (frag_cmul (&n:int) d)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
    REWRITE_TAC[GSYM(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
     RIGHT_COSET_SUBGROUP_GENERATED)] THEN
    MP_TAC(ISPECL
     [`subgroup_generated
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        {d | curve_divisor_degree (k,l) h d = &0}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`;
      `d:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW) THEN
    ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
                 GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW]) in
  prove
 (`!k l (h:A->B) (r1:(B->bool)->C) r2.
        field l /\
        (!d. d IN curve_principal_divisors (k,l) h
             ==> frag_extend (frag_of o r1) d =
                 frag_extend (frag_of o r2) d) /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
               ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) y n = x)
        ==> (!w. curve_place (k,l) h w ==> r1 w = r2 w) \/
            (!w w'. curve_place (k,l) h w /\ curve_place (k,l) h w'
                    ==> r1 w = r1 w')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "prin") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> frag_extend (frag_of o (r1:(B->bool)->C)) d =
            frag_extend (frag_of o r2) d`
  (LABEL_TAC "deg0") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `c:C` THEN
    ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
    MATCH_MP_TAC int_lemma THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`n:num`;
      `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        (curve_principal_divisors (k,l) h INTER
         {e | curve_divisor_degree (k,l) h e = &0}) d`]) THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(B->bool)frag->bool` MP_TAC) THEN
    REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `e:(B->bool)frag` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "yeq")) MP_TAC) THEN
    USE_THEN "yeq" SUBST1_TAC THEN
    ASM_SIMP_TAC[pow_lemma] THEN
    SUBGOAL_THEN
     `frag_cmul (&n) e IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `e:(B->bool)frag`; `n:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; CONJUNCT2 FREE_ABELIAN_GROUP; IN_INTER] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> USE_THEN "prin" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[FRAG_EXTEND_ADD; FRAG_EXTEND_NEG; FRAG_EXTEND_CMUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:C frag. dest_frag x c`) THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL] THEN
    DISCH_TAC THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC
     `dest_frag (frag_extend (frag_of o (r1:(B->bool)->C)) e) c -
      dest_frag (frag_extend (frag_of o (r2:(B->bool)->C)) e) c` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w'. curve_place (k,l) (h:A->B) w /\ curve_place (k,l) h w'
           ==> frag_sub (frag_of ((r1:(B->bool)->C) w)) (frag_of (r1 w')) =
               frag_sub (frag_of (r2 w)) (frag_of (r2 w'))`
  (LABEL_TAC "pq") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "deg0" (MP_TAC o SPEC
      `frag_sub (frag_of (w:B->bool)) (frag_of w')`) THEN
    REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                 INT_SUB_REFL] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (frag_of (w:B->bool)) UNION
                frag_support (frag_of (w':B->bool))` THEN
    REWRITE_TAC[FRAG_SUPPORT_SUB; FRAG_SUPPORT_OF; UNION_SUBSET;
                SING_SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!w. curve_place (k,l) (h:A->B) w ==> (r1:(B->bool)->C) w = r2 w` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> (r1:(B->bool)->C) w = r1 p`
   (fun th -> MESON_TAC[th]) THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  USE_THEN "pq" (MP_TAC o SPECL [`w:B->bool`; `p:B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
    `\x:C frag. dest_frag x ((r1:(B->bool)->C) p)`) THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness: two maps of places that reduce divisors agree on the places,  *)
(* when the classes of degree 0 of l are divisible. Every principal divisor  *)
(* is the divisor of some f in w with r f not 0, so the two maps of          *)
(* divisors agree on principal divisors; and a map that reduces divisors is  *)
(* not constant, since the fibres over a zero and over a pole of r x are     *)
(* not empty.                                                                *)
(* ------------------------------------------------------------------------- *)

let GOOD_REDUCTION_PLACE_MAP_UNIQUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x pm pm'.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        (!n c. ~(n = 0) /\ c IN group_carrier(curve_pic0 (k,l) h)
               ==> ?c'. c' IN group_carrier(curve_pic0 (k,l) h) /\
                        group_pow (curve_pic0 (k,l) h) c' n = c) /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm P)) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm) d) y =
                     curve_ord fb y (r f)) /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm' P)) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm') d) y =
                     curve_ord fb y (r f))
        ==> !P. curve_place (k,l) h P ==> pm P = pm' P`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co vs ff sh sk cb rp xw tr fin deg div ty dv ty2 dv2" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_RESIDUE_TRANSCENDENTAL_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "dn")) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P ==> curve_place_degree (k,l) h P = 1`
  (LABEL_TAC "d1") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the two maps of divisors agree on principal divisors *)
  SUBGOAL_THEN
   `!d. d IN curve_principal_divisors (k,l) (h:A->B)
        ==> frag_extend (frag_of o (pm:(B->bool)->(C->bool))) d =
            frag_extend (frag_of o pm') d`
  (LABEL_TAC "agree") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg")
     (X_CHOOSE_THEN `g0:B` STRIP_ASSUME_TAC)) THEN
    USE_THEN "rp" (MP_TAC o SPEC `g0:B` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~((r:B->C) (ring_mul l ((h:A->B) (ring_0 k)) g0) = ring_0 fb)` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. curve_place (k,l) (h:A->B) P
          ==> dest_frag d P = curve_ord l P (ring_mul l (h c) g0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `(h:A->B) c`; `g0:B`] CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`]
        CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INT_ADD_LID];
      ALL_TAC] THEN
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `y:C->bool` THEN
    ASM_CASES_TAC
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y`
    THENL
     [USE_THEN "dv" (MP_TAC o SPECL
       [`ring_mul l ((h:A->B) c) g0`; `d:(B->bool)frag`; `y:C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "dv2" (MP_TAC o SPECL
       [`ring_mul l ((h:A->B) c) g0`; `d:(B->bool)frag`; `y:C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q:(B->bool)->(C->bool).
          (!P. curve_place (k,l) (h:A->B) P
               ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb)
                               I (q P))
          ==> dest_frag (frag_extend (frag_of o q) (d:(B->bool)frag)) y =
              &0`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    X_GEN_TAC `q:(B->bool)->(C->bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
    MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [USE_THEN "dg" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((q:(B->bool)->(C->bool)) P)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `pm:(B->bool)->(C->bool)`;
    `pm':(B->bool)->(C->bool)`] CURVE_PLACE_MAPS_EQ_OR_CONST_PRINCIPAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
  (* a zero y0 and a pole y1 of r x on the residue curve *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`I:C->C`; `subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
    `(r:B->C) x`] TRANSCENDENTAL_VALUATION_SUBRING_EXISTS) THEN
  MP_TAC(ISPECL
   [`I:C->C`; `subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
    `ring_inv fb ((r:B->C) x)`] TRANSCENDENTAL_VALUATION_SUBRING_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:C->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (y0:C->bool) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (y1:C->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y0:C->bool`; `(r:B->C) x`] CURVE_PLACE_FUNCTION_FIELD) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~(ring_inv fb ((r:B->C) x) IN y0)` THEN
      ASM_SIMP_TAC[RING_INV];
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y1:C->bool`; `(r:B->C) x`] CURVE_PLACE_FUNCTION_FIELD) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~((r:B->C) x IN y1)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) x IN y0` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring (fb:C ring) y0`) THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o SPEC `(r:B->C) x` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the fibres of pm over them are not empty *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
   REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sum")] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
        ~(curve_ord fb y ((r:B->C) x) = &0)
        ==> ?P. curve_place (k,l) (h:A->B) P /\
                (pm:(B->bool)->(C->bool)) P = y`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
    USE_THEN "sum" (MP_TAC o SPECL [`x:B`; `y:C->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{P | curve_place (k,l) (h:A->B) P /\
           (pm:(B->bool)->(C->bool)) P = y /\
           ~(curve_ord l P (x:B) = &0)} = {}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `P:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ISUM_CLAUSES] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "fib" (MP_TAC o SPEC `y0:C->bool`) THEN
  USE_THEN "fib" (MP_TAC o SPEC `y1:C->bool`) THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ (p /\ q ==> r) ==> (a ==> p) ==> (b ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y1:C->bool`; `(r:B->C) x`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y0:C->bool`; `(r:B->C) x`] CURVE_PLACE_UNIT_ORD) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `P1:B->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o SPECL [`P0:B->bool`; `P1:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(r:B->C) x IN y0` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* So, for a good reduction with divisible classes of degree 0, EVERY map of *)
(* places that reduces divisors has the pole law, the pointwise law and the  *)
(* coordinates.                                                              *)
(* ------------------------------------------------------------------------- *)

let GOOD_REDUCTION_PLACE_MAP_LAWS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x pm.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        curve_genus (subfield_generated fb (IMAGE s v),fb) I =
        curve_genus (k,l) h /\
        (!n c. ~(n = 0) /\ c IN group_carrier(curve_pic0 (k,l) h)
               ==> ?c'. c' IN group_carrier(curve_pic0 (k,l) h) /\
                        group_pow (curve_pic0 (k,l) h) c' n = c) /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm P)) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm) d) y =
                     curve_ord fb y (r f))
        ==> (!P. curve_place (k,l) h P
                 ==> (r x IN pm P <=>
                      ?a. a IN v /\
                          &0 < curve_ord l P (ring_sub l x (h a)))) /\
            (!P e. curve_place (k,l) h P /\ e IN w /\
                   (!P'. curve_place (k,l) h P' /\ pm P' = pm P ==> e IN P')
                   ==> r e IN pm P /\ curve_eval (k,l) h P e IN v /\
                       curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                  (pm P) (r e) =
                       s (curve_eval (k,l) h P e)) /\
            (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> ?z. z IN w /\ curve_ord fb y (r z) = &1 /\
                         (!P. curve_place (k,l) h P /\ pm P = y
                              ==> z IN P))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co vs ff sh sk cb rp xw tr fin deg gen div ty dv" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    GOOD_REDUCTION_PLACE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm1:(B->bool)->(C->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ty1") (CONJUNCTS_THEN2 (LABEL_TAC "dv1")
     (CONJUNCTS_THEN2 (LABEL_TAC "po1")
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "co1")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                 `pm:(B->bool)->(C->bool)`; `pm1:(B->bool)->(C->bool)`]
    GOOD_REDUCTION_PLACE_MAP_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "dv1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "eq")] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC REGULAR_PROLONGATION_PLACE_MAP_POINTWISE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "co1" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "eq" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* Automorphisms. Let sg be an automorphism of l over an automorphism t of   *)
(* k that maps v into itself, and ph an automorphism of fb, such that sg     *)
(* maps w into itself with r (sg f) = ph (r f). Then a map of places that    *)
(* reduces divisors commutes with them: pm (sg P) = ph (pm P). (The map      *)
(* P -> ph^-1 (pm (sg P)) reduces divisors as well; the uniqueness.)         *)
(* ------------------------------------------------------------------------- *)

let GOOD_REDUCTION_PLACE_MAP_SEMILINEAR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x pm sg t ph.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        (!n c. ~(n = 0) /\ c IN group_carrier(curve_pic0 (k,l) h)
               ==> ?c'. c' IN group_carrier(curve_pic0 (k,l) h) /\
                        group_pow (curve_pic0 (k,l) h) c' n = c) /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm P)) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm) d) y =
                     curve_ord fb y (r f)) /\
        ring_automorphism l sg /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> sg (h c) = h (t c)) /\
        (!a. a IN v ==> t a IN v) /\
        ring_automorphism fb ph /\
        (!f. f IN w ==> sg f IN w /\ r (sg f) = ph (r f))
        ==> !P. curve_place (k,l) h P
                ==> pm (IMAGE sg P) = IMAGE ph (pm P)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe ac co vs ff sh sk cb rp xw tr fin deg div ty dv asg at st tv aph sr"
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cv" o CONJUNCT1) THEN
  (* the inverses of sg, t, ph *)
  USE_THEN "asg" (X_CHOOSE_THEN `sg':B->B` (LABEL_TAC "isg") o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  USE_THEN "at" (X_CHOOSE_THEN `t':A->A` (LABEL_TAC "it") o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  USE_THEN "aph" (X_CHOOSE_THEN `ph':C->C` (LABEL_TAC "iph") o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  USE_THEN "isg" (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  USE_THEN "it" (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  USE_THEN "iph" (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (sg:B->B) /\ ring_homomorphism (fb,fb) (ph:C->C)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "isg" MP_TAC THEN USE_THEN "iph" MP_TAC THEN
    SIMP_TAC[ring_isomorphisms];
    ALL_TAC] THEN
  (* sg w = w *)
  SUBGOAL_THEN `!f:B. f IN ring_carrier l /\ sg f IN w ==> f IN w`
  (LABEL_TAC "ws") THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(f:B) IN w` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rp" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [regular_prolongation]) THEN
    SUBGOAL_THEN `~(f:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(ring_0 (l:B ring) IN w)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (f:B) IN w` ASSUME_TAC THENL
     [MP_TAC(ASSUME `valuation_subring (l:B ring) w`) THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) (ring_inv l f) = ring_0 fb` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]; ALL_TAC] THEN
    USE_THEN "sr" (MP_TAC o SPEC `ring_inv l (f:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `f:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(sg:B->B) f IN ring_carrier l /\ ~(sg f = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(f:B = ring_0 l)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `f = (sg':B->B) ((sg:B->B) f)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  (* t v = v *)
  SUBGOAL_THEN `!a:A. a IN ring_carrier k /\ t a IN v ==> a IN v`
  (LABEL_TAC "vt") THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    USE_THEN "rp" (MP_TAC o SPEC `a:A` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ws" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* ph maps the residue field of v onto itself, and so does its inverse *)
  SUBGOAL_THEN `!a:A. a IN v ==> (ph:C->C) (s a) = s ((t:A->A) a)`
  (LABEL_TAC "ps") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "cv" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sr" (MP_TAC o SPEC `(h:A->B) a`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    USE_THEN "st" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cv" (MP_TAC o SPEC `(t:A->A) a`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `IMAGE (ph:C->C) (IMAGE (s:A->C) v) = IMAGE s v`
  (LABEL_TAC "pk") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(s:A->C) ((t':A->A) a)` THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [USE_THEN "cv" (MP_TAC o SPEC `a:A`) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(t':A->A) a IN v` ASSUME_TAC THENL
       [USE_THEN "vt" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `(t':A->A) a` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_isomorphisms (fb,fb) ((ph':C->C),(ph:C->C))`
  (LABEL_TAC "iph'") THENL
   [ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM] THEN USE_THEN "iph" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:A->C) v SUBSET ring_carrier fb` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated fb (IMAGE (s:A->C) v) =
    subfield_generated fb (IMAGE s v)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (subfield_generated fb (IMAGE (s:A->C) v),
      subfield_generated fb (IMAGE s v)) (ph':C->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`fb:C ring`; `fb:C ring`; `IMAGE (s:A->C) v`; `IMAGE (s:A->C) v`;
      `ph':C->C`] RING_ISOMORPHISM_BETWEEN_SUBRINGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_isomorphism] THEN EXISTS_TAC `ph:C->C` THEN
      USE_THEN "iph'" ACCEPT_TAC;
      USE_THEN "pk" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) THEN
      MP_TAC(ISPECL
       [`fb:C ring`; `fb:C ring`; `ph:C->C`; `ph':C->C`;
        `IMAGE (s:A->C) v`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* places and orders under sg, and under the inverse of ph *)
  MP_TAC(ISPECL
   [`k:A ring`; `k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `h:A->B`;
    `t:A->A`; `sg:B->B`] CURVE_PLACE_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ring_automorphism]; INTRO_TAC "g1 g2 g3 g4 g5"] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`;
    `subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb:C ring`;
    `I:C->C`; `I:C->C`; `ph':C->C`; `ph':C->C`] CURVE_PLACE_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM] THEN
    REWRITE_TAC[ring_isomorphism] THEN EXISTS_TAC `ph:C->C` THEN
    USE_THEN "iph'" ACCEPT_TAC;
    INTRO_TAC "q1 q2 q3 q4 q5"] THEN
  (* the map P -> ph^-1 (pm (sg P)) *)
  SUBGOAL_THEN
   `?pm2:(B->bool)->(C->bool).
        !P. pm2 P = IMAGE (ph':C->C) (pm (IMAGE (sg:B->B) P))`
  (X_CHOOSE_THEN `pm2:(B->bool)->(C->bool)` (LABEL_TAC "p2")) THENL
   [EXISTS_TAC
     `\P:B->bool. IMAGE (ph':C->C)
                   ((pm:(B->bool)->(C->bool)) (IMAGE (sg:B->B) P))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
   REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "sum")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `x:B`; `pm:(B->bool)->(C->bool)`;
    `pm2:(B->bool)->(C->bool)`] GOOD_REDUCTION_PLACE_MAP_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "q1" MATCH_MP_TAC THEN USE_THEN "ty" MATCH_MP_TAC THEN
      USE_THEN "g1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:B`; `d:(B->bool)frag`; `y:C->bool`] THEN
    INTRO_TAC "fw rf dg dc py" THEN
    USE_THEN "q2" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':C->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "py'") (LABEL_TAC "yy"))) THEN
    USE_THEN "sr" (MP_TAC o SPEC `f:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sw") (LABEL_TAC "rs")) THEN
    SUBGOAL_THEN
     `(f:B) IN ring_carrier l /\ (r:B->C) f IN ring_carrier fb`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ASSUME `(w:B->bool) SUBSET ring_carrier l`) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    (* the order at y of r f is the order at y' of r (sg f) *)
    SUBGOAL_THEN
     `curve_ord fb y ((r:B->C) f) = curve_ord fb y' (r ((sg:B->B) f))`
    SUBST1_TAC THENL
     [USE_THEN "q4" (MP_TAC o SPECL [`y':C->bool`; `(ph:C->C) ((r:B->C) f)`])
      THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "yy" SUBST1_TAC THEN USE_THEN "rs" SUBST1_TAC THEN
      SUBGOAL_THEN `(ph':C->C) ((ph:C->C) ((r:B->C) f)) = r f` SUBST1_TAC
      THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((r:B->C) ((sg:B->B) f) = ring_0 fb)` ASSUME_TAC THENL
     [USE_THEN "rs" SUBST1_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~((r:B->C) f = ring_0 fb)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(r:B->C) f = (ph':C->C) ((ph:C->C) (r f))` SUBST1_TAC
      THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "sum" (MP_TAC o SPECL [`(sg:B->B) f`; `y':C->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
    SUBGOAL_THEN
     `!P. ~(dest_frag (d:(B->bool)frag) P = &0)
          ==> curve_place (k,l) (h:A->B) P`
    (LABEL_TAC "sup") THENL
     [USE_THEN "dg" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{P | curve_place (k,l) (h:A->B) P /\
           (pm:(B->bool)->(C->bool)) P = y' /\
           ~(curve_ord l P ((sg:B->B) f) = &0)} =
      IMAGE (IMAGE sg)
            {P | P IN frag_support (d:(B->bool)frag) /\
                 (pm2:(B->bool)->(C->bool)) P = y}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; frag_support] THEN
      X_GEN_TAC `Q:B->bool` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        USE_THEN "g2" (MP_TAC o SPEC `Q:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `P:B->bool` THEN ASM_SIMP_TAC[] THEN
        USE_THEN "g4" (MP_TAC o SPECL [`P:B->bool`; `f:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `P:B->bool`
         (CONJUNCTS_THEN2 SUBST1_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
        USE_THEN "p2" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
        SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
         [USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `~(curve_ord l P (f:B) = &0)` ASSUME_TAC THENL
         [USE_THEN "dc" (MP_TAC o SPEC `P:B->bool`) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (sg:B->B) P)`
        ASSUME_TAC THENL
         [USE_THEN "g1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN
        USE_THEN "q3" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`IMAGE (sg:B->B)`; `\Q:B->bool. curve_ord l Q ((sg:B->B) f)`;
      `{P | P IN frag_support (d:(B->bool)frag) /\
            (pm2:(B->bool)->(C->bool)) P = y}`] ISUM_IMAGE) THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
      USE_THEN "g3" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "eq")] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "eq" (MP_TAC o SPEC `P:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "p2" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`fb:C ring`; `fb:C ring`; `ph':C->C`; `ph:C->C`;
    `(pm:(B->bool)->(C->bool)) (IMAGE (sg:B->B) P)`]
   RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) (IMAGE (sg:B->B) P))`
  MP_TAC THENL
   [USE_THEN "ty" MATCH_MP_TAC THEN USE_THEN "g1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := curvegoodplace_saved_interface;;
type_invention_error := curvegoodplace_saved_tie;;
