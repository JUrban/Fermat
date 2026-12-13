(* ========================================================================= *)
(* Integrality of a regular differential of the q-expansion function field   *)
(* of a group G containing Gamma_1(M), over an algebraically closed field k  *)
(* that is algebraic over the rationals: if x dJ is regular (J the series    *)
(* of the j-invariant), then                                                 *)
(*   x^6 J^4 (J - 1728)^3            is integral over k[J],                  *)
(*   x^(2n) J^(n+1) (J - 1728)^n     is integral over k[1/J],                *)
(* n the degree of the field over k(J).                                      *)
(*                                                                           *)
(* At a place w where J has the value c, e = ord_w(J - c) is at most 3, at   *)
(* most 2 for c = 1728 and 1 for c other than 0 and 1728                     *)
(* (ORD_J_LE_THREE_TWO_ONE_LBC_QEXP_FIELD), dJ has order e - 1 and so x has  *)
(* order at least 1 - e; at a pole of J of order e, at most n, x has order   *)
(* at least e + 1. The first part of the file is general (a curve over a     *)
(* field, a transcendental element t in the place of J): the lemmas on the   *)
(* orders are those inside the proof of X0_FULL_REGDIFF_INTEGRAL of          *)
(* FLT/modcurve_regdiffint.ml, made top-level.                               *)
(*                                                                           *)
(*   CURVE_REGULAR_SMUL_D_INTEGRAL_AT_FINITE_PLACE, _AT_INFINITE_PLACE       *)
(*   ISINTEGRAL_AND_ISINTEGRAL_OF_SMUL_D_MEM_REGULAR_DIFFS_QEXP_FIELD        *)
(* ========================================================================= *)

let mg_diff_regint_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_exist.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_ring.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_galois.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_qexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_j0places.ml";;
type_invention_error := false;;
needs "FLT/modcurve_j1728places.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/complexaux.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/zerologderiv.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jorderstab.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_periodalong.ml";;
type_invention_error := false;;
needs "FLT/modcurve_periodparabolic.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_places.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_forms.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_ram.ml";;
type_invention_error := true;;

let mg_diff_regint_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Orders of x dt at a place of a curve, by the value of t at the place.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_REGULAR_SMUL_D_NONNEG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool) (x:B) (f:B).
     ring_char k = 0 /\ field k /\ field_extension (k,l) h /\
     t IN ring_carrier l /\ transcendental_over (k,l) h t /\
     finite_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     separable_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
     f IN w /\
     SND(kahler_module (k,l) h) x (kahler_d (k,l) h t) =
     SND(kahler_module (k,l) h) f (kahler_d (k,l) h (curve_uniformizer l w))
     ==> &0 <= curve_ord l w x +
               curve_ord l w (curve_kahler_coeff (k,l) h
                 (curve_uniformizer l w) (kahler_d (k,l) h t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
    `curve_uniformizer (l:B ring) w`; `f:B`]
    CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
    `x:B`; `kahler_d (k,l) (h:A->B) t`] CURVE_ORD_DIFF_SMUL_CHAR0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
    MATCH_MP_TAC KAHLER_D_NONZERO_SEPARABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_MESON_TAC[CURVE_PLACE_ORD_NONNEG]);;

let CURVE_ORD_DIFF_D_AT_VALUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool) (c:A).
     ring_char k = 0 /\ field_extension (k,l) h /\ t IN ring_carrier l /\
     finite_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     curve_place (k,l) h w /\ c IN ring_carrier k
     ==> (&0 < curve_ord l w (ring_sub l t (h c))
          ==> curve_ord l w (curve_kahler_coeff (k,l) h
                (curve_uniformizer l w) (kahler_d (k,l) h t)) =
              curve_ord l w (ring_sub l t (h c)) - &1) /\
         (curve_ord l w t < &0
          ==> curve_ord l w (curve_kahler_coeff (k,l) h
                (curve_uniformizer l w) (kahler_d (k,l) h t)) =
              curve_ord l w t - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
      `ring_sub l (t:B) (h(c:A))`] CURVE_ORD_DIFF_D_EQ_CHAR0) THEN
    ASM_SIMP_TAC[RING_SUB; KAHLER_D_SUB_CONST_LOCAL;
                 INT_ARITH `!x:int. &0 < x ==> ~(x = &0)`];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
      `t:B`] CURVE_ORD_DIFF_D_EQ_CHAR0) THEN
    ASM_SIMP_TAC[INT_ARITH `!x:int. x < &0 ==> ~(x = &0)`]]);;

let CURVE_PLACE_VALUE_ORD_POS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool).
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\ transcendental_over (k,l) h t /\
     t IN w
     ==> ?c. c IN ring_carrier k /\ &0 < curve_ord l w (ring_sub l t (h c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_EVAL_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> (p \/ q ==> r)`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[transcendental_over; ALGEBRAIC_OVER_IMAGE;
                  CURVE_EVAL_IN_CARRIER];
    DISCH_TAC THEN EXISTS_TAC `curve_eval (k,l) (h:A->B) w t` THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]]);;

let RING_SUB_SPLIT_LEMMA = prove
 (`!(l:B ring) (t:B) (a:B) (b:B).
     t IN ring_carrier l /\ a IN ring_carrier l /\ b IN ring_carrier l
     ==> ring_sub l t b = ring_add l (ring_sub l a b) (ring_sub l t a)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CURVE_ORD_SUB_CONST_AT_VALUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool) (c:A) (d:A).
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     t IN ring_carrier l /\ transcendental_over (k,l) h t /\
     c IN ring_carrier k /\ d IN ring_carrier k
     ==> (&0 < curve_ord l w (ring_sub l t (h c)) /\ ~(c = d)
          ==> curve_ord l w (ring_sub l t (h d)) = &0) /\
         (curve_ord l w t < &0
          ==> curve_ord l w (ring_sub l t (h d)) = curve_ord l w t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ (h:A->B) d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!e:A. e IN ring_carrier k ==> ~(t = (h:A->B) e)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over; ALGEBRAIC_OVER_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ring_sub l t ((h:A->B) d) =
                  ring_add l (h(ring_sub k c d)) (ring_sub l t (h c))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:A`; `d:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUB_SPLIT_LEMMA THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l w ((h:A->B)(ring_sub k c d)) = &0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `(h:A->B)(ring_sub k c d)`; `ring_sub l t ((h:A->B) c)`]
      CURVE_ORD_ADD_SMALL) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SUB];
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM; ring_monomorphism;
                    RING_HOMOMORPHISM_0; RING_0; RING_SUB; RING_SUB_EQ_0]];
    SUBGOAL_THEN `curve_ord l w (ring_neg l ((h:A->B) d)) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `(h:A->B) d`] CURVE_ORD_NEG) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `d:A`] CURVE_ORD_CONST) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `t:B`; `ring_neg l ((h:A->B) d)`] CURVE_ORD_ADD_SMALL) THEN
    ASM_SIMP_TAC[RING_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_0]]);;

let REGDIFF_ORD_ARITH_FINITE = prove
 (`!(ox:int) (J:int) (K:int) (e:int) (D:int) (p:bool) (q:bool).
     &0 <= ox + D /\ D = e - &1 /\ &0 < e /\ e <= &3 /\
     (p ==> J = e /\ K = &0) /\ (q ==> J = &0 /\ K = e /\ e <= &2) /\
     (~p /\ ~q ==> J = &0 /\ K = &0 /\ e = &1)
     ==> &0 <= &6 * ox + &4 * J + &3 * K`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN
  ASM_CASES_TAC `q:bool` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let REGDIFF_ORD_ARITH_INFINITE = prove
 (`!(ox:int) (J:int) (K:int) (e:int) (D:int) (s:num) (q:bool).
     &0 <= ox + D /\
     ((J = --e /\ K = J /\ D = J - &1 /\ &0 < e /\ e <= &s) \/
      (J = &0 /\ D = e - &1 /\ &0 < e /\ e <= &2 /\ (q ==> K = e) /\
       (~q ==> K = &0 /\ e = &1)))
     ==> &0 <= (&2 * &s) * ox + (&s + &1) * J + &s * K`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `&s * (e + &1) <= &s * (ox:int)` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
      ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th)))) THEN
    ASM_CASES_TAC `q:bool` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    (SUBGOAL_THEN `&s * (&1 - e) <= &s * (ox:int) /\ &s * e <= &s * &2`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
      ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC])]);;

let CURVE_TRANSCENDENTAL_SUB_CONST_NONZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (d:A).
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     t IN ring_carrier l /\ d IN ring_carrier k
     ==> h d IN ring_carrier l /\ ~(ring_sub l t (h d) = ring_0 l) /\
         ~(t = ring_0 l) /\ ring_sub l t (h (ring_0 k)) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) d IN ring_carrier l /\ h (ring_0 k) = ring_0 l /\
                h (ring_0 k) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e:A. e IN ring_carrier (k:A ring)
                ==> ~(ring_sub (l:B ring) (t:B) ((h:A->B) e) = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) e IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
    ASM_MESON_TAC[ALGEBRAIC_OVER_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN
  ASM_MESON_TAC[RING_0; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The two place lemmas. Here t is transcendental over an algebraically      *)
(* closed field k of characteristic 0, the field l is finite and separable   *)
(* over k(t), c1 is a nonzero constant (1728 below), and at the place w the  *)
(* ramification of t over a value c is at most 3, at most 2 for c = c1, and  *)
(* 1 for c other than 0 and c1. If x dt is regular at w then                 *)
(* x^6 t^4 (t - c1)^3 is integral at w when t is, and                        *)
(* x^(2s) t^(s+1) (t - c1)^s is integral at w when 1/t is and a pole of t    *)
(* at w has order at most s.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_SMUL_D_INTEGRAL_AT_FINITE_PLACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) t c1 w x.
     algebraically_closed_field k /\ ring_char k = 0 /\
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     finite_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     separable_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     c1 IN ring_carrier k /\ ~(c1 = ring_0 k) /\
     curve_place (k,l) h w /\
     (!c. c IN ring_carrier k /\ &0 < curve_ord l w (ring_sub l t (h c))
          ==> curve_ord l w (ring_sub l t (h c)) <= &3 /\
              (c = c1 ==> curve_ord l w (ring_sub l t (h c)) <= &2) /\
              (~(c = ring_0 k) /\ ~(c = c1)
               ==> curve_ord l w (ring_sub l t (h c)) = &1)) /\
     x IN ring_carrier l /\ ~(x = ring_0 l) /\ t IN w /\
     (?f. f IN w /\
          SND(kahler_module (k,l) h) x (kahler_d (k,l) h t) =
          SND(kahler_module (k,l) h) f
            (kahler_d (k,l) h (curve_uniformizer l w)))
     ==> ring_mul l (ring_mul l (ring_pow l x 6) (ring_pow l t 4))
                    (ring_pow l (ring_sub l t (h c1)) 3) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l /\ field (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) w = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
    EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`]
    CURVE_PLACE_VALUE_ORD_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `x:B`; `f:B`] CURVE_ORD_REGULAR_SMUL_D_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `c:A`] CURVE_ORD_DIFF_D_AT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                 `ring_0 (k:A ring)`]
    CURVE_TRANSCENDENTAL_SUB_CONST_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `c1:A`]
    CURVE_TRANSCENDENTAL_SUB_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[RING_0] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `c:A`; `ring_0 (k:A ring)`]
    CURVE_ORD_SUB_CONST_AT_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `c:A`; `c1:A`] CURVE_ORD_SUB_CONST_AT_VALUE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  W(fun (_,g) -> MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; lhand g]
   CURVE_PLACE_IN_IFF_ORD_NONNEG)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
               ARITH_EQ] THEN
  MP_TAC(ISPECL
   [`curve_ord (l:B ring) w (x:B)`; `curve_ord (l:B ring) w (t:B)`;
    `curve_ord (l:B ring) w (ring_sub l t ((h:A->B) c1))`;
    `curve_ord (l:B ring) w (ring_sub l t ((h:A->B) c))`;
    `curve_ord l w
      (curve_kahler_coeff (k:A ring,l:B ring) h (curve_uniformizer l w)
         (kahler_d (k,l) h t))`;
    `c = ring_0 (k:A ring)`; `(c:A) = c1`] REGDIFF_ORD_ARITH_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
    ASM_SMT_TAC[];
    INT_ARITH_TAC]);;

let CURVE_REGULAR_SMUL_D_INTEGRAL_AT_INFINITE_PLACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) t c1 s w x.
     algebraically_closed_field k /\ ring_char k = 0 /\
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     finite_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     separable_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     c1 IN ring_carrier k /\ ~(c1 = ring_0 k) /\
     curve_place (k,l) h w /\
     (!c. c IN ring_carrier k /\ &0 < curve_ord l w (ring_sub l t (h c))
          ==> curve_ord l w (ring_sub l t (h c)) <= &3 /\
              (c = c1 ==> curve_ord l w (ring_sub l t (h c)) <= &2) /\
              (~(c = ring_0 k) /\ ~(c = c1)
               ==> curve_ord l w (ring_sub l t (h c)) = &1)) /\
     (curve_ord l w t < &0 ==> --(curve_ord l w t) <= &s) /\
     x IN ring_carrier l /\ ~(x = ring_0 l) /\ ring_inv l t IN w /\
     (?f. f IN w /\
          SND(kahler_module (k,l) h) x (kahler_d (k,l) h t) =
          SND(kahler_module (k,l) h) f
            (kahler_d (k,l) h (curve_uniformizer l w)))
     ==> ring_mul l (ring_mul l (ring_pow l x (2 * s)) (ring_pow l t (s + 1)))
                    (ring_pow l (ring_sub l t (h c1)) s) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l /\ field (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) w = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
    EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `x:B`; `f:B`] CURVE_ORD_REGULAR_SMUL_D_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                 `ring_0 (k:A ring)`]
    CURVE_TRANSCENDENTAL_SUB_CONST_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `c1:A`]
    CURVE_TRANSCENDENTAL_SUB_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[RING_0] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l (t:B)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_INV] THEN DISCH_TAC THEN
  W(fun (_,g) -> MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; lhand g]
   CURVE_PLACE_IN_IFF_ORD_NONNEG)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
               ARITH_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN
  ASM_CASES_TAC `&0 < --(curve_ord (l:B ring) w (t:B))` THENL
   [FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[INT_NEG_GT0]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                   `ring_0 (k:A ring)`] CURVE_ORD_DIFF_D_AT_VALUE) THEN
    ASM_REWRITE_TAC[RING_0] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                   `ring_0 (k:A ring)`; `c1:A`]
      CURVE_ORD_SUB_CONST_AT_VALUE) THEN
    ASM_REWRITE_TAC[RING_0] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `--(curve_ord (l:B ring) w (t:B)) <= &s` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`curve_ord (l:B ring) w (x:B)`; `curve_ord (l:B ring) w (t:B)`;
      `curve_ord (l:B ring) w (ring_sub l t ((h:A->B) c1))`;
      `--(curve_ord (l:B ring) w (t:B))`;
      `curve_ord l w
        (curve_kahler_coeff (k:A ring,l:B ring) h (curve_uniformizer l w)
           (kahler_d (k,l) h t))`;
      `s:num`; `F`] REGDIFF_ORD_ARITH_INFINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INT_NEG_NEG]; REWRITE_TAC[INT_ADD_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord (l:B ring) w (t:B) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ARITH `!x:int. &0 <= --x /\ ~(&0 < --x) ==> x = &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`]
    CURVE_PLACE_VALUE_ORD_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_LT_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `c:A`] CURVE_ORD_DIFF_D_AT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
    is_forall(concl th) && type_of(fst(dest_forall(concl th))) = `:A`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
                 `c:A`; `c1:A`] CURVE_ORD_SUB_CONST_AT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_ord l w (ring_sub l t ((h:A->B) c)) <= &2`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `(c:A) = c1` THENL
     [ASM_SMT_TAC[];
      SUBGOAL_THEN `curve_ord l w (ring_sub l t ((h:A->B) c)) = &1`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; INT_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`curve_ord (l:B ring) w (x:B)`; `curve_ord (l:B ring) w (t:B)`;
    `curve_ord (l:B ring) w (ring_sub l t ((h:A->B) c1))`;
    `curve_ord (l:B ring) w (ring_sub l t ((h:A->B) c))`;
    `curve_ord l w
      (curve_kahler_coeff (k:A ring,l:B ring) h (curve_uniformizer l w)
         (kahler_d (k,l) h t))`;
    `s:num`; `(c:A) = c1`] REGDIFF_ORD_ARITH_INFINITE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[INT_ADD_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of G containing Gamma_1(M).                *)
(* ------------------------------------------------------------------------- *)

let ISINTEGRAL_AND_ISINTEGRAL_OF_SMUL_D_MEM_REGULAR_DIFFS_QEXP_FIELD = prove
 (`!(k:B ring) (h:real->B) M G x s.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G /\
     x IN ring_carrier(qexp_function_field_c k G) /\
     SND(kahler_module (k,qexp_function_field_c k G) (laurent_const k)) x
       (kahler_d (k,qexp_function_field_c k G) (laurent_const k)
                 (modular_jq k)) IN
     curve_regular_differentials (k,qexp_function_field_c k G)
                                 (laurent_const k) /\
     s = extension_degree
          (subfield_generated (qexp_function_field_c k G)
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k G) I
     ==> integral_element
          (subring_generated (qexp_function_field_c k G)
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k G) I
          (ring_mul (qexp_function_field_c k G)
            (ring_mul (qexp_function_field_c k G)
              (ring_pow (qexp_function_field_c k G) x 6)
              (ring_pow (qexp_function_field_c k G) (modular_jq k) 4))
            (ring_pow (qexp_function_field_c k G)
              (ring_sub (qexp_function_field_c k G) (modular_jq k)
                 (laurent_const k (ring_of_num k 1728))) 3)) /\
         integral_element
          (subring_generated (qexp_function_field_c k G)
             (ring_inv (qexp_function_field_c k G) (modular_jq k) INSERT
              IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k G) I
          (ring_mul (qexp_function_field_c k G)
            (ring_mul (qexp_function_field_c k G)
              (ring_pow (qexp_function_field_c k G) x (2 * s))
              (ring_pow (qexp_function_field_c k G) (modular_jq k) (s + 1)))
            (ring_pow (qexp_function_field_c k G)
              (ring_sub (qexp_function_field_c k G) (modular_jq k)
                 (laurent_const k (ring_of_num k 1728))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_regular_differentials; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "reg" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group G)` ASSUME_TAC THENL
   [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `~(ring_of_num (k:B ring) 1728 = ring_0 k)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `fl = qexp_function_field_c (k:B ring) G` THEN
  ABBREV_TAC
   `s = extension_degree
         (subfield_generated fl
            (modular_jq k INSERT
             IMAGE (laurent_const k) (ring_carrier (k:B ring))),fl)
         (I:mgd_lb->mgd_lb)` THEN
  SUBGOAL_THEN
   `!w c. curve_place (k,fl) (laurent_const k) w /\ c IN ring_carrier k /\
          &0 < curve_ord fl w
                (ring_sub fl (modular_jq k) (laurent_const (k:B ring) c))
          ==> curve_ord fl w
                (ring_sub fl (modular_jq k) (laurent_const k c)) <= &3 /\
              (c = ring_of_num k 1728
               ==> curve_ord fl w
                    (ring_sub fl (modular_jq k) (laurent_const k c)) <= &2) /\
              (~(c = ring_0 k) /\ ~(c = ring_of_num k 1728)
               ==> curve_ord fl w
                    (ring_sub fl (modular_jq k) (laurent_const k c)) = &1)`
  (LABEL_TAC "ram") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `G:mat2->bool`; `k:B ring`; `h:real->B`; `w:mgd_lb->bool`]
     ORD_J_LE_THREE_TWO_ONE_LBC_QEXP_FIELD) THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_JQ_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(CONJUNCT2 th)] THEN ASSUME_TAC(CONJUNCT1 th)) THEN
    MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_RING_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `c = ring_0 (k:B ring)` THENL
     [UNDISCH_TAC `c = ring_0 (k:B ring)` THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `c = ring_of_num (k:B ring) 1728` THENL
     [UNDISCH_TAC `c = ring_of_num (k:B ring) 1728` THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INT_ARITH `x <= &2 ==> x:int <= &3`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `&0 < curve_ord fl w
            (ring_sub fl (modular_jq k) (laurent_const (k:B ring) c))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `fl:mgd_lb ring`; `laurent_const (k:B ring)`;
                 `modular_jq (k:B ring)`] CURVE_POLES_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:(mgd_lb->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,fl) (laurent_const k) w /\
        curve_ord fl w (modular_jq (k:B ring)) < &0
        ==> --(curve_ord fl w (modular_jq k)) <= &s`
  (LABEL_TAC "pole") THENL
   [MP_TAC(ISPECL
     [`\w:mgd_lb->bool. --(curve_ord fl w (modular_jq (k:B ring)))`;
      `&s:int`; `ps:(mgd_lb->bool)->bool`] ISUM_POS_BOUND) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:mgd_lb->mgd_lb`;
      `subfield_generated fl
         (modular_jq k INSERT
          IMAGE (laurent_const k) (ring_carrier (k:B ring)))`;
      `fl:mgd_lb ring`] EXTENSION_DEGREE_EQ_0) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN
      MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `fl:mgd_lb ring`; `laurent_const (k:B ring)`;
                 `modular_jq (k:B ring)`; `ring_of_num (k:B ring) 1728`]
    CURVE_TRANSCENDENTAL_SUB_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
  EXISTS_TAC `modular_jq (k:B ring)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_INV] THEN
  X_GEN_TAC `w:mgd_lb->bool` THEN STRIP_TAC THEN
  (ASM_CASES_TAC `x = ring_0 (fl:mgd_lb ring)` THENL
    [ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; MULT_EQ_0] THEN
     ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_SUB] THEN
     MP_TAC(ISPECL [`k:B ring`; `fl:mgd_lb ring`; `laurent_const (k:B ring)`;
                    `w:mgd_lb->bool`; `ring_0 (fl:mgd_lb ring)`]
       CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
     ASM_REWRITE_TAC[RING_0; CURVE_ORD_0; INT_LE_REFL];
     FIRST [MATCH_MP_TAC CURVE_REGULAR_SMUL_D_INTEGRAL_AT_FINITE_PLACE;
            MATCH_MP_TAC CURVE_REGULAR_SMUL_D_INTEGRAL_AT_INFINITE_PLACE] THEN
     EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
     REPEAT CONJ_TAC THEN
     FIRST
      [X_GEN_TAC `c:B` THEN STRIP_TAC THEN
       USE_THEN "ram" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
       DISCH_TAC THEN USE_THEN "pole" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
       USE_THEN "reg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]));;

remove_type_abbrev "mgd_lb";;
the_interface := mg_diff_regint_saved_interface;;
type_invention_error := mg_diff_regint_saved_tie;;
