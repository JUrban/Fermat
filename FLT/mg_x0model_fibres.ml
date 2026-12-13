(* ========================================================================= *)
(* Fibres of a component chart: how the laws of a chart (regularity, degree, *)
(* pointwise evaluation, discs) follow from each other on one fibre, and how *)
(* a chart is extended over further fibres. General theory: no modular curve *)
(* occurs in this file.                                                      *)
(*                                                                           *)
(* Setting: a regular prolongation (w,r) of a valuation subring v of k to a  *)
(* function field l over k (h: k -> l) with residue field fb                 *)
(* (regular_prolongation, FLT/curveprolong.ml), a place y of fb over the     *)
(* residue field of v, and a FIBRE d: a set of places of l of degree 1.      *)
(* The laws of a component chart (component_chart,                           *)
(* FLT/curveresiduedisc.ml), read on one fibre, are                          *)
(*   regularity: f in w regular on d ==> r f regular at y;                   *)
(*   degree:     g in w, r g <> 0 ==> the sum over d of ord_P g is           *)
(*               ord_y (r g);                                                *)
(*   pointwise:  f in w regular on d ==> f(P) in v and (r f)(y) is the       *)
(*               residue of f(P), for P in d.                                *)
(* Contents:                                                                 *)
(* - CHART_FIBRE_POINTWISE: regularity and degree give pointwise;            *)
(* - CHART_FIBRE_DEGREE_OF_COORDINATE: regularity and a coordinate z (z      *)
(*   maps d one to one into the maximal ideal, with simple zeros of z - c,   *)
(*   and r z has order 1 at y) give degree;                                  *)
(* - CHART_FIBRE_DISC: degree, pointwise and a function z regular on d with  *)
(*   r z of order 1 at y give the disc: z maps d one to one ONTO the         *)
(*   maximal ideal (the clause H5 of a covering);                            *)
(* - CHART_FIBRE_SEMICONTINUITY: regularity and such a z give                *)
(*   ord_y (r g) <= the sum over d of ord_P g for g regular on d;            *)
(* - CHART_FIBRE_ONE_SIDED: a degree law for the common units of two         *)
(*   prolongations and for one function u gives the degree law for all       *)
(*   units of the first (cusps);                                             *)
(* - CHART_FIBRE_SPLIT: two prolongations with a common set s of places      *)
(*   over (y1,y2) on which only the SUM of the two degree laws and a         *)
(*   two-sided regularity are known: a function u that is a unit for the     *)
(*   first and small for the second splits s into two fibres with all the    *)
(*   laws (the ordinary places fixed by the square of Frobenius);            *)
(* - COMPONENT_CHART_EXTEND, COMPONENT_CHART_EXTEND_OF_DEGREE: a component   *)
(*   chart with fewer nodes from a component chart and the laws (or the      *)
(*   degree law alone) on the new fibres;                                    *)
(* - COMPONENT_CHART_FIBRE_DEGREE, COMPONENT_CHART_FIBRE_DISC: the degree    *)
(*   law and the disc on a fibre of a component chart;                       *)
(* - COMPONENT_CHART_EXTEND_DISCS: the chart with fewer nodes and its discs  *)
(*   from the degree law on the new fibres and coordinates.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 44 theorems of this file are kept.  *)

needs "FLT/curveresiduedisc.ml";;

let mg_x0model_fibres_saved_interface = !the_interface;;
prioritize_num();;
let mg_x0model_fibres_saved_tie = !type_invention_error;;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring laws of the residue map of a regular prolongation.               *)
(* ------------------------------------------------------------------------- *)

let CHART_FIBRE_REGPRO_RING = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
        regular_prolongation (k,l) h v (fb,s) (w,r)
        ==> field l /\ w subring_of l /\ w SUBSET ring_carrier l /\
            ring_0 l IN w /\ ring_1 l IN w /\
            (!x. x IN w ==> r x IN ring_carrier fb) /\
            r(ring_0 l) = ring_0 fb /\ r(ring_1 l) = ring_1 fb /\
            (!x. x IN w
                 ==> ring_neg l x IN w /\
                     r(ring_neg l x) = ring_neg fb (r x)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_add l x y IN w /\
                       r(ring_add l x y) = ring_add fb (r x) (r y)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_sub l x y IN w /\
                       r(ring_sub l x y) = ring_sub fb (r x) (r y)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_mul l x y IN w /\
                       r(ring_mul l x y) = ring_mul fb (r x) (r y)) /\
            (!x n. x IN w
                   ==> ring_pow l x n IN w /\
                       r(ring_pow l x n) = ring_pow fb (r x) n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation; valuation_subring] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
               IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_POW] THEN
  ASM_REWRITE_TAC[GSYM SUBSET] THEN
  REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[IN_SUBRING_NEG]);;

(* A first integer with nonzero residue is a unit of w.                      *)
let CHART_FIBRE_REGPRO_UNIT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        x IN w /\ ~(r x = ring_0 fb)
        ==> x IN ring_carrier l /\ ~(x = ring_0 l) /\ ring_inv l x IN w /\
            r(ring_inv l x) = ring_inv fb (r x) /\
            ~(r(ring_inv l x) = ring_0 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (x:B) IN w` ASSUME_TAC THENL
   [UNDISCH_TAC
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
    REWRITE_TAC[regular_prolongation] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv fb ((r:B->C) x) = r(ring_inv l x)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul l x (ring_inv l x) = ring_1 l:B` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_INV_EQ_0]);;

(* The residue map on the constants of v, and its kernel there.              *)
let CHART_FIBRE_REGPRO_CONST = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r)
        ==> (!a. a IN v
                 ==> a IN ring_carrier k /\ h a IN w /\ r(h a) = s a) /\
            (!a. a IN v
                 ==> (s a = ring_0 fb <=>
                      a = ring_0 k \/ ~(ring_inv k a IN v)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[field_extension; ring_monomorphism; valuation_subring;
              regular_prolongation] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (h:A->B) a IN w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C) a = r((h:A->B) a)` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((r:B->C)(h a) = ring_0 fb <=>
     (h:A->B) a = ring_0 l \/ ~(ring_inv l (h a) IN w))`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l ((h:A->B) a) = h(ring_inv k a)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((h:A->B)(ring_inv k a) IN w <=> ring_inv k a IN v)`
  SUBST1_TAC THENL [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `((h:A->B) a = ring_0 l <=> a = ring_0 k)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two lemmas on integer sums.                                               *)
(* ------------------------------------------------------------------------- *)

let CHART_FIBRE_ISUM_SHIFT = prove
 (`!(t:K->bool) f f' a d.
        FINITE t /\ a IN t /\
        (!x. x IN t ==> f' x = f x - (if x = a then d else &0))
        ==> isum t f' = isum t f - d`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `isum t (\x:K. f x - (if x = a then d else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[ISUM_SUB; ISUM_DELTA]]);;

let CHART_FIBRE_ISUM_GE1 = prove
 (`!(t:K->bool) f.
        FINITE t /\ (!x. x IN t ==> &1 <= f x) /\ isum t f = &1
        ==> ?a. t = {a} /\ f a = &1`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `t:K->bool = {}` THENL
   [UNDISCH_TAC `isum (t:K->bool) f = &1` THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:K` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `a:K` THEN
  MP_TAC(ISPECL [`f:K->int`; `t:K->bool`; `a:K`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= isum (t DELETE (a:K)) f` ASSUME_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_DELETE] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (f:K->int) a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:K->int) a = &1 /\ isum (t DELETE a) f = &0`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:K->int`; `t DELETE (a:K)`] ISUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
  X_GEN_TAC `x:K` THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `x:K = a` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let CHART_FIBRE_INT_ABS_SGN = prove
 (`!x:int. (if &0 <= x then &1 else -- &1) * x = abs x`,
  GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The constants of v at a place of the residue curve.                       *)
(* ------------------------------------------------------------------------- *)

let CHART_FIBRE_RESIDUE_PLACE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y
        ==> field fb /\ y subring_of fb /\ y SUBSET ring_carrier fb /\
            (!a. a IN v
                 ==> s a IN ring_carrier fb /\ s a IN y /\
                     curve_ord fb y (s a) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN v ==> (s:A->C) a IN ring_carrier fb`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN v
          ==> (s:A->C) a IN
              ring_carrier(subfield_generated fb (IMAGE s v))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FUN_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[I_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `(s:A->C) a`] CURVE_ORD_CONST) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* Regularity and the degree law give the pointwise law.                     *)
(* ------------------------------------------------------------------------- *)

(* A unit of w whose residue is a unit at y has no zero on the fibre.        *)
let CHART_FIBRE_NO_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ ~(r f = ring_0 fb)
             ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y (r f))
        ==> !f. f IN w /\ ~(r f = ring_0 fb) /\
                curve_ord fb y (r f) = &0 /\ (!P. P IN d ==> f IN P)
                ==> !P. P IN d ==> curve_ord l P f = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. curve_ord l P (f:B)`;
    `{P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)}`]
   ISUM_POS_EQ_0) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    MESON_TAC[]]);;

(* The value of f at P as an order: h c - f vanishes at P.                   *)
let CHART_FIBRE_EVAL_ORD = prove
 (`!k l (h:A->B) P f.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        curve_place_degree (k,l) h P = 1 /\ f IN P
        ==> ring_sub l (h(curve_eval (k,l) h P f)) f = ring_0 l \/
            &0 < curve_ord l P (ring_sub l (h(curve_eval (k,l) h P f)) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `{y:B | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))}`]
   CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `{y:B | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))}`; `f:B`]
   CURVE_EVAL_IN_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `{y:B | y IN P /\ (y = ring_0 l \/ ~(ring_inv l y IN P))}`;
    `ring_sub l ((h:A->B)(curve_eval (k,l) h P f)) f`]
   CURVE_PLACE_IDEAL_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* The pointwise law, first half: the values lie in v.                       *)
let CHART_FIBRE_POINTWISE_IN = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN w /\ ~(r f = ring_0 fb) /\
             curve_ord fb y (r f) = &0 /\ (!P. P IN d ==> f IN P)
             ==> !P. P IN d ==> curve_ord l P f = &0)
        ==> !P f. P IN d /\ f IN w /\ (!P'. P' IN d ==> f IN P')
                  ==> curve_eval (k,l) h P f IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "NZ" (last(CONJUNCTS th))) THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
    CHART_FIBRE_EVAL_ORD) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P f` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "KEY") THEN
  ASM_CASES_TAC `(c:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; IN_SUBRING_0]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_inv k (c:A)` THEN
  SUBGOAL_THEN
   `(a:A) IN v /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
    ring_inv k a = c /\ ring_mul k a c = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_LINV; RING_INV_INV;
                 FIELD_UNIT] THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C) a = ring_0 fb` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN w /\ h a IN ring_carrier l /\ ~(h a = ring_0 l) /\
    (h:A->B) c IN ring_carrier l /\ f IN ring_carrier l /\
    ring_mul l (h a) (h c) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
      ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l ((h:A->B) c) f IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l) IN w /\
    (r:B->C)(ring_sub l (ring_mul l (h a) f) (ring_1 l)) =
    ring_neg fb (ring_1 fb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; ring_sub; RING_ADD_LZERO; RING_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_neg fb (ring_1 fb:C) = ring_0 fb) /\
    curve_ord fb y (ring_neg fb (ring_1 fb:C)) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_1 fb:C`] CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`] CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "NZ" (MP_TAC o SPEC
   `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P':B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l) =
    ring_neg l (ring_mul l (h a) (ring_sub l (h c) f))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_NEG_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  REMOVE_THEN "KEY" DISJ_CASES_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l) = ring_0 l`
    MP_TAC THENL
     [SUBGOAL_THEN `f = (h:A->B) c` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_1];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_mul l ((h:A->B) a) (ring_sub l (h c) f)`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(ring_sub l ((h:A->B) c) f = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l P (ring_sub l ((h:A->B) c) f)` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `(h:A->B) a`;
    `ring_sub l ((h:A->B) c) f`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `a:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC);;

(* The pointwise law, second half: the residue has the reduced value.        *)
let CHART_FIBRE_POINTWISE_RES = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y) /\
        (!f. f IN w /\ ~(r f = ring_0 fb) /\
             curve_ord fb y (r f) = &0 /\ (!P. P IN d ==> f IN P)
             ==> !P. P IN d ==> curve_ord l P f = &0)
        ==> !P f. P IN d /\ f IN w /\ (!P'. P' IN d ==> f IN P') /\
                  curve_eval (k,l) h P f IN v
                  ==> r f = s(curve_eval (k,l) h P f) \/
                      ~(ring_inv fb
                          (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                        IN y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "NZ" (last(CONJUNCTS th))) THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
    CHART_FIBRE_EVAL_ORD) THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `curve_eval (k,l) (h:A->B) P f IN v` THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P f` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "KEY") THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ (h:A->B) c IN w /\ (r:B->C)(h c) = s c /\
    (s:A->C) c IN ring_carrier fb /\ s c IN y /\
    (r:B->C) f IN ring_carrier fb /\ r f IN y /\
    f IN ring_carrier l /\ h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `(r:B->C) f = s(c:A)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) c) IN w /\
    (r:B->C)(ring_sub l f (h c)) = ring_sub fb (r f) (s c)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub fb ((r:B->C) f) ((s:A->C) c) IN ring_carrier fb /\
    ~(ring_sub fb (r f) (s c) = ring_0 fb) /\
    curve_ord fb y (ring_sub fb (r f) (s c)) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_sub fb ((r:B->C) f) ((s:A->C) c)`]
     CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB] THEN
    SUBGOAL_THEN
     `ring_sub fb ((r:B->C) f) ((s:A->C) c) =
      ring_neg fb (ring_sub fb (s c) (r f))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV_NEG; RING_SUB; IN_SUBRING_NEG];
    ALL_TAC] THEN
  USE_THEN "NZ" (MP_TAC o SPEC `ring_sub l f ((h:A->B) c)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P':B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) c) = ring_neg l (ring_sub l (h c) f)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_sub l ((h:A->B) c) f`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "KEY" DISJ_CASES_TAC THENL
   [ASM_SMT_TAC[RING_SUB_EQ_0]; ASM_INT_ARITH_TAC]);;

(* Regularity and the degree law give the pointwise law.                     *)
let CHART_FIBRE_POINTWISE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y) /\
        (!f. f IN w /\ ~(r f = ring_0 fb)
             ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y (r f))
        ==> !P f. P IN d /\ f IN w /\ (!P'. P' IN d ==> f IN P')
                  ==> r f IN y /\ curve_eval (k,l) h P f IN v /\
                      (r f = s(curve_eval (k,l) h P f) \/
                       ~(ring_inv fb
                           (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                         IN y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`]
   CHART_FIBRE_NO_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`]
   CHART_FIBRE_POINTWISE_IN) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`]
   CHART_FIBRE_POINTWISE_RES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P f IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Regularity and a coordinate give the degree law.                          *)
(* ------------------------------------------------------------------------- *)

(* A unit of w without zero or pole on the fibre has a residue of order 0.   *)
let CHART_FIBRE_DEGREE_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y d.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y)
        ==> !f. f IN w /\ ~(r f = ring_0 fb) /\
                (!P. P IN d ==> curve_ord l P f = &0)
                ==> curve_ord fb y (r f) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!P:B->bool. P IN d ==> f IN P /\ ring_inv l f IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) f IN y /\ ring_inv fb (r f) IN y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_inv fb ((r:B->C) f) = r(ring_inv l f)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                 `(r:B->C) f`] CURVE_PLACE_UNIT_ORD) THEN
  ASM_SIMP_TAC[]);;

(* The factor z - z(P0) of a coordinate z: one simple zero on the fibre.     *)
let CHART_FIBRE_COORD_FACTOR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN d
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        (!P P'. P IN d /\ P' IN d /\
                curve_eval (k,l) h P z = curve_eval (k,l) h P' z
                ==> P = P') /\
        (!P. P IN d
             ==> curve_ord l P
                  (ring_sub l z (h(curve_eval (k,l) h P z))) = &1)
        ==> !P0. P0 IN d
                 ==> ?e. e IN w /\ ~(r e = ring_0 fb) /\
                         curve_ord fb y (r e) = &1 /\
                         !P. P IN d
                             ==> curve_ord l P e =
                                 if P = P0 then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P0:B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c0 = curve_eval (k,l) (h:A->B) P0 z` THEN
  SUBGOAL_THEN
   `(c0:A) IN v /\ (s:A->C) c0 = ring_0 fb /\ c0 IN ring_carrier k /\
    (h:A->B) c0 IN w /\ (r:B->C)(h c0) = ring_0 fb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord fb y ((r:B->C) z) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_sub l z ((h:A->B) c0)` THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) c0) IN w /\
    (r:B->C)(ring_sub l z (h c0)) = r z`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  COND_CASES_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    z IN P`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P z = c0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ ~(z = (h:A->B) c0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`;
                 `c0:A`] CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_sub l z ((h:A->B) c0)`] CURVE_PLACE_ORD_NONNEG) THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB] THEN INT_ARITH_TAC);;

(* The induction: divide a unit of w by factors with one simple zero.        *)
let CHART_FIBRE_DEGREE_INDUCT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y d.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y) /\
        (!P0. P0 IN d
              ==> ?e. e IN w /\ ~(r e = ring_0 fb) /\
                      curve_ord fb y (r e) = &1 /\
                      !P. P IN d
                          ==> curve_ord l P e = if P = P0 then &1 else &0)
        ==> !n f. f IN w /\ ~(r f = ring_0 fb) /\
                  FINITE {P | P IN d /\ ~(curve_ord l P f = &0)} /\
                  isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                       (\P. abs(curve_ord l P f)) <= &n
                  ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                           (\P. curve_ord l P f) =
                      curve_ord fb y (r f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "FACT" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `kb:C ring`; `y:C->bool`; `d:(B->bool)->bool`]
   CHART_FIBRE_DEGREE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "Z") THEN
  SUBGOAL_THEN
   `!f. f IN w /\ ~((r:B->C) f = ring_0 fb) /\
        (!P:B->bool. P IN d ==> curve_ord l P f = &0)
        ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                 (\P. curve_ord l P f) =
            curve_ord fb y (r f)`
  (LABEL_TAC "EM") THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_CLAUSES] THEN CONV_TAC SYM_CONV THEN
    REMOVE_THEN "Z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P0 sg. P0 IN d /\ (sg = &1 \/ sg = -- &1)
            ==> ?e. e IN w /\ ~((r:B->C) e = ring_0 fb) /\
                    curve_ord fb y (r e) = --sg /\
                    !P:B->bool.
                       P IN d
                       ==> curve_ord l P e = if P = P0 then --sg else &0`
  (LABEL_TAC "SF") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "FACT" (MP_TAC o SPEC `P0:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `ring_inv l (e:B)` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `e:B`] CHART_FIBRE_REGPRO_UNIT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                       `(r:B->C) e`] CURVE_ORD_INV) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                       `e:B`] CURVE_ORD_INV) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        COND_CASES_TAC THEN INT_ARITH_TAC];
      EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[INT_NEG_NEG]];
    ALL_TAC] THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    USE_THEN "EM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\P:B->bool. abs(curve_ord l P (f:B))`;
      `{P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)}`]
     ISUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; INT_ABS_POS] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `x <= &0 /\ &0 <= x ==> x:int = &0`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISUM_POS_LE THEN
      REWRITE_TAC[INT_ABS_POS];
      REWRITE_TAC[INT_ABS_ZERO] THEN MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `!P:B->bool. P IN d ==> curve_ord l P (f:B) = &0` THENL
   [USE_THEN "EM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `sg:int = if &0 < curve_ord l (P0:B->bool) (f:B) then &1 else -- &1` THEN
  SUBGOAL_THEN
   `(sg:int = &1 \/ sg = -- &1) /\
    abs(curve_ord l (P0:B->bool) (f:B) - sg) = abs(curve_ord l P0 f) - &1`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "sg" THEN
    UNDISCH_TAC `~(curve_ord l (P0:B->bool) (f:B) = &0)` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "SF" (MP_TAC o SPECL [`P0:B->bool`; `sg:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `e:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN d
        ==> curve_ord l P (ring_mul l f e) =
            curve_ord l P f - (if P = P0 then sg else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`;
                   `e:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l f e IN w /\ ~((r:B->C)(ring_mul l f e) = ring_0 fb) /\
    curve_ord fb y (r(ring_mul l f e)) = curve_ord fb y (r f) - sg`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                   `(r:B->C) f`; `(r:B->C) e`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t = {P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)}` THEN
  ABBREV_TAC
   `t' = {P:B->bool | P IN d /\ ~(curve_ord l P (ring_mul l f e) = &0)}` THEN
  SUBGOAL_THEN `(P0:B->bool) IN t /\ (!P. P IN t ==> P IN d)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(t':(B->bool)->bool) SUBSET t` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t'"; "t"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(curve_ord l (P:B->bool) (ring_mul l f e) = &0)` THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t':(B->bool)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:(B->bool)->int.
        isum t' (\P. c P * curve_ord l P (ring_mul l f e)) =
        isum t (\P. c P * curve_ord l P (ring_mul l f e))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["t'"; "t"] THEN
    REWRITE_TAC[IN_ELIM_THM; INT_ENTIRE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum t' (\P:B->bool. abs(curve_ord l P (ring_mul l f e))) =
    isum t (\P. abs(curve_ord l P (f:B))) - &1 /\
    isum t' (\P:B->bool. curve_ord l P (ring_mul l f e)) =
    isum t (\P. curve_ord l P (f:B)) - sg`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
       `\P:B->bool. if &0 <= curve_ord l P (ring_mul l f e)
                    then &1 else -- &1:int`) THEN
      REWRITE_TAC[CHART_FIBRE_INT_ABS_SGN] THEN
      DISCH_THEN SUBST1_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `\P:B->bool. &1:int`) THEN
      REWRITE_TAC[INT_MUL_LID] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CHART_FIBRE_ISUM_SHIFT THEN EXISTS_TAC `P0:B->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPEC `ring_mul l (f:B) e`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `isum t (\P:B->bool. abs(curve_ord l P (f:B))) <= &(SUC n)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* Regularity and a coordinate give the degree law.                          *)
let CHART_FIBRE_DEGREE_OF_COORDINATE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN d
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        (!P P'. P IN d /\ P' IN d /\
                curve_eval (k,l) h P z = curve_eval (k,l) h P' z
                ==> P = P') /\
        (!P. P IN d
             ==> curve_ord l P
                  (ring_sub l z (h(curve_eval (k,l) h P z))) = &1)
        ==> !f. f IN w /\ ~(r f = ring_0 fb) /\
                FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}
                ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                         (\P. curve_ord l P f) =
                    curve_ord fb y (r f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`; `z:B`]
   CHART_FIBRE_COORD_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `subfield_generated fb (IMAGE (s:A->C) v)`;
    `y:C->bool`; `d:(B->bool)->bool`] CHART_FIBRE_DEGREE_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`num_of_int(isum {P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)}
                     (\P. abs(curve_ord l P f)))`; `f:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `&(num_of_int x) = x ==> x <= &(num_of_int x)`) THEN
  MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC ISUM_POS_LE THEN
  REWRITE_TAC[INT_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* The disc: with the degree law and the pointwise law, a function regular   *)
(* on the fibre whose residue has order 1 at y is a coordinate.              *)
(* ------------------------------------------------------------------------- *)

(* The zeros of z - c on the fibre, c in the maximal ideal of v.             *)
let CHART_FIBRE_DISC_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
             ==> isum {P | P IN d /\
                           ~(curve_ord l P (ring_sub l z (h c)) = &0)}
                      (\P. curve_ord l P (ring_sub l z (h c))) = &1) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\ (!P. P IN d ==> z IN P)
        ==> !c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                ==> ?a. a IN d /\
                        curve_ord l a (ring_sub l z (h c)) = &1 /\
                        !P. P IN d
                            ==> (curve_eval (k,l) h P z = c <=> P = a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;7;8;9]) THEN
    LABEL_TAC "FIN" (el 5 ths) THEN LABEL_TAC "DEG" (el 6 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord fb y ((r:B->C) z) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(s:A->C) c = ring_0 fb /\ c IN ring_carrier k /\ (h:A->B) c IN w /\
    (r:B->C)(h c) = ring_0 fb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) c) IN w /\ (r:B->C)(ring_sub l z (h c)) = r z`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `ring_sub l z ((h:A->B) c)`]
   CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ ~(z = (h:A->B) c)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN d
        ==> &0 <= curve_ord l P (ring_sub l z ((h:A->B) c)) /\
            (curve_eval (k,l) h P z = c <=>
             &0 < curve_ord l P (ring_sub l z (h c)))`
  (LABEL_TAC "NN") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
      z IN P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[IN_SUBRING_SUB];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`;
                     `c:A`] CURVE_EVAL_EQ_CONST) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "DEG" (MP_TAC o SPEC `c:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{P:B->bool | P IN d /\
                  ~(curve_ord l P (ring_sub l z ((h:A->B) c)) = &0)}`;
    `\P:B->bool. curve_ord l P (ring_sub l z ((h:A->B) c))`]
   CHART_FIBRE_ISUM_GE1) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      USE_THEN "NN" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "TA") ASSUME_TAC)) THEN
  EXISTS_TAC `a:B->bool` THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN d /\ ~(curve_ord l P (ring_sub l z ((h:A->B) c)) = &0) <=>
        P = a`
  (LABEL_TAC "IFF") THENL
   [USE_THEN "TA" (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "IFF" (MP_TAC o SPEC `a:B->bool`) THEN MESON_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "IFF" (MP_TAC o SPEC `P:B->bool`) THEN
    REMOVE_THEN "NN" (MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

(* The disc: values in the maximal ideal, one to one and onto, simple zeros. *)
let CHART_FIBRE_DISC = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ ~(r f = ring_0 fb)
             ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y (r f)) /\
        (!P f. P IN d /\ f IN w /\ (!P'. P' IN d ==> f IN P')
               ==> r f IN y /\ curve_eval (k,l) h P f IN v /\
                   (r f = s(curve_eval (k,l) h P f) \/
                    ~(ring_inv fb
                        (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                      IN y))) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\ (!P. P IN d ==> z IN P)
        ==> (!P. P IN d
                 ==> curve_eval (k,l) h P z IN v /\
                     (curve_eval (k,l) h P z = ring_0 k \/
                      ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
            (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                 ==> ?!P. P IN d /\ curve_eval (k,l) h P z = c) /\
            (!P. P IN d
                 ==> curve_ord l P
                      (ring_sub l z (h(curve_eval (k,l) h P z))) = &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;8;9;10]) THEN
    LABEL_TAC "DEG" (el 6 ths) THEN LABEL_TAC "PT" (el 7 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb) /\ r z IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_ord fb y ((r:B->C) z) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
        ==> isum {P:B->bool | P IN d /\
                    ~(curve_ord l P (ring_sub l z ((h:A->B) c)) = &0)}
                 (\P. curve_ord l P (ring_sub l z (h c))) = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(s:A->C) c = ring_0 fb /\ (h:A->B) c IN w /\
      (r:B->C)(h c) = ring_0 fb`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l z ((h:A->B) c) IN w /\ (r:B->C)(ring_sub l z (h c)) = r z`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
    USE_THEN "DEG" (MP_TAC o SPEC `ring_sub l z ((h:A->B) c)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`; `z:B`]
   CHART_FIBRE_DISC_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "KC") THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN d
        ==> curve_eval (k,l) (h:A->B) P z IN v /\
            (curve_eval (k,l) h P z = ring_0 k \/
             ~(ring_inv k (curve_eval (k,l) h P z) IN v))`
  (LABEL_TAC "VAL") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "PT" (MP_TAC o SPECL [`P:B->bool`; `z:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P z` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(c:A = ring_0 k \/ ~(ring_inv k c IN v)) <=> (s:A->C) c = ring_0 fb`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(s:A->C) c = ring_0 fb` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(s:A->C) c IN ring_carrier fb /\ s c IN y /\
      curve_ord fb y (s c) = &0`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((r:B->C) z = (s:A->C) c)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `curve_ord fb y ((r:B->C) z) = &1` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((s:A->C) c = (r:B->C) z)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `curve_ord fb y (ring_sub fb ((s:A->C) c) ((r:B->C) z)) = &0`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_sub] THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y:C->bool`; `(r:B->C) z`] CURVE_ORD_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y:C->bool`; `(s:A->C) c`; `ring_neg fb ((r:B->C) z)`]
       CURVE_ORD_ADD_STRICT) THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; INT_OF_NUM_LT; ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_sub fb ((s:A->C) c) ((r:B->C) z)`]
     CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    USE_THEN "KC" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `a:B->bool` THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "VAL" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    USE_THEN "KC" (MP_TAC o SPEC `curve_eval (k,l) (h:A->B) P z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Semicontinuity: for a unit of w regular on the fibre the order of the     *)
(* residue at y is at most the number of zeros on the fibre.                 *)
(* ------------------------------------------------------------------------- *)

(* If b vanishes on the fibre at least as much as f, so do the residues.     *)
let CHART_FIBRE_SEMI_BASE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y d.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y)
        ==> !f b. f IN w /\ ~(r f = ring_0 fb) /\
                  b IN w /\ ~(r b = ring_0 fb) /\
                  (!P. P IN d ==> curve_ord l P f <= curve_ord l P b)
                  ==> curve_ord fb y (r f) <= curve_ord fb y (r b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `b:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `b:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r:B->C)(ring_mul l b (ring_inv l f)) IN y` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`;
                   `ring_inv l (f:B)`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) (f:B) <= curve_ord l P b` MP_TAC
    THENL [ASM_SIMP_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
    `ring_mul fb ((r:B->C) b) (ring_inv fb (r(f:B)))`]
   CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `(r:B->C) b`;
    `ring_inv fb ((r:B->C) f)`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `(r:B->C) f`]
   CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let CHART_FIBRE_INT_SEMI = prove
 (`!a b' b e dl:int.
        b' = b + e /\ &0 <= e /\ (dl = &1 ==> &1 <= e) /\
        (dl = &0 \/ dl = &1) /\ b < a
        ==> (if b' < a then a - b' else &0) <= (a - b) - dl`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
  INT_ARITH_TAC);;

(* The induction: multiply b by factors that vanish where f still has more   *)
(* zeros than b. A factor at a place of d1 adds 1 to the order of the        *)
(* residue of b at y, a factor at another place adds nothing: the bound      *)
(* counts the zeros on d1 only.                                              *)
let CHART_FIBRE_WSEMI_INDUCT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y d d1.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y) /\
        (!P0. P0 IN d
              ==> ?e. e IN w /\ ~(r e = ring_0 fb) /\
                      curve_ord fb y (r e) = (if P0 IN d1 then &1 else &0) /\
                      (!P. P IN d ==> &0 <= curve_ord l P e) /\
                      &1 <= curve_ord l P0 e)
        ==> !n f b.
               f IN w /\ ~(r f = ring_0 fb) /\
               b IN w /\ ~(r b = ring_0 fb) /\
               isum {P | P IN d /\ curve_ord l P b < curve_ord l P f}
                    (\P. curve_ord l P f - curve_ord l P b) <= &n
               ==> curve_ord fb y (r f) <=
                   curve_ord fb y (r b) +
                   isum {P | P IN d INTER d1 /\
                             curve_ord l P b < curve_ord l P f}
                        (\P. curve_ord l P f - curve_ord l P b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;4]) THEN
    LABEL_TAC "FIN" (el 3 ths) THEN LABEL_TAC "FACT" (el 5 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `kb:C ring`; `y:C->bool`; `d:(B->bool)->bool`]
   CHART_FIBRE_SEMI_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "BS") THEN
  SUBGOAL_THEN
   `!c f b. c SUBSET d /\ f IN w /\ ~((r:B->C) f = ring_0 fb) /\
            b IN w /\ ~(r b = ring_0 fb)
            ==> FINITE {P:B->bool | P IN c /\
                                    curve_ord l P b < curve_ord l P f}`
  (LABEL_TAC "FT") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)} UNION
      {P | P IN d /\ ~(curve_ord l P (b:B) = &0)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
      USE_THEN "FIN" MATCH_MP_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
          `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
         CHART_FIBRE_REGPRO_UNIT);
        MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
          `s:A->C`; `w:B->bool`; `r:B->C`; `b:B`]
         CHART_FIBRE_REGPRO_UNIT)] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      SUBGOAL_THEN `(x:B->bool) IN d` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f b. f IN w /\ ~((r:B->C) f = ring_0 fb) /\
          b IN w /\ ~(r b = ring_0 fb) /\
          (!P:B->bool. P IN d ==> curve_ord l P f <= curve_ord l P b)
          ==> curve_ord fb y (r f) <=
              curve_ord fb y (r b) +
              isum {P | P IN d INTER d1 /\
                        curve_ord l P b < curve_ord l P f}
                   (\P. curve_ord l P f - curve_ord l P b)`
  (LABEL_TAC "ZC") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(INT_ARITH `a <= b /\ &0 <= c ==> a:int <= b + c`) THEN
    CONJ_TAC THENL
     [USE_THEN "BS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_ELIM_THM] THEN
      GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B`; `b:B`] THEN STRIP_TAC THEN
    USE_THEN "ZC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\P:B->bool. curve_ord l P (f:B) - curve_ord l P (b:B)`;
      `{P:B->bool | P IN d /\ curve_ord l P (b:B) < curve_ord l P (f:B)}`]
     ISUM_POS_EQ_0) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "FT" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL];
        GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC;
        MATCH_MP_TAC(INT_ARITH `x <= &0 /\ &0 <= x ==> x:int = &0`) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISUM_POS_LE THEN
        REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC];
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `P:B->bool` THEN
      ASM_CASES_TAC `(P:B->bool) IN d` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `b:B`] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `!P:B->bool. P IN d ==> curve_ord l P (f:B) <= curve_ord l P (b:B)`
  THENL [USE_THEN "ZC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; INT_NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
  USE_THEN "FACT" (MP_TAC o SPEC `P0:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "EN") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `b:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `e:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l b e IN w /\ ~((r:B->C)(ring_mul l b e) = ring_0 fb) /\
    curve_ord fb y (r(ring_mul l b e)) =
    curve_ord fb y (r b) + (if (P0:B->bool) IN d1 then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                   `(r:B->C) b`; `(r:B->C) e`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN d
        ==> curve_ord l P (ring_mul l b e) =
            curve_ord l P b + curve_ord l P e`
  (LABEL_TAC "OB") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN MATCH_MP_TAC CURVE_ORD_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c SUBSET d
        ==> isum {P:B->bool | P IN c /\
                    curve_ord l P (ring_mul l b e) < curve_ord l P (f:B)}
                 (\P. curve_ord l P f - curve_ord l P (ring_mul l b e)) <=
            isum {P | P IN c /\ curve_ord l P (b:B) < curve_ord l P f}
                 (\P. curve_ord l P f - curve_ord l P b) -
            (if P0 IN c then &1 else &0)`
  (LABEL_TAC "EST") THENL
   [X_GEN_TAC `c:(B->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!P:B->bool. P IN c ==> P IN d` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {P:B->bool | P IN c /\
                          curve_ord l P (b:B) < curve_ord l P (f:B)}`
    ASSUME_TAC THENL
     [USE_THEN "FT" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `t = {P:B->bool | P IN c /\
                       curve_ord l P (b:B) < curve_ord l P (f:B)}` THEN
    ABBREV_TAC
     `t' = {P:B->bool | P IN c /\
               curve_ord l P (ring_mul l b e) < curve_ord l P (f:B)}` THEN
    SUBGOAL_THEN
     `(!P:B->bool. P IN t <=>
                   P IN c /\ curve_ord l P (b:B) < curve_ord l P (f:B)) /\
      (!P:B->bool. P IN t' <=>
                   P IN c /\
                   curve_ord l P (ring_mul l b e) < curve_ord l P (f:B))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["t"; "t'"] THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS
     `isum t (\P:B->bool.
         if curve_ord l P (ring_mul l b e) < curve_ord l P (f:B)
         then curve_ord l P f - curve_ord l P (ring_mul l b e) else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_EQ_IMP_LE THEN
      TRANS_TAC EQ_TRANS
       `isum t' (\P:B->bool.
           if curve_ord l P (ring_mul l b e) < curve_ord l P (f:B)
           then curve_ord l P f - curve_ord l P (ring_mul l b e)
           else &0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
        ASM_REWRITE_TAC[SUBSET] THEN CONJ_TAC THEN X_GEN_TAC `P:B->bool` THENL
         [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(P:B->bool) IN d` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          USE_THEN "OB" (MP_TAC o SPEC `P:B->bool`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          USE_THEN "EN" (MP_TAC o SPEC `P:B->bool`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          UNDISCH_TAC
           `curve_ord l (P:B->bool) (ring_mul l b e) < curve_ord l P (f:B)`
          THEN INT_ARITH_TAC;
          ASM_CASES_TAC `(P:B->bool) IN c` THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]];
      ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS
     `isum t (\P:B->bool. (curve_ord l P (f:B) - curve_ord l P (b:B)) -
                          (if P = P0 then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(P:B->bool) IN d` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CHART_FIBRE_INT_SEMI THEN
      EXISTS_TAC `curve_ord l (P:B->bool) (e:B)` THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "OB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "EN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        COND_CASES_TAC THEN REWRITE_TAC[]];
      MATCH_MP_TAC INT_EQ_IMP_LE THEN ASM_SIMP_TAC[ISUM_SUB; ISUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P0:B->bool) IN d INTER d1 <=> P0 IN d1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  USE_THEN "EST" (MP_TAC o SPEC `d:(B->bool)->bool`) THEN
  USE_THEN "EST" (MP_TAC o SPEC `(d:(B->bool)->bool) INTER d1`) THEN
  REWRITE_TAC[SUBSET_REFL; INTER_SUBSET] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `a0:int =
    isum {P:B->bool | P IN d /\ curve_ord l P (b:B) < curve_ord l P (f:B)}
         (\P. curve_ord l P f - curve_ord l P b)` THEN
  ABBREV_TAC
   `a1:int =
    isum {P:B->bool | P IN d /\
                      curve_ord l P (ring_mul l b e) < curve_ord l P (f:B)}
         (\P. curve_ord l P f - curve_ord l P (ring_mul l b e))` THEN
  ABBREV_TAC
   `b0:int =
    isum {P:B->bool | P IN d INTER d1 /\
                      curve_ord l P (b:B) < curve_ord l P (f:B)}
         (\P. curve_ord l P f - curve_ord l P b)` THEN
  ABBREV_TAC
   `b1:int =
    isum {P:B->bool | P IN d INTER d1 /\
                      curve_ord l P (ring_mul l b e) < curve_ord l P (f:B)}
         (\P. curve_ord l P f - curve_ord l P (ring_mul l b e))` THEN
  ABBREV_TAC `dl:int = if (P0:B->bool) IN d1 then &1 else &0` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  USE_THEN "IH" (MP_TAC o SPECL [`f:B`; `ring_mul l (b:B) e`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a1:int <= a0 - &1` THEN
    UNDISCH_TAC `a0:int <= &(SUC n)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `b1:int <= b0 - dl` THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The one-sided degree law from a law for common units (cusps).             *)
(* ------------------------------------------------------------------------- *)

(* Integer powers of a unit of w.                                            *)
let CHART_FIBRE_ZPOW = prove
 (`!k l (h:A->B) v (fb:C ring) s w r u j.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        u IN w /\ ~(r u = ring_0 fb)
        ==> group_zpow (unit_group l) u j IN w /\
            ~(r(group_zpow (unit_group l) u j) = ring_0 fb) /\
            (!(kb:C ring) y.
                curve_place (kb,fb) I y
                ==> curve_ord fb y (r(group_zpow (unit_group l) u j)) =
                    j * curve_ord fb y (r u)) /\
            (!P. curve_place (k,l) h P
                 ==> curve_ord l P (group_zpow (unit_group l) u j) =
                     j * curve_ord l P u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `u:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ring_pow l (u:B) m IN w /\
        (r:B->C)(ring_pow l u m) = ring_pow fb (r u) m /\
        ~(ring_pow fb (r u) m = ring_0 fb) /\
        ring_pow l u m IN ring_carrier l`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_POW]; ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `j:int` INT_IMAGE) THEN
  REWRITE_TAC[UNIT_GROUP_ZPOW_POW] THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                     `(r:B->C) u`; `m:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `u:B`; `m:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `ring_pow l (u:B) m`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                   `ring_pow fb ((r:B->C) u) m`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                   `(r:B->C) u`; `m:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_pow l (u:B) m`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `u:B`; `m:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

(* If the degree law on the fibre holds for the common units of (w1,r1) and  *)
(* (w2,r2) and for one unit u of w1 whose integer powers compensate every    *)
(* function for w2, it holds for all units of w1.                            *)
let CHART_FIBRE_ONE_SIDED = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 (w2:B->bool) (r2:B->C) y d u.
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb)
             ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y (r1 f)) /\
        u IN w1 /\ ~(r1 u = ring_0 fb) /\
        isum {P | P IN d /\ ~(curve_ord l P u = &0)} (\P. curve_ord l P u) =
        curve_ord fb y (r1 u) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> ?n j. ~(n = 0) /\
                       ring_mul l (ring_pow l f n)
                                  (group_zpow (unit_group l) u j) IN w2 /\
                       ~(r2(ring_mul l (ring_pow l f n)
                              (group_zpow (unit_group l) u j)) = ring_0 fb))
        ==> !f. f IN w1 /\ ~(r1 f = ring_0 fb)
                ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                         (\P. curve_ord l P f) =
                    curve_ord fb y (r1 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;5;6;7]) THEN
    LABEL_TAC "FIN" (el 3 ths) THEN LABEL_TAC "CL" (el 4 ths) THEN
    LABEL_TAC "COMP" (el 8 ths)) THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "COMP" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `j:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `u:B`; `j:int`] CHART_FIBRE_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow l (f:B) n IN w1 /\
    (r1:B->C)(ring_pow l f n) = ring_pow fb (r1 f) n /\
    ~(ring_pow fb ((r1:B->C) f) n = ring_0 fb) /\
    ring_pow l f n IN ring_carrier l /\ ~(ring_pow l f n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_POW]; ALL_TAC] THEN
  ABBREV_TAC `fn = ring_pow l (f:B) n` THEN
  ABBREV_TAC `zp = group_zpow (unit_group l) (u:B) j` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `zp:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_ord fb y ((r1:B->C) zp) = j * curve_ord fb y (r1 u)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN d
        ==> curve_ord l P (ring_mul l fn zp) =
            &n * curve_ord l P (f:B) + j * curve_ord l P (u:B)`
  (LABEL_TAC "OG") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fn:B`;
                   `zp:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`;
                   `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "CL" (MP_TAC o SPEC `ring_mul l (fn:B) zp`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord fb y ((r1:B->C)(ring_mul l fn zp)) =
    &n * curve_ord fb y (r1 f) + j * curve_ord fb y (r1 u)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_pow fb ((r1:B->C) f) n`; `(r1:B->C) zp`]
     CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r1:B->C) f`; `n:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)} /\
    FINITE {P:B->bool | P IN d /\ ~(curve_ord l P (u:B) = &0)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `u:B`] CHART_FIBRE_REGPRO_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `tf = {P:B->bool | P IN d /\ ~(curve_ord l P (f:B) = &0)}` THEN
  ABBREV_TAC `tu = {P:B->bool | P IN d /\ ~(curve_ord l P (u:B) = &0)}` THEN
  ABBREV_TAC
   `tg = {P:B->bool | P IN d /\ ~(curve_ord l P (ring_mul l fn zp) = &0)}` THEN
  SUBGOAL_THEN
   `(!P:B->bool. P IN tf <=> P IN d /\ ~(curve_ord l P (f:B) = &0)) /\
    (!P:B->bool. P IN tu <=> P IN d /\ ~(curve_ord l P (u:B) = &0)) /\
    (!P:B->bool. P IN tg <=>
                 P IN d /\ ~(curve_ord l P (ring_mul l fn zp) = &0))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tf"; "tu"; "tg"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum tg (\P:B->bool. curve_ord l P (ring_mul l fn zp)) =
    &n * isum tf (\P. curve_ord l P (f:B)) +
    j * isum tu (\P. curve_ord l P (u:B))`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum (tf UNION tu)
           (\P:B->bool. curve_ord l P (ring_mul l fn zp))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
      ASM_REWRITE_TAC[SUBSET; IN_UNION] THEN CONJ_TAC THEN
      X_GEN_TAC `P:B->bool` THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `~(curve_ord l (P:B->bool) (ring_mul l fn zp) = &0)` THEN
        ASM_SIMP_TAC[] THEN
        ASM_CASES_TAC `curve_ord l (P:B->bool) (f:B) = &0` THEN
        ASM_CASES_TAC `curve_ord l (P:B->bool) (u:B) = &0` THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID];
        ASM_CASES_TAC `(P:B->bool) IN d` THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `isum (tf UNION tu)
           (\P:B->bool. &n * curve_ord l P (f:B) +
                        j * curve_ord l P (u:B))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN ASM_REWRITE_TAC[IN_UNION] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      USE_THEN "OG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[ISUM_ADD; ISUM_LMUL; FINITE_UNION;
               ASSUME `FINITE(tf:(B->bool)->bool)`;
               ASSUME `FINITE(tu:(B->bool)->bool)`] THEN
      BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ISUM_SUPERSET THEN
      ASM_REWRITE_TAC[SUBSET; IN_UNION] THEN SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_EQ_ADD_RCANCEL; INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The split of a common fibre of two regular prolongations.                 *)
(* ------------------------------------------------------------------------- *)

(* A common unit whose two residues are units at y1 and at y2 has no zero    *)
(* on the common set (from the sum law).                                     *)
let CHART_FIBRE_SPLIT_NO_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 (w2:B->bool) (r2:B->C) y1 y2 sd.
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\ field fb /\
        (!P. P IN sd ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN sd /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb)
             ==> isum {P | P IN sd /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y1 (r1 f) + curve_ord fb y2 (r2 f))
        ==> !f. f IN w1 /\ f IN w2 /\
                ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb) /\
                curve_ord fb y1 (r1 f) = &0 /\ curve_ord fb y2 (r2 f) = &0 /\
                (!P. P IN sd ==> f IN P)
                ==> !P. P IN sd ==> curve_ord l P f = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. curve_ord l P (f:B)`;
    `{P:B->bool | P IN sd /\ ~(curve_ord l P (f:B) = &0)}`]
   ISUM_POS_EQ_0) THEN
  ASM_SIMP_TAC[INT_ADD_LID] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    MESON_TAC[]]);;

(* The value of f at P lies in v when the functions h(a) f - 1, a in the     *)
(* maximal ideal of v, have no zero at P.                                    *)
let CHART_FIBRE_VALUE_IN = prove
 (`!k l (h:A->B) v P f.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
        f IN P /\
        (!a. a IN v /\ ~(ring_inv k a IN v)
             ==> ~(ring_sub l (ring_mul l (h a) f) (ring_1 l) = ring_0 l) /\
                 curve_ord l P
                  (ring_sub l (ring_mul l (h a) f) (ring_1 l)) = &0)
        ==> curve_eval (k,l) h P f IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "NZ" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
    CHART_FIBRE_EVAL_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P f` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "KEY") THEN
  ASM_CASES_TAC `(c:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; IN_SUBRING_0]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_inv k (c:A)` THEN
  SUBGOAL_THEN
   `(a:A) IN v /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
    ring_inv k a = c /\ ring_mul k a c = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_LINV; RING_INV_INV;
                 FIELD_UNIT] THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ ~(h a = ring_0 l) /\
    (h:A->B) c IN ring_carrier l /\ f IN ring_carrier l /\
    ring_mul l (h a) (h c) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
      ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l ((h:A->B) c) f IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  USE_THEN "NZ" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l) =
    ring_neg l (ring_mul l (h a) (ring_sub l (h c) f))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_NEG_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  REMOVE_THEN "KEY" DISJ_CASES_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_mul l ((h:A->B) a) (ring_sub l (h c) f)`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(ring_sub l ((h:A->B) c) f = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l P (ring_sub l ((h:A->B) c) f)` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `(h:A->B) a`;
    `ring_sub l ((h:A->B) c) f`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `a:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC);;

(* A function integral for both prolongations and regular on the common set  *)
(* has its values there in v.                                                *)
let CHART_FIBRE_SPLIT_VALUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 w2 r2 y1 y2 sd.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y1 /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y2 /\
        (!P. P IN sd
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb) /\
             curve_ord fb y1 (r1 f) = &0 /\ curve_ord fb y2 (r2 f) = &0 /\
             (!P. P IN sd ==> f IN P)
             ==> !P. P IN sd ==> curve_ord l P f = &0)
        ==> !P f. P IN sd /\ f IN w1 /\ f IN w2 /\
                  (!P'. P' IN sd ==> f IN P')
                  ==> curve_eval (k,l) h P f IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "NZ" (last(CONJUNCTS th))) THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`] THEN STRIP_TAC THEN
  MATCH_MP_TAC CHART_FIBRE_VALUE_IN THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `y1:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:A->C) a = ring_0 fb /\ (h:A->B) a IN w1 /\ h a IN w2 /\
    (r1:B->C)(h a) = ring_0 fb /\ (r2:B->C)(h a) = ring_0 fb /\
    a IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l) IN w1 /\
    (r1:B->C)(ring_sub l (ring_mul l (h a) f) (ring_1 l)) =
    ring_neg fb (ring_1 fb) /\
    ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l) IN w2 /\
    (r2:B->C)(ring_sub l (ring_mul l (h a) f) (ring_1 l)) =
    ring_neg fb (ring_1 fb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; ring_sub; RING_ADD_LZERO; RING_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_neg fb (ring_1 fb:C) = ring_0 fb) /\
    curve_ord fb y1 (ring_neg fb (ring_1 fb:C)) = &0 /\
    curve_ord fb y2 (ring_neg fb (ring_1 fb:C)) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y1:C->bool`; `ring_1 fb:C`] CURVE_ORD_NEG) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y1:C->bool`] CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y2:C->bool`; `ring_1 fb:C`] CURVE_ORD_NEG) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y2:C->bool`] CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "NZ" (MP_TAC o SPEC
   `ring_sub l (ring_mul l ((h:A->B) a) f) (ring_1 l)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P':B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* A nonzero constant minus a function that vanishes at y is a unit at y.    *)
let CHART_FIBRE_ORD_SUB_CONST = prove
 (`!(kb:C ring) fb y x a.
        curve_place (kb,fb) I y /\
        x IN ring_carrier fb /\ ~(x = ring_0 fb) /\ &0 < curve_ord fb y x /\
        a IN ring_carrier fb /\ ~(a = ring_0 fb) /\ curve_ord fb y a = &0
        ==> ~(ring_sub fb x a = ring_0 fb) /\
            curve_ord fb y (ring_sub fb x a) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < curve_ord fb (y:C->bool) x` THEN
    ASM_REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub fb (x:C) a = ring_add fb (ring_neg fb a) x`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `a:C`]
    CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                 `ring_neg fb (a:C)`; `x:C`] CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]);;

(* A common function regular on the common set whose two residues vanish at  *)
(* y1 and at y2 has its values there in the maximal ideal of v.              *)
let CHART_FIBRE_SPLIT_SMALL = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 w2 r2 y1 y2 sd.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y1 /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y2 /\
        (!P. P IN sd
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb) /\
             curve_ord fb y1 (r1 f) = &0 /\ curve_ord fb y2 (r2 f) = &0 /\
             (!P. P IN sd ==> f IN P)
             ==> !P. P IN sd ==> curve_ord l P f = &0)
        ==> !z. z IN w1 /\ z IN w2 /\ (!P. P IN sd ==> z IN P) /\
                ~(r1 z = ring_0 fb) /\ &0 < curve_ord fb y1 (r1 z) /\
                ~(r2 z = ring_0 fb) /\ &0 < curve_ord fb y2 (r2 z)
                ==> !P. P IN sd
                        ==> curve_eval (k,l) h P z IN v /\
                            s(curve_eval (k,l) h P z) = ring_0 fb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "NZ" (last(CONJUNCTS th))) THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `y1:C->bool`;
    `y2:C->bool`; `sd:(B->bool)->bool`] CHART_FIBRE_SPLIT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `z:B`]) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P z` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(s:A->C) c = ring_0 fb` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `y1:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `y2:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ (h:A->B) c IN w1 /\ h c IN w2 /\
    (r1:B->C)(h c) = s c /\ (r2:B->C)(h c) = s c /\
    (s:A->C) c IN ring_carrier fb /\
    curve_ord fb y1 (s c) = &0 /\ curve_ord fb y2 (s c) = &0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) c) IN w1 /\
    (r1:B->C)(ring_sub l z (h c)) = ring_sub fb (r1 z) (s c) /\
    ring_sub l z (h c) IN w2 /\
    (r2:B->C)(ring_sub l z (h c)) = ring_sub fb (r2 z) (s c)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `y1:C->bool`;
    `(r1:B->C) z`; `(s:A->C) c`] CHART_FIBRE_ORD_SUB_CONST) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `y2:C->bool`;
    `(r2:B->C) z`; `(s:A->C) c`] CHART_FIBRE_ORD_SUB_CONST) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  USE_THEN "NZ" (MP_TAC o SPEC `ring_sub l z ((h:A->B) c)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P':B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier l /\ ~(z = (h:A->B) c) /\
    curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\ z IN P`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_sub fb ((r1:B->C) z) ((s:A->C) c) = ring_0 fb)` THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`;
                 `c:A`] CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The factor f - f(P0) of a function regular on the common set whose value  *)
(* at P0 lies in the maximal ideal of v.                                     *)
let CHART_FIBRE_FACTOR_AT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r sd f P0.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        (!P. P IN sd
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        f IN w /\ ~(r f = ring_0 fb) /\ (!P. P IN sd ==> f IN P) /\
        P0 IN sd /\ curve_eval (k,l) h P0 f IN v /\
        s(curve_eval (k,l) h P0 f) = ring_0 fb
        ==> ring_sub l f (h(curve_eval (k,l) h P0 f)) IN w /\
            r(ring_sub l f (h(curve_eval (k,l) h P0 f))) = r f /\
            (!P. P IN sd
                 ==> &0 <= curve_ord l P
                            (ring_sub l f (h(curve_eval (k,l) h P0 f)))) /\
            &1 <= curve_ord l P0
                   (ring_sub l f (h(curve_eval (k,l) h P0 f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`; `f:B`]
    CHART_FIBRE_EVAL_ORD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c0 = curve_eval (k,l) (h:A->B) P0 f` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(c0:A) IN ring_carrier k /\ (h:A->B) c0 IN w /\
    (r:B->C)(h c0) = ring_0 fb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) c0) IN w /\ (r:B->C)(ring_sub l f (h c0)) = r f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ (h:A->B) c0 IN ring_carrier l /\
    ~(f = h c0) /\ curve_place (k,l) h P0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) c0) = ring_neg l (ring_sub l (h c0) f)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`;
                 `ring_sub l ((h:A->B) c0) f`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `ring_sub l ((h:A->B) c0) f = ring_0 l \/
    &0 < curve_ord l P0 (ring_sub l (h c0) f)` THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN INT_ARITH_TAC);;

(* Regularity on the whole common set: a function of w1 regular on it is     *)
(* compensated for w2 by a power of u, and the two-sided regularity applies. *)
let CHART_FIBRE_SPLIT_REGS = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 (w2:B->bool) (r2:B->C)
    (kb:C ring) y1 sd u.
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        curve_place (kb,fb) I y1 /\
        (!P. P IN sd ==> curve_place (k,l) h P) /\
        (!f. f IN w1 /\ f IN w2 /\ (!P. P IN sd ==> f IN P) /\
             ~(r1 f = ring_0 fb)
             ==> &0 <= curve_ord fb y1 (r1 f)) /\
        u IN w1 /\ ~(r1 u = ring_0 fb) /\ curve_ord fb y1 (r1 u) = &0 /\
        (!P. P IN sd ==> curve_ord l P u = &0) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> ?n j. ~(n = 0) /\
                       ring_mul l (ring_pow l f n)
                                  (group_zpow (unit_group l) u j) IN w2 /\
                       ~(r2(ring_mul l (ring_pow l f n)
                              (group_zpow (unit_group l) u j)) = ring_0 fb))
        ==> !f. f IN w1 /\ (!P. P IN sd ==> f IN P) ==> r1 f IN y1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;4;5;6;7]) THEN
    LABEL_TAC "REG2" (el 3 ths) THEN LABEL_TAC "COMP" (el 8 ths)) THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  ASM_CASES_TAC `(r1:B->C) f = ring_0 fb` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "COMP" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `j:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `u:B`; `j:int`] CHART_FIBRE_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow l (f:B) n IN w1 /\
    (r1:B->C)(ring_pow l f n) = ring_pow fb (r1 f) n /\
    ~(ring_pow fb ((r1:B->C) f) n = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `fn = ring_pow l (f:B) n` THEN
  ABBREV_TAC `zp = group_zpow (unit_group l) (u:B) j` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `zp:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_ord fb y1 ((r1:B->C) zp) = &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`kb:C ring`; `y1:C->bool`]) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN sd ==> ring_mul l fn zp IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "fn" THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `zp:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[INT_MUL_RZERO; INT_LE_REFL]];
    ALL_TAC] THEN
  USE_THEN "REG2" (MP_TAC o SPEC `ring_mul l (fn:B) zp`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`;
    `ring_pow fb ((r1:B->C) f) n`; `(r1:B->C) zp`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`; `(r1:B->C) f`;
    `n:num`] CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ADD_RID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`; `(r1:B->C) f`]
   CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`&0:int`; `curve_ord fb y1 ((r1:B->C) f)`; `&n:int`]
   INT_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_OF_NUM_LT; LT_NZ] THEN SIMP_TAC[]);;

(* One side of the split: from regularity on the whole common set and        *)
(* factors that add 1 to the order of the residue at the places of d1 and    *)
(* nothing at the others, regularity and semicontinuity on sd INTER d1.      *)
let CHART_FIBRE_SPLIT_SIDE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y sd d1.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN sd ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN sd /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ (!P. P IN sd ==> f IN P) ==> r f IN y) /\
        (!P0. P0 IN sd
              ==> ?e. e IN w /\ ~(r e = ring_0 fb) /\
                      curve_ord fb y (r e) = (if P0 IN d1 then &1 else &0) /\
                      (!P. P IN sd ==> &0 <= curve_ord l P e) /\
                      &1 <= curve_ord l P0 e)
        ==> (!f. f IN w /\ (!P. P IN sd INTER d1 ==> f IN P) ==> r f IN y) /\
            (!f. f IN w /\ ~(r f = ring_0 fb) /\
                 (!P. P IN sd INTER d1 ==> f IN P)
                 ==> curve_ord fb y (r f) <=
                     isum {P | P IN sd INTER d1 /\ ~(curve_ord l P f = &0)}
                          (\P. curve_ord l P f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `kb:C ring`; `y:C->bool`; `sd:(B->bool)->bool`;
    `d1:(B->bool)->bool`] CHART_FIBRE_WSEMI_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "W") THEN
  SUBGOAL_THEN
   `!f b. f IN w /\ ~((r:B->C) f = ring_0 fb) /\
          b IN w /\ ~(r b = ring_0 fb)
          ==> curve_ord fb y (r f) <=
              curve_ord fb y (r b) +
              isum {P:B->bool | P IN sd INTER d1 /\
                                curve_ord l P b < curve_ord l P f}
                   (\P. curve_ord l P f - curve_ord l P b)`
  (LABEL_TAC "W1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "W" MATCH_MP_TAC THEN
    EXISTS_TAC
     `num_of_int(isum {P:B->bool | P IN sd /\
                         curve_ord l P (b:B) < curve_ord l P (f:B)}
                      (\P. curve_ord l P f - curve_ord l P b))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH
     `&(num_of_int x) = x ==> x <= &(num_of_int x)`) THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC ISUM_POS_LE THEN
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 l IN w /\ (r:B->C)(ring_1 l) = ring_1 fb /\
    ~(ring_1 fb:C = ring_0 fb) /\ curve_ord fb y (ring_1 fb:C) = &0 /\
    (!P:B->bool. P IN sd INTER d1 ==> P IN sd) /\
    (!P:B->bool. P IN sd ==> curve_ord l P (ring_1 l) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; IN_INTER] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`]
        CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        CURVE_ORD_1) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f P:B->bool.
        f IN w /\ (!P. P IN sd INTER d1 ==> f IN P) /\ P IN sd INTER d1
        ==> &0 <= curve_ord l P f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THENL
   [ASM_CASES_TAC `(r:B->C) f = ring_0 fb` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "W1" (MP_TAC o SPECL [`ring_1 l:B`; `f:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{P:B->bool | P IN sd INTER d1 /\
                   curve_ord l P (f:B) < curve_ord l P (ring_1 l)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `P:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      SUBGOAL_THEN
       `&0 <= curve_ord l (P:B->bool) (f:B) /\
        curve_ord l P (ring_1 l) = &0`
      MP_TAC THENL [ASM_SIMP_TAC[]; INT_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES; INT_ADD_RID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `(r:B->C) f`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "W1" (MP_TAC o SPECL [`f:B`; `ring_1 l:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{P:B->bool | P IN sd INTER d1 /\
                 curve_ord l P (ring_1 l) < curve_ord l P (f:B)} =
    {P | P IN sd INTER d1 /\ ~(curve_ord l P f = &0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN
    ASM_CASES_TAC `(P:B->bool) IN sd INTER d1` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= curve_ord l (P:B->bool) (f:B) /\ curve_ord l P (ring_1 l) = &0`
    MP_TAC THENL [ASM_SIMP_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum {P:B->bool | P IN sd INTER d1 /\ ~(curve_ord l P (f:B) = &0)}
         (\P. curve_ord l P f - curve_ord l P (ring_1 l)) =
    isum {P | P IN sd INTER d1 /\ ~(curve_ord l P f = &0)}
         (\P. curve_ord l P f)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) (ring_1 l) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ADD_LID]);;

(* A sum over the common set is the sum over the two parts.                  *)
let CHART_FIBRE_ISUM_SPLIT = prove
 (`!(sd:K->bool) d1 f.
        FINITE {x | x IN sd /\ ~(f x = &0)}
        ==> isum {x | x IN sd /\ ~(f x = &0)} f =
            isum {x | x IN sd INTER d1 /\ ~(f x = &0)} f +
            isum {x | x IN sd DIFF d1 /\ ~(f x = &0)} f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:K | x IN sd /\ ~((f:K->int) x = &0)} =
    {x | x IN sd INTER d1 /\ ~(f x = &0)} UNION
    {x | x IN sd DIFF d1 /\ ~(f x = &0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_INTER; IN_DIFF] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ISUM_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:K | x IN sd /\ ~((f:K->int) x = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:K | x IN sd /\ ~((f:K->int) x = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF] THEN MESON_TAC[];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY;
                IN_DIFF] THEN
    MESON_TAC[]]);;

(* For a common unit regular on the common set the sum law and the two       *)
(* semicontinuities give the degree law on each part.                        *)
let CHART_FIBRE_SPLIT_EQ = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 (w2:B->bool) (r2:B->C) y1 y2 sd d1.
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\ field fb /\
        (!P. P IN sd ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN sd /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb)
             ==> isum {P | P IN sd /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y1 (r1 f) + curve_ord fb y2 (r2 f)) /\
        (!f. f IN w1 /\ ~(r1 f = ring_0 fb) /\
             (!P. P IN sd INTER d1 ==> f IN P)
             ==> curve_ord fb y1 (r1 f) <=
                 isum {P | P IN sd INTER d1 /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f)) /\
        (!f. f IN w2 /\ ~(r2 f = ring_0 fb) /\
             (!P. P IN sd DIFF d1 ==> f IN P)
             ==> curve_ord fb y2 (r2 f) <=
                 isum {P | P IN sd DIFF d1 /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f))
        ==> !f. f IN w1 /\ f IN w2 /\
                ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb) /\
                (!P. P IN sd ==> f IN P)
                ==> isum {P | P IN sd INTER d1 /\ ~(curve_ord l P f = &0)}
                         (\P. curve_ord l P f) =
                    curve_ord fb y1 (r1 f) /\
                    isum {P | P IN sd DIFF d1 /\ ~(curve_ord l P f = &0)}
                         (\P. curve_ord l P f) =
                    curve_ord fb y2 (r2 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2]) THEN
    LABEL_TAC "FIN" (el 3 ths) THEN LABEL_TAC "SUM" (el 4 ths) THEN
    LABEL_TAC "SC1" (el 5 ths) THEN LABEL_TAC "SC2" (el 6 ths)) THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "SUM" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "SC1" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_INTER]; ALL_TAC] THEN
  USE_THEN "SC2" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_DIFF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sd:(B->bool)->bool`; `d1:(B->bool)->bool`;
    `\P:B->bool. curve_ord l P (f:B)`] CHART_FIBRE_ISUM_SPLIT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `a0:int = isum {P:B->bool | P IN sd /\ ~(curve_ord l P (f:B) = &0)}
                  (\P. curve_ord l P f)` THEN
  ABBREV_TAC
   `a1:int = isum {P:B->bool | P IN sd INTER d1 /\
                               ~(curve_ord l P (f:B) = &0)}
                  (\P. curve_ord l P f)` THEN
  ABBREV_TAC
   `a2:int = isum {P:B->bool | P IN sd DIFF d1 /\
                               ~(curve_ord l P (f:B) = &0)}
                  (\P. curve_ord l P f)` THEN
  ABBREV_TAC `o1 = curve_ord fb y1 ((r1:B->C) f)` THEN
  ABBREV_TAC `o2 = curve_ord fb y2 ((r2:B->C) f)` THEN
  INT_ARITH_TAC);;

(* A function z with one simple zero of z - c on the fibre for every c of    *)
(* the maximal ideal is a coordinate: with regularity, the degree law.       *)
let CHART_FIBRE_DEGREE_OF_SIMPLE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN d /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y) /\
        (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
             ==> isum {P | P IN d /\
                           ~(curve_ord l P (ring_sub l z (h c)) = &0)}
                      (\P. curve_ord l P (ring_sub l z (h c))) = &1) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN d
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v)))
        ==> !f. f IN w /\ ~(r f = ring_0 fb)
                ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                         (\P. curve_ord l P f) =
                    curve_ord fb y (r f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`; `z:B`]
   CHART_FIBRE_DISC_ZERO) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "KC") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `d:(B->bool)->bool`; `z:B`]
   CHART_FIBRE_DEGREE_OF_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P:B->bool`; `P':B->bool`] THEN STRIP_TAC THEN
      USE_THEN "KC" (MP_TAC o SPEC `curve_eval (k,l) (h:A->B) P z`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC) THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "KC" (MP_TAC o SPEC `curve_eval (k,l) (h:A->B) P z`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* THE SPLIT. Two regular prolongations (w1,r1), (w2,r2) of v with one       *)
(* residue curve, places y1, y2 of it, and a common set sd of places of l    *)
(* on which only the sum of the two degree laws and the two-sided            *)
(* regularity are known. Let u be a unit of w1 without zero or pole on sd    *)
(* whose residue is a unit at y1, u' the same for w2 and y2, u u' a          *)
(* constant of the maximal ideal of v, integer powers of u (u') compensate   *)
(* every function for w2 (w1), and let z, z' be regular on sd with residues  *)
(* of order 1 at y1 (y2) that vanish at y2 (y1). If d1 is, on sd, the set   *)
(* of the places where the value of u is a unit of v, then sd INTER d1      *)
(* with (w1,r1,y1) and sd DIFF d1 with (w2,r2,y2) have regularity and the    *)
(* degree law.                                                               *)
let CHART_FIBRE_SPLIT = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 w2 r2 y1 y2 sd d1 u u' z z'.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y1 /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y2 /\
        (!P. P IN sd
             ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN sd /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb)
             ==> isum {P | P IN sd /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y1 (r1 f) + curve_ord fb y2 (r2 f)) /\
        (!f. f IN w1 /\ f IN w2 /\ (!P. P IN sd ==> f IN P)
             ==> (~(r1 f = ring_0 fb) ==> &0 <= curve_ord fb y1 (r1 f)) /\
                 (~(r2 f = ring_0 fb) ==> &0 <= curve_ord fb y2 (r2 f))) /\
        u IN w1 /\ u IN w2 /\ ~(r1 u = ring_0 fb) /\
        curve_ord fb y1 (r1 u) = &0 /\
        (!P. P IN sd ==> curve_ord l P u = &0) /\
        u' IN w1 /\ u' IN w2 /\ ~(r2 u' = ring_0 fb) /\
        curve_ord fb y2 (r2 u') = &0 /\
        (!P. P IN sd ==> curve_ord l P u' = &0) /\
        (?c. c IN v /\ ~(ring_inv k c IN v) /\ ring_mul l u u' = h c) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> ?n j. ~(n = 0) /\
                       ring_mul l (ring_pow l f n)
                                  (group_zpow (unit_group l) u j) IN w2 /\
                       ~(r2(ring_mul l (ring_pow l f n)
                              (group_zpow (unit_group l) u j)) = ring_0 fb)) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> ?n j. ~(n = 0) /\
                       ring_mul l (ring_pow l f n)
                                  (group_zpow (unit_group l) u' j) IN w1 /\
                       ~(r1(ring_mul l (ring_pow l f n)
                              (group_zpow (unit_group l) u' j)) =
                         ring_0 fb)) /\
        z IN w1 /\ z IN w2 /\ (!P. P IN sd ==> z IN P) /\
        curve_ord fb y1 (r1 z) = &1 /\
        ~(r2 z = ring_0 fb) /\ &0 < curve_ord fb y2 (r2 z) /\
        z' IN w1 /\ z' IN w2 /\ (!P. P IN sd ==> z' IN P) /\
        curve_ord fb y2 (r2 z') = &1 /\
        ~(r1 z' = ring_0 fb) /\ &0 < curve_ord fb y1 (r1 z') /\
        (!P. P IN sd
             ==> (P IN d1 <=> ring_inv k (curve_eval (k,l) h P u) IN v))
        ==> (!f. f IN w1 /\ (!P. P IN sd INTER d1 ==> f IN P)
                 ==> r1 f IN y1) /\
            (!f. f IN w1 /\ ~(r1 f = ring_0 fb)
                 ==> isum {P | P IN sd INTER d1 /\ ~(curve_ord l P f = &0)}
                          (\P. curve_ord l P f) =
                     curve_ord fb y1 (r1 f)) /\
            (!f. f IN w2 /\ (!P. P IN sd DIFF d1 ==> f IN P)
                 ==> r2 f IN y2) /\
            (!f. f IN w2 /\ ~(r2 f = ring_0 fb)
                 ==> isum {P | P IN sd DIFF d1 /\ ~(curve_ord l P f = &0)}
                          (\P. curve_ord l P f) =
                     curve_ord fb y2 (r2 f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths)
     [0;1;2;3;4;5;6;10;11;12;13;14;15;16;17;18;19;
      23;24;25;26;27;28;29;30;31;32;33;34]) THEN
    LABEL_TAC "FIN" (el 7 ths) THEN LABEL_TAC "SUM" (el 8 ths) THEN
    LABEL_TAC "REG2" (el 9 ths) THEN
    X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC (el 20 ths) THEN
    LABEL_TAC "COMP1" (el 21 ths) THEN LABEL_TAC "COMP2" (el 22 ths) THEN
    LABEL_TAC "UW" (el 35 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    LABEL_TAC "K1" (MESON[th]
     `!a:A. a IN v /\ (s:A->C) a = ring_0 fb
            ==> a = ring_0 k \/ ~(ring_inv k a IN v)`) THEN
    LABEL_TAC "K2" (MESON[th]
     `!a:A. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))
            ==> (s:A->C) a = ring_0 fb`))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `y1:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!P:B->bool. P IN sd ==> curve_place (k,l) (h:A->B) P) /\
    ~((r1:B->C) z = ring_0 fb) /\ ~((r2:B->C) z' = ring_0 fb) /\
    &0 < curve_ord fb y1 ((r1:B->C) z) /\
    &0 < curve_ord fb y2 ((r2:B->C) z')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_OF_NUM_LT; ARITH] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `curve_ord fb y1 ((r1:B->C) z) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      UNDISCH_TAC `curve_ord fb y2 ((r2:B->C) z') = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `y1:C->bool`;
    `y2:C->bool`; `sd:(B->bool)->bool`] CHART_FIBRE_SPLIT_NO_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "NZ") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `y1:C->bool`;
    `y2:C->bool`; `sd:(B->bool)->bool`] CHART_FIBRE_SPLIT_SMALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "SM") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `y1:C->bool`;
    `y2:C->bool`; `sd:(B->bool)->bool`] CHART_FIBRE_SPLIT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "VL") THEN
  SUBGOAL_THEN
   `(!P:B->bool.
        P IN sd
        ==> curve_eval (k,l) (h:A->B) P z IN v /\
            (s:A->C)(curve_eval (k,l) h P z) = ring_0 fb) /\
    (!P:B->bool.
        P IN sd
        ==> curve_eval (k,l) (h:A->B) P z' IN v /\
            (s:A->C)(curve_eval (k,l) h P z') = ring_0 fb)`
  (CONJUNCTS_THEN2 (LABEL_TAC "Z1") (LABEL_TAC "Z2")) THENL
   [CONJ_TAC THEN USE_THEN "SM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `u:B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `u':B`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!P:B->bool. P IN sd ==> (u:B) IN P /\ (u':B) IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u':B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN sd
        ==> curve_eval (k,l) (h:A->B) P u IN v /\
            curve_eval (k,l) h P u' IN v /\
            ring_mul k (curve_eval (k,l) h P u) (curve_eval (k,l) h P u') = c`
  (LABEL_TAC "UV") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "VL" (MP_TAC o SPECL [`P:B->bool`; `u:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    USE_THEN "VL" (MP_TAC o SPECL [`P:B->bool`; `u':B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`;
                   `u':B`] CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P:B->bool.
        P IN sd /\ ~(P IN d1)
        ==> (s:A->C)(curve_eval (k,l) (h:A->B) P u) = ring_0 fb) /\
    (!P:B->bool.
        P IN sd /\ P IN d1
        ==> ring_inv k (curve_eval (k,l) (h:A->B) P u) IN v)`
  (CONJUNCTS_THEN2 (LABEL_TAC "US") (LABEL_TAC "UD")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    (USE_THEN "UW" (MP_TAC o SPEC `P:B->bool`) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "K2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    (USE_THEN "UV" (MP_TAC o SPEC `P:B->bool`) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN sd /\ P IN d1
        ==> (s:A->C)(curve_eval (k,l) (h:A->B) P u') = ring_0 fb`
  (LABEL_TAC "US1") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "UV" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "UD" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `e = curve_eval (k,l) (h:A->B) P u` THEN
    ABBREV_TAC `e' = curve_eval (k,l) (h:A->B) P u'` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_inv k (e':A) IN v)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(ring_inv k (c:A) IN v)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A`; `e':A`] RING_INV_MUL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      USE_THEN "K2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P0:B->bool.
        P0 IN sd
        ==> ?e. e IN w1 /\ ~((r1:B->C) e = ring_0 fb) /\
                curve_ord fb y1 (r1 e) = (if P0 IN d1 then &1 else &0) /\
                (!P. P IN sd ==> &0 <= curve_ord l P e) /\
                &1 <= curve_ord l P0 e`
  (LABEL_TAC "F1") THENL
   [X_GEN_TAC `P0:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [EXISTS_TAC `ring_sub l z ((h:A->B)(curve_eval (k,l) h P0 z))` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `sd:(B->bool)->bool`; `z:B`;
        `P0:B->bool`] CHART_FIBRE_FACTOR_AT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_sub l u ((h:A->B)(curve_eval (k,l) h P0 u))` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `sd:(B->bool)->bool`; `u:B`;
        `P0:B->bool`] CHART_FIBRE_FACTOR_AT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P0:B->bool.
        P0 IN sd
        ==> ?e. e IN w2 /\ ~((r2:B->C) e = ring_0 fb) /\
                curve_ord fb y2 (r2 e) =
                (if P0 IN (:B->bool) DIFF d1 then &1 else &0) /\
                (!P. P IN sd ==> &0 <= curve_ord l P e) /\
                &1 <= curve_ord l P0 e`
  (LABEL_TAC "F2") THENL
   [X_GEN_TAC `P0:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    ASM_CASES_TAC `(P0:B->bool) IN d1` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `ring_sub l u' ((h:A->B)(curve_eval (k,l) h P0 u'))` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `sd:(B->bool)->bool`; `u':B`;
        `P0:B->bool`] CHART_FIBRE_FACTOR_AT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_sub l z' ((h:A->B)(curve_eval (k,l) h P0 z'))` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `sd:(B->bool)->bool`; `z':B`;
        `P0:B->bool`] CHART_FIBRE_FACTOR_AT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`;
    `subfield_generated fb (IMAGE (s:A->C) v)`; `y1:C->bool`;
    `sd:(B->bool)->bool`; `u:B`] CHART_FIBRE_SPLIT_REGS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    USE_THEN "REG2" (MP_TAC o SPEC `f:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "RS1")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `w1:B->bool`; `r1:B->C`;
    `subfield_generated fb (IMAGE (s:A->C) v)`; `y2:C->bool`;
    `sd:(B->bool)->bool`; `u':B`] CHART_FIBRE_SPLIT_REGS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    USE_THEN "REG2" (MP_TAC o SPEC `f:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "RS2")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `subfield_generated fb (IMAGE (s:A->C) v)`;
    `y1:C->bool`; `sd:(B->bool)->bool`; `d1:(B->bool)->bool`]
   CHART_FIBRE_SPLIT_SIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RD1") (LABEL_TAC "SC1")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `subfield_generated fb (IMAGE (s:A->C) v)`;
    `y2:C->bool`; `sd:(B->bool)->bool`; `(:B->bool) DIFF d1`]
   CHART_FIBRE_SPLIT_SIDE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SET_RULE
   `(sd:(B->bool)->bool) INTER ((:B->bool) DIFF d1) = sd DIFF d1`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RD2") (LABEL_TAC "SC2")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `y1:C->bool`;
    `y2:C->bool`; `sd:(B->bool)->bool`; `d1:(B->bool)->bool`]
   CHART_FIBRE_SPLIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "EQ") THEN
  SUBGOAL_THEN
   `!a. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))
        ==> (h:A->B) a IN w1 /\ h a IN w2 /\
            (r1:B->C)(h a) = ring_0 fb /\ (r2:B->C)(h a) = ring_0 fb /\
            a IN ring_carrier k`
  (LABEL_TAC "MC") THENL
   [X_GEN_TAC `a:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:A->C) a = ring_0 fb` ASSUME_TAC THENL
     [USE_THEN "K2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))
         ==> isum {P:B->bool | P IN sd INTER d1 /\
                     ~(curve_ord l P (ring_sub l z ((h:A->B) a)) = &0)}
                  (\P. curve_ord l P (ring_sub l z (h a))) = &1) /\
    (!a. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))
         ==> isum {P:B->bool | P IN sd DIFF d1 /\
                     ~(curve_ord l P (ring_sub l z' ((h:A->B) a)) = &0)}
                  (\P. curve_ord l P (ring_sub l z' (h a))) = &1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ZS1") (LABEL_TAC "ZS2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "MC" (MP_TAC o SPEC `a:A`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THENL
     [USE_THEN "EQ" (MP_TAC o SPEC `ring_sub l z ((h:A->B) a)`);
      USE_THEN "EQ" (MP_TAC o SPEC `ring_sub l z' ((h:A->B) a)`)] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[RING_SUB_RZERO] THEN X_GEN_TAC `P:B->bool` THEN
       DISCH_TAC THEN
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
         CURVE_PLACE_IMP) THEN
       ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB];
       ASM_SIMP_TAC[RING_SUB_RZERO] THEN CONV_TAC TAUT]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d SUBSET sd
        ==> (!P:B->bool.
                P IN d
                ==> curve_place (k,l) (h:A->B) P /\
                    curve_place_degree (k,l) h P = 1) /\
            (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
                 ==> FINITE {P:B->bool | P IN d /\
                                         ~(curve_ord l P (f:B) = &0)}) /\
            (!P:B->bool.
                P IN d
                ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                    (curve_eval (k,l) h P z = ring_0 k \/
                     ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
            (!P:B->bool.
                P IN d
                ==> z' IN P /\ curve_eval (k,l) h P z' IN v /\
                    (curve_eval (k,l) h P z' = ring_0 k \/
                     ~(ring_inv k (curve_eval (k,l) h P z') IN v)))`
  (LABEL_TAC "SUB") THENL
   [X_GEN_TAC `d:(B->bool)->bool` THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      X_GEN_TAC `f:B` THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{P:B->bool | P IN sd /\ ~(curve_ord l P (f:B) = &0)}` THEN
      CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(P:B->bool) IN sd` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "Z1" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "K1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(P:B->bool) IN sd` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "Z2" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "K1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "SUB" (MP_TAC o SPEC `(sd:(B->bool)->bool) DIFF d1`) THEN
  USE_THEN "SUB" (MP_TAC o SPEC `(sd:(B->bool)->bool) INTER d1`) THEN
  REWRITE_TAC[INTER_SUBSET; SUBSET_DIFF] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `y1:C->bool`; `(sd:(B->bool)->bool) INTER d1`;
      `z:B`] CHART_FIBRE_DEGREE_OF_SIMPLE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w2:B->bool`; `r2:B->C`; `y2:C->bool`; `(sd:(B->bool)->bool) DIFF d1`;
      `z':B`] CHART_FIBRE_DEGREE_OF_SIMPLE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A component chart with fewer nodes: new places over some of the nodes,    *)
(* with the pointwise law and the degree law on the new fibres.              *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_EXTEND = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom0 nodes0 pm nodes nw.
        component_chart (k,l) h v (fb,s) (w,r) (dom0,nodes0,pm) /\
        nodes SUBSET nodes0 /\
        (!P. P IN nw
             ==> curve_place (k,l) h P /\ pm P IN nodes0 /\
                 ~(pm P IN nodes)) /\
        (!P f. P IN nw /\ curve_place_degree (k,l) h P = 1 /\ f IN w /\
               (!P'. P' IN nw /\ pm P' = pm P ==> f IN P')
               ==> r f IN pm P /\ curve_eval (k,l) h P f IN v /\
                   (r f = s(curve_eval (k,l) h P f) \/
                    ~(ring_inv fb
                        (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                      IN pm P))) /\
        (!f q. f IN w /\ ~(r f = ring_0 fb) /\
               q IN nodes0 /\ ~(q IN nodes) /\
               FINITE {P | P IN nw /\ pm P = q /\ ~(curve_ord l P f = &0)}
               ==> isum {P | P IN nw /\ pm P = q /\
                             ~(curve_ord l P f = &0)}
                        (\P. curve_ord l P f) =
                   curve_ord fb q (r f))
        ==> component_chart (k,l) h v (fb,s) (w,r) (dom0 UNION nw,nodes,pm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5]) THEN
      LABEL_TAC "PT0" (el 6 ths) THEN LABEL_TAC "DG0" (el 7 ths))
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1]) THEN
      LABEL_TAC "PT1" (el 2 ths) THEN LABEL_TAC "DG1" (el 3 ths))) THEN
  ASM_REWRITE_TAC[IN_UNION] THEN
  SUBGOAL_THEN `!q:C->bool. q IN nodes ==> q IN nodes0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[FINITE_SUBSET];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`P:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THEN
    X_GEN_TAC `f:B` THEN STRIP_TAC THENL
     [USE_THEN "PT0" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "PT1" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN X_GEN_TAC `e:(B->bool)frag` THEN
  STRIP_TAC THEN X_GEN_TAC `q:C->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(q:C->bool) IN nodes0` THENL
   [SUBGOAL_THEN
     `{P:B->bool | P IN frag_support e /\ pm P = (q:C->bool)} =
      {P | P IN nw /\ pm P = q /\ ~(curve_ord l P (f:B) = &0)}`
    (LABEL_TAC "SE") THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
      X_GEN_TAC `P:B->bool` THEN
      ASM_CASES_TAC `(pm:(B->bool)->(C->bool)) P = q` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(P:B->bool) IN nw` THENL
       [ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `(P:B->bool) IN dom0` THENL
         [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `isum {P:B->bool | P IN nw /\ pm P = (q:C->bool) /\
                        ~(curve_ord l P (f:B) = &0)}
           (\P. curve_ord l P f)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "DG1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "SE" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support(e:(B->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dest_frag(mk_frag(\P:B->bool. if P IN dom0
                                  then dest_frag (e:(B->bool)frag) P
                                  else &0)) =
    (\P. if P IN dom0 then dest_frag e P else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support(e:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "DG0" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `mk_frag(\P:B->bool. if P IN dom0
                        then dest_frag (e:(B->bool)frag) P else &0)`) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{P:B->bool |
       P IN frag_support
             (mk_frag(\P. if P IN dom0 then dest_frag e P else &0)) /\
       pm P = (q:C->bool)} =
    {P | P IN frag_support (e:(B->bool)frag) /\ pm P = q}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN
    ASM_CASES_TAC `(pm:(B->bool)->(C->bool)) P = q` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(P:B->bool) IN dom0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(P:B->bool) IN nw` THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The laws of a component chart on its fibres, and the extension of a chart *)
(* from the degree law alone.                                                *)
(* ------------------------------------------------------------------------- *)

(* The degree law gives the regularity of the residue.                       *)
let CHART_FIBRE_REGULAR_OF_DEGREE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y d.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        (!P. P IN d ==> curve_place (k,l) h P) /\
        (!f. f IN w /\ ~(r f = ring_0 fb)
             ==> isum {P | P IN d /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y (r f))
        ==> !f. f IN w /\ (!P. P IN d ==> f IN P) ==> r f IN y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2]) THEN
    LABEL_TAC "DG" (el 3 ths)) THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`; `fb:C ring`;
    `I:C->C`; `y:C->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(r:B->C) f = ring_0 fb` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`; `fb:C ring`;
    `I:C->C`; `y:C->bool`; `(r:B->C) f`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "DG" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[]);;

(* The degree law of a component chart on the fibre over a place that is     *)
(* not a node, as a sum over the fibre.                                      *)
let COMPONENT_CHART_FIBRE_DEGREE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y f.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        FINITE {P | P IN dom /\ ~(curve_ord l P f = &0)} /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\ f IN w /\ ~(r f = ring_0 fb)
        ==> isum {P | P IN dom /\ pm P = y /\ ~(curve_ord l P f = &0)}
                 (\P. curve_ord l P f) =
            curve_ord fb y (r f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> LABEL_TAC "DG0" (el 7 (CONJUNCTS th))) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `dest_frag(mk_frag(\P:B->bool. if P IN dom then curve_ord l P (f:B)
                                  else &0)) =
    (\P. if P IN dom then curve_ord l P f else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P:B->bool | P IN dom /\ ~(curve_ord l P (f:B) = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "DG0" (MP_TAC o SPEC `f:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `mk_frag(\P:B->bool. if P IN dom then curve_ord l P (f:B) else &0)`) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{P:B->bool |
       P IN frag_support
             (mk_frag(\P. if P IN dom then curve_ord l P (f:B) else &0)) /\
       pm P = (y:C->bool)} =
    {P | P IN dom /\ pm P = y /\ ~(curve_ord l P f = &0)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN
    ASM_CASES_TAC `(P:B->bool) IN dom` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* A chart with fewer nodes from the degree law on the new fibres alone      *)
(* (the pointwise law follows: CHART_FIBRE_POINTWISE).                       *)
let COMPONENT_CHART_EXTEND_OF_DEGREE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom0 nodes0 pm nodes nw.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom0,nodes0,pm) /\
        nodes SUBSET nodes0 /\
        (!P. P IN nw
             ==> curve_place (k,l) h P /\
                 curve_place_degree (k,l) h P = 1 /\
                 pm P IN nodes0 /\ ~(pm P IN nodes)) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN nw /\ ~(curve_ord l P f = &0)}) /\
        (!f q. f IN w /\ ~(r f = ring_0 fb) /\
               q IN nodes0 /\ ~(q IN nodes)
               ==> isum {P | P IN nw /\ pm P = q /\
                             ~(curve_ord l P f = &0)}
                        (\P. curve_ord l P f) =
                   curve_ord fb q (r f))
        ==> component_chart (k,l) h v (fb,s) (w,r)
                            (dom0 UNION nw,nodes,pm)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4]) THEN
    LABEL_TAC "FIN" (el 5 ths) THEN LABEL_TAC "DG" (el 6 ths)) THEN
  SUBGOAL_THEN
   `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
    (!P. curve_place (k,l) h P
         ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                         ((pm:(B->bool)->(C->bool)) P))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                      (dom0,nodes0,pm)` THEN
    REWRITE_TAC[component_chart] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPONENT_CHART_EXTEND THEN
  EXISTS_TAC `nodes0:(C->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC;
    REPEAT STRIP_TAC THEN USE_THEN "DG" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN ring_carrier l /\ ~(f1 = ring_0 l)
           ==> FINITE {P':B->bool | P' IN nw /\
                                    pm P' = (pm:(B->bool)->(C->bool)) P /\
                                    ~(curve_ord l P' f1 = &0)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `f1:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P':B->bool | P' IN nw /\ ~(curve_ord l P' (f1:B) = &0)}` THEN
    CONJ_TAC THENL
     [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN w /\ ~(r f1 = ring_0 (fb:C ring))
           ==> isum {P':B->bool | P' IN nw /\
                                  pm P' = (pm:(B->bool)->(C->bool)) P /\
                                  ~(curve_ord l P' f1 = &0)}
                    (\P'. curve_ord l P' f1) =
               curve_ord fb (pm P) (r f1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "DG" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN w /\
           (!P':B->bool. P' IN nw /\ pm P' = (pm:(B->bool)->(C->bool)) P
                         ==> f1 IN P')
           ==> (r:B->C) f1 IN pm P`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`;
      `{P':B->bool | P' IN nw /\ pm P' = (pm:(B->bool)->(C->bool)) P}`]
     CHART_FIBRE_REGULAR_OF_DEGREE) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`;
    `{P':B->bool | P' IN nw /\ pm P' = (pm:(B->bool)->(C->bool)) P}`]
   CHART_FIBRE_POINTWISE) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `f:B`]) THEN
    ASM_REWRITE_TAC[]]);;

(* The disc over a place y that is not a node of a component chart: a        *)
(* function z of w regular on the fibre with r z of order 1 at y maps the    *)
(* fibre one to one onto the maximal ideal of v.                             *)
let COMPONENT_CHART_FIBRE_DISC = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y z.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        (!P. P IN dom ==> curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN dom /\ ~(curve_ord l P f = &0)}) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y ==> z IN P)
        ==> (!P. P IN dom /\ pm P = y
                 ==> curve_eval (k,l) h P z IN v /\
                     (curve_eval (k,l) h P z = ring_0 k \/
                      ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
            (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                 ==> ?!P. P IN dom /\ pm P = y /\
                          curve_eval (k,l) h P z = c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;5;6;7;8;9]) THEN
    LABEL_TAC "FIN" (el 4 ths)) THEN
  MP_TAC(ASSUME
   `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r) (dom,nodes,pm)`) THEN
  REWRITE_TAC[component_chart] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC (el 0 ths) THEN ASSUME_TAC (el 1 ths) THEN
    LABEL_TAC "PT0" (el 6 ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN ring_carrier l /\ ~(f1 = ring_0 l)
           ==> FINITE {P:B->bool | P IN dom /\
                                   (pm:(B->bool)->(C->bool)) P = y /\
                                   ~(curve_ord l P f1 = &0)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `f1:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P:B->bool | P IN dom /\ ~(curve_ord l P (f1:B) = &0)}` THEN
    CONJ_TAC THENL
     [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1:B. f1 IN w /\ ~(r f1 = ring_0 (fb:C ring))
           ==> isum {P:B->bool | P IN dom /\
                                 (pm:(B->bool)->(C->bool)) P = y /\
                                 ~(curve_ord l P f1 = &0)}
                    (\P. curve_ord l P f1) =
               curve_ord fb y (r f1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPONENT_CHART_FIBRE_DEGREE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `v:A->bool`; `s:A->C`; `w:B->bool`;
      `nodes:(C->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "FIN" MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P f1. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y /\ f1 IN w /\
           (!P'. P' IN dom /\ pm P' = y ==> f1 IN P')
           ==> (r:B->C) f1 IN y /\ curve_eval (k,l) (h:A->B) P f1 IN v /\
               (r f1 = (s:A->C)(curve_eval (k,l) h P f1) \/
                ~(ring_inv fb
                    (ring_sub fb (s(curve_eval (k,l) h P f1)) (r f1))
                  IN y))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "PT0" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `f1:B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`;
    `{P:B->bool | P IN dom /\ (pm:(B->bool)->(C->bool)) P = y}`; `z:B`]
   CHART_FIBRE_DISC) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]);;

(* The extension of a chart with its discs: from a component chart, the      *)
(* degree law on the new fibres and, for every place y that is no longer a   *)
(* node, a function of w regular over y whose residue has order 1 at y:      *)
(* the chart with fewer nodes, and over every such y the fibre is a disc.    *)
let COMPONENT_CHART_EXTEND_DISCS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom0 nodes0 pm nodes nw.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom0,nodes0,pm) /\
        nodes SUBSET nodes0 /\
        (!P. P IN nw
             ==> curve_place (k,l) h P /\ pm P IN nodes0 /\
                 ~(pm P IN nodes)) /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | curve_place (k,l) h P /\
                             ~(curve_ord l P f = &0)}) /\
        (!f q. f IN w /\ ~(r f = ring_0 fb) /\
               q IN nodes0 /\ ~(q IN nodes)
               ==> isum {P | P IN nw /\ pm P = q /\
                             ~(curve_ord l P f = &0)}
                        (\P. curve_ord l P f) =
                   curve_ord fb q (r f)) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
             ~(y IN nodes)
             ==> ?z. z IN w /\ curve_ord fb y (r z) = &1 /\
                     (!P. curve_place (k,l) h P /\ pm P = y ==> z IN P))
        ==> component_chart (k,l) h v (fb,s) (w,r)
                            (dom0 UNION nw,nodes,pm) /\
            (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                 ~(y IN nodes)
                 ==> ?z. z IN w /\ ~(r z = ring_0 fb) /\
                         curve_ord fb y (r z) = &1 /\
                         (!P. P IN dom0 UNION nw /\ pm P = y
                              ==> z IN P /\
                                  curve_eval (k,l) h P z IN v /\
                                  (curve_eval (k,l) h P z = ring_0 k \/
                                   ~(ring_inv k (curve_eval (k,l) h P z)
                                     IN v))) /\
                         (!c. c IN v /\
                              (c = ring_0 k \/ ~(ring_inv k c IN v))
                              ==> ?!P. P IN dom0 UNION nw /\ pm P = y /\
                                       curve_eval (k,l) h P z = c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5]) THEN
    LABEL_TAC "FIN" (el 6 ths) THEN LABEL_TAC "DG" (el 7 ths) THEN
    LABEL_TAC "CO" (el 8 ths)) THEN
  SUBGOAL_THEN
   `!P:B->bool. P IN dom0 UNION nw ==> curve_place (k,l) (h:A->B) P`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                      (dom0,nodes0,pm)`) THEN
    REWRITE_TAC[component_chart; IN_UNION] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN ring_carrier l /\ ~(f = ring_0 l)
          ==> FINITE {P:B->bool | P IN dom0 UNION nw /\
                                  ~(curve_ord l P f = &0)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P:B->bool | curve_place (k,l) (h:A->B) P /\
                   ~(curve_ord l P (f:B) = &0)}` THEN
    CONJ_TAC THENL
     [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                    (dom0 UNION nw,nodes,pm)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPONENT_CHART_EXTEND_OF_DEGREE THEN
    EXISTS_TAC `nodes0:(C->bool)->bool` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `f:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P:B->bool | curve_place (k,l) (h:A->B) P /\
                   ~(curve_ord l P (f:B) = &0)}` THEN
    CONJ_TAC THENL
     [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
  USE_THEN "CO" (MP_TAC o SPEC `y:C->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ZR")))) THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb y ((r:B->C) z) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `(dom0:(B->bool)->bool) UNION nw`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
    `z:B`] COMPONENT_CHART_FIBRE_DISC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "ZR" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "VA") (LABEL_TAC "UN")) THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "UN" ACCEPT_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
   [USE_THEN "ZR" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "VA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A function of w with nonzero residue is a nonzero element of l.           *)
let CHART_FIBRE_REGPRO_NONZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
        regular_prolongation (k,l) h v (fb,s) (w,r)
        ==> !f. f IN w /\ ~(r f = ring_0 fb)
                ==> f IN ring_carrier l /\ ~(f = ring_0 l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~((r:B->C)(ring_0 l) = ring_0 fb)` THEN ASM_REWRITE_TAC[]);;

type_invention_error := mg_x0model_fibres_saved_tie;;
the_interface := mg_x0model_fibres_saved_interface;;
