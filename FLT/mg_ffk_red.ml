(* ========================================================================= *)
(* The degree of the q-expansion function field under a homomorphism from a  *)
(* valuation subring of the constants, and under a homomorphism of the       *)
(* fields of constants.                                                      *)
(*                                                                           *)
(* Part 1: the reduction of relations.                                       *)
(*   VALUATION_SUBRING_MIN_DIVISOR_FINITE, VALUATION_REDUCED_RELATION,       *)
(*   INT_SERIES_C_LINEAR_COEFFWISE, INT_SERIES_C_EQ_ZERO_COEFF,              *)
(*   INT_SERIES_C_RATIO_CLEAR, INT_SERIES_C_RELATION_REDUCE: a nontrivial    *)
(*   L-linear relation among ratios of integer series gives a nontrivial     *)
(*   k-linear relation among the same ratios over k, for a ring homomorphism *)
(*   from a valuation subring of L to the field k.                           *)
(* ========================================================================= *)

needs "FLT/mg_ffk_bc.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_alg.ml";;

let mg_ffk_red_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* A finite set of nonzero elements of a field has an element that divides  *)
(* all the others in a valuation subring (the local lemma mind of           *)
(* FLT/powserspansat.ml).                                                   *)

let VALUATION_SUBRING_MIN_DIVISOR_FINITE = prove
 (`!(l:A ring) a0 s.
     valuation_subring l a0 /\ FINITE s /\ s SUBSET ring_carrier l /\
     ~(ring_0 l IN s) /\ ~(s = {})
     ==> ?c. c IN s /\ !y. y IN s ==> ring_div l y c IN a0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_1 l IN (a0:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z:A. y IN ring_carrier l /\ ~(y = ring_0 l) /\
            z IN ring_carrier l /\ ~(z = ring_0 l)
            ==> ring_div l y z IN ring_carrier l /\
                ~(ring_div l y z = ring_0 l) /\
                ring_inv l (ring_div l y z) = ring_div l z y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `y:A`; `z:A`] (prove
     (`!f (y:A) z. field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
                   ~(y = ring_0 f) /\ ~(z = ring_0 f)
                   ==> ring_inv f (ring_mul f y (ring_inv f z)) =
                       ring_mul f z (ring_inv f y)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET; IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier l /\ ~(c = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div l x c IN (a0:A->bool) \/ ring_div l c x IN a0`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [EXISTS_TAC `c:A` THEN ASM_MESON_TAC[];
    EXISTS_TAC `x:A` THEN REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN
    STRIP_TAC THENL
     [ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div l y x = ring_mul l (ring_div l y c) (ring_div l c (x:A))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`l:A ring`; `y:A`; `c:A`; `x:A`] (prove
       (`!f (y:A) c x. field f /\ y IN ring_carrier f /\
           c IN ring_carrier f /\ x IN ring_carrier f /\
           ~(c = ring_0 f) /\ ~(x = ring_0 f)
           ==> ring_mul f y (ring_inv f x) =
               ring_mul f (ring_mul f y (ring_inv f c))
                          (ring_mul f c (ring_inv f x))`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[IN_SUBRING_MUL]]]);;

(* A linear relation with coefficients in a field L among integer vectors    *)
(* gives, after division by a coefficient that divides the others in the     *)
(* valuation subring v, a relation over any field k that receives a          *)
(* homomorphism from v, with one coefficient equal to 1.                     *)

let VALUATION_REDUCED_RELATION = prove
 (`!(L:B ring) v (k:C ring) (pr:B->C) (t:X->bool) (l:X->B) (w:X->K->int).
      valuation_subring L v /\ field k /\
      ring_homomorphism(subring_generated L v,k) pr /\
      FINITE t /\ (!i. i IN t ==> l i IN ring_carrier L) /\
      (?i. i IN t /\ ~(l i = ring_0 L)) /\
      (!m. ring_sum L t (\i. ring_mul L (l i) (ring_of_int L (w i m))) =
           ring_0 L)
      ==> ?l'. (!i. i IN t ==> l' i IN ring_carrier k) /\
               (?i. i IN t /\ ~(l' i = ring_0 k)) /\
               (!m. ring_sum k t
                     (\i. ring_mul k (l' i) (ring_of_int k (w i m))) =
                    ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rel"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`;
                 `{(l:X->B) i | i | i IN t /\ ~(l i = ring_0 L)}`]
    VALUATION_SUBRING_MIN_DIVISOR_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (l:X->B) t` THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:X` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (LABEL_TAC "div"))) THEN
  ABBREV_TAC `c = (l:X->B) i0` THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier L` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN t ==> ring_div L ((l:X->B) i) c IN v`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(l:X->B) i = ring_0 L` THENL
     [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; IN_SUBRING_0];
      USE_THEN "div" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated L (v:B->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(!n. (pr:B->C)(ring_of_int L n) = ring_of_int k n) /\
    pr(ring_0 L) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
      USE_THEN "hom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  EXISTS_TAC `\i:X. (pr:B->C) (ring_div L (l i) c)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    EXISTS_TAC `i0:X` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_div L (c:B) c = ring_1 L` SUBST1_TAC THENL
     [MATCH_MP_TAC(prove
       (`!r (c:B). field r /\ c IN ring_carrier r /\ ~(c = ring_0 r)
                   ==> ring_div r c c = ring_1 r`,
        REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  X_GEN_TAC `m:K` THEN
  SUBGOAL_THEN
   `!i. i IN t
        ==> ring_mul L (ring_div L ((l:X->B) i) c)
                       (ring_of_int L ((w:X->K->int) i m)) IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_INT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(pr:B->C)
     (ring_sum (subring_generated L v) t
       (\i:X. ring_mul L (ring_div L (l i) c)
                         (ring_of_int L ((w:X->K->int) i m))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    USE_THEN "hom" (fun th -> MP_TAC(ISPECL
     [`\i:X. ring_mul L (ring_div L ((l:X->B) i) c)
                        (ring_of_int L ((w:X->K->int) i m))`;
      `t:X->bool`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[IN_SUBRING_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED;
               SET_RULE
                `(!i:X. i IN t ==> P i) ==> {i | i IN t /\ P i} = t`] THEN
  SUBGOAL_THEN
   `ring_sum L t
     (\i:X. ring_mul L (ring_div L ((l:X->B) i) c)
                       (ring_of_int L ((w:X->K->int) i m))) =
    ring_mul L (ring_inv L c)
     (ring_sum L t (\i. ring_mul L (l i) (ring_of_int L (w i m))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`L:B ring`;
      `\i:X. ring_mul L ((l:X->B) i) (ring_of_int L ((w:X->K->int) i m))`;
      `ring_inv L (c:B)`; `t:X->bool`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; RING_OF_INT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:X` THEN DISCH_TAC THEN REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(prove
     (`!r (a:B) b z.
          a IN ring_carrier r /\ b IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_mul r a b) z = ring_mul r b (ring_mul r a z)`,
      REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[])) THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_INT];
    USE_THEN "rel" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV]]);;

(* A linear combination of images of integer power series in the Laurent     *)
(* field vanishes iff it vanishes coefficient by coefficient.                *)

let INT_SERIES_C_LINEAR_COEFFWISE = prove
 (`!(r:A ring) (t:X->bool) (l:X->A) (w:X->(1->num)->int).
        field r /\ FINITE t /\ (!i. i IN t ==> l i IN ring_carrier r)
        ==> (ring_sum (laurent_field r) t
               (\i. ring_mul (laurent_field r) (laurent_const r (l i))
                                               (int_series_c r (w i))) =
             ring_0 (laurent_field r) <=>
             !m. ring_sum r t (\i. ring_mul r (l i) (ring_of_int r (w i m))) =
                 ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "inj"))) THEN
  SUBGOAL_THEN
   `!i. i IN t
        ==> (\m. ring_mul r ((l:X->A) i)
                   (ring_of_int r ((w:X->(1->num)->int) i m))) IN
            ring_carrier(powser_ring r (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (laurent_field r) t
     (\i. ring_mul (laurent_field r) (laurent_const r ((l:X->A) i))
            (int_series_c r ((w:X->(1->num)->int) i))) =
    laurent_embed r
     (\m. ring_sum r t (\i. ring_mul r (l i) (ring_of_int r (w i m))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(:1)`;
      `\i:X. (\m:1->num. ring_mul r ((l:X->A) i)
                (ring_of_int r ((w:X->(1->num)->int) i m)))`;
      `t:X->bool`] POWSER_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hom" (fun th -> MP_TAC(ISPECL
     [`\i:X. (\m:1->num. ring_mul r ((l:X->A) i)
                (ring_of_int r ((w:X->(1->num)->int) i m)))`;
      `t:X->bool`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; laurent_const; INT_SERIES_C] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `(l:X->A) i`;
      `\m:1->num. ring_of_int (r:A ring) ((w:X->(1->num)->int) i m)`]
     POWSER_MUL_CONST)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`;
        `\m:1->num. ring_of_int (r:A ring) ((w:X->(1->num)->int) i m)`]
        LRW_POWSER1_CARRIER) THEN
      REWRITE_TAC[COEFF; RING_OF_INT; POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
      SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "hom" (fun th -> MP_TAC(ISPECL
     [`poly_const r ((l:X->A) i):(1->num)->A`;
      `\m:1->num. ring_of_int (r:A ring) ((w:X->(1->num)->int) i m)`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES] THEN
    GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT] THEN
    REWRITE_TAC[poly_const] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  USE_THEN "inj" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; FUN_EQ_THM;
              COND_ID]);;

let INT_SERIES_C_EQ_ZERO_COEFF = prove
 (`!(r:A ring) (p:(1->num)->int).
        field r
        ==> (int_series_c r p = ring_0(laurent_field r) <=>
             !m. ring_of_int r (p m) = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))) THEN
  REWRITE_TAC[INT_SERIES_C] THEN
  USE_THEN "inj" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; FUN_EQ_THM;
              COND_ID]);;

(* Clearing the denominators of a combination of ratios of integer series.   *)

let INT_SERIES_C_RATIO_CLEAR = prove
 (`!(r:A ring) (t:X->bool) (l:X->A) (c:X->(1->num)->int)
    (e:X->(1->num)->int).
        field r /\ FINITE t /\ (!i. i IN t ==> l i IN ring_carrier r) /\
        (!i. i IN t ==> ~(int_series_c r (e i) = ring_0(laurent_field r)))
        ==> (ring_sum (laurent_field r) t
              (\i. ring_mul (laurent_field r) (laurent_const r (l i))
                    (ring_div (laurent_field r) (int_series_c r (c i))
                                                (int_series_c r (e i)))) =
             ring_0(laurent_field r) <=>
             ring_sum (laurent_field r) t
              (\i. ring_mul (laurent_field r) (laurent_const r (l i))
                    (int_series_c r
                      (ring_mul (powser_ring integer_ring (:1)) (c i)
                        (ring_product (powser_ring integer_ring (:1))
                           (t DELETE i) e)))) =
             ring_0(laurent_field r))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ee = int_series_c (r:A ring)
          (ring_product (powser_ring integer_ring (:1)) t
             (e:X->(1->num)->int))` THEN
  SUBGOAL_THEN `field(laurent_field (r:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `r:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  SUBGOAL_THEN
   `(!p. int_series_c (r:A ring) p IN ring_carrier(laurent_field r)) /\
    (!a. a IN ring_carrier r
         ==> laurent_const r a IN ring_carrier(laurent_field r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_CONST] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring integer_ring (:1)` THEN
    ASM_REWRITE_TAC[FFK_INT_POWSER_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ee:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(laurent_field r) /\
    ~(ee = ring_0(laurent_field (r:A ring)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ee" THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (fun th -> MP_TAC(ISPECL
     [`e:X->(1->num)->int`; `t:X->bool`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT th))) THEN
    ASM_REWRITE_TAC[FFK_INT_POWSER_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 o_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (laurent_field r) t
     (\i. ring_mul (laurent_field r) (laurent_const r ((l:X->A) i))
           (int_series_c r
             (ring_mul (powser_ring integer_ring (:1)) (c i)
               (ring_product (powser_ring integer_ring (:1))
                  (t DELETE i) (e:X->(1->num)->int))))) =
    ring_mul (laurent_field r) ee
     (ring_sum (laurent_field r) t
       (\i. ring_mul (laurent_field r) (laurent_const r (l i))
             (ring_div (laurent_field r) (int_series_c r (c i))
                                         (int_series_c r (e i)))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (r:A ring)`;
      `\i:X. ring_mul (laurent_field r) (laurent_const r ((l:X->A) i))
              (ring_div (laurent_field r)
                 (int_series_c r ((c:X->(1->num)->int) i))
                 (int_series_c r ((e:X->(1->num)->int) i)))`;
      `ee:((1->num)->A)#((1->num)->A)->bool`; `t:X->bool`]
     RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`powser_ring integer_ring (:1)`; `e:X->(1->num)->int`; `t:X->bool`;
      `i:X`] RING_PRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[FFK_INT_POWSER_CARRIER] THEN
    DISCH_THEN(fun th -> EXPAND_TAC "ee" THEN SUBST1_TAC(SYM th)) THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC
     [REWRITE_RULE[FFK_INT_POWSER_CARRIER]
       (MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    MATCH_MP_TAC(prove
     (`!r (a:B) c e p.
          field r /\ a IN ring_carrier r /\ c IN ring_carrier r /\
          e IN ring_carrier r /\ p IN ring_carrier r /\ ~(e = ring_0 r)
          ==> ring_mul r a (ring_mul r c p) =
              ring_mul r (ring_mul r e p) (ring_mul r a (ring_div r c e))`,
      REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUM]]);;

(* The reduction of relations: a nontrivial L-linear relation among ratios   *)
(* of integer series (the denominators not zero over k) gives a nontrivial   *)
(* k-linear relation among the same ratios read over k, for a homomorphism   *)
(* pr from a valuation subring of L to k.                                    *)

let INT_SERIES_C_RELATION_REDUCE = prove
 (`!(L:B ring) v (k:C ring) (pr:B->C) (t:X->bool) (l:X->B)
    (c:X->(1->num)->int) (e:X->(1->num)->int).
      valuation_subring L v /\ ring_char L = 0 /\ field k /\
      ring_homomorphism(subring_generated L v,k) pr /\
      FINITE t /\ (!i. i IN t ==> l i IN ring_carrier L) /\
      (?i. i IN t /\ ~(l i = ring_0 L)) /\
      (!i. i IN t ==> ~(int_series_c k (e i) = ring_0(laurent_field k))) /\
      ring_sum (laurent_field L) t
       (\i. ring_mul (laurent_field L) (laurent_const L (l i))
             (ring_div (laurent_field L) (int_series_c L (c i))
                                         (int_series_c L (e i)))) =
      ring_0(laurent_field L)
      ==> ?l'. (!i. i IN t ==> l' i IN ring_carrier k) /\
               (?i. i IN t /\ ~(l' i = ring_0 k)) /\
               ring_sum (laurent_field k) t
                (\i. ring_mul (laurent_field k) (laurent_const k (l' i))
                      (ring_div (laurent_field k) (int_series_c k (c i))
                                                  (int_series_c k (e i)))) =
               ring_0(laurent_field k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `!i. i IN t
        ==> ~(int_series_c (L:B ring) ((e:X->(1->num)->int) i) =
              ring_0(laurent_field L))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:X` o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[INT_SERIES_C_EQ_ZERO_COEFF; CONTRAPOS_THM] THEN
    REWRITE_TAC[RING_OF_INT_EQ_0] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ZERO] THEN
    SIMP_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_SERIES_C_RATIO_CLEAR; INT_SERIES_C_LINEAR_COEFFWISE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `k:C ring`; `pr:B->C`; `t:X->bool`; `l:X->B`;
    `\i:X. ring_mul (powser_ring integer_ring (:1))
            ((c:X->(1->num)->int) i)
            (ring_product (powser_ring integer_ring (:1)) (t DELETE i)
               (e:X->(1->num)->int))`]
   VALUATION_REDUCED_RELATION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l':X->C` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INT_SERIES_C_RATIO_CLEAR; INT_SERIES_C_LINEAR_COEFFWISE] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Relations and independence.                                               *)
(* ------------------------------------------------------------------------- *)


(* ------------------------------------------------------------------------- *)
(* Polynomial relations and independence over a simple transcendental        *)
(* extension.                                                                *)
(* ------------------------------------------------------------------------- *)

let POLY_RELATION_COEFF_ZERO_OF_INDEPENDENT = prove
 (`!(k1:A ring) (f1:B ring) (h1:A->B) x1 (s:B->bool) N (c':B->num->A).
        field_extension (k1,f1) h1 /\ transcendental_over (k1,f1) h1 x1 /\
        FINITE s /\
        ring_independent
         (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1)),f1)
         I s /\
        (!y m. y IN s ==> c' y m IN ring_carrier k1) /\
        ring_sum f1 s
         (\y. ring_mul f1
               (ring_sum f1 (0..N)
                 (\m. ring_mul f1 (h1 (c' y m)) (ring_pow f1 x1 m))) y) =
        ring_0 f1
        ==> !y m. y IN s /\ m <= N ==> c' y m = ring_0 k1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")))))) THEN
  SUBGOAL_THEN
   `field (k1:A ring) /\ field (f1:B ring) /\
    ring_homomorphism(k1,f1) (h1:A->B) /\ x1 IN ring_carrier f1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "tr" MP_TAC THEN
    UNDISCH_TAC `field_extension (k1,f1) (h1:A->B)` THEN
    REWRITE_TAC[field_extension; transcendental_over] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subfield_generated f1
      ((x1:B) INSERT IMAGE (h1:A->B) (ring_carrier k1))) subring_of f1 /\
    field (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1))) /\
    ring_homomorphism
     (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1)),f1)
     (I:B->B) /\
    x1 IN ring_carrier
           (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1))) /\
    (!a. a IN ring_carrier k1
         ==> h1 a IN
             ring_carrier
              (subfield_generated f1
                (x1 INSERT IMAGE h1 (ring_carrier k1))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; SUBFIELD_SUBFIELD_GENERATED;
                 FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN
    (CONJ_TAC THENL
      [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
       DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  ABBREV_TAC
   `kk1 = subfield_generated f1
           ((x1:B) INSERT IMAGE (h1:A->B) (ring_carrier k1))` THEN
  MP_TAC(ISPECL [`I:B->B`; `kk1:B ring`; `f1:B ring`; `s:B->bool`]
    RING_INDEPENDENT_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ind" (fun th -> REWRITE_TAC[th; I_THM]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\y:B. ring_sum f1 (0..N)
           (\m. ring_mul f1 ((h1:A->B) (c' y m)) (ring_pow f1 x1 m))` o
   CONJUNCT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "rel" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (kk1:B ring) = ring_0 f1` SUBST1_TAC THENL
   [EXPAND_TAC "kk1" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zero") THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `m:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h1:A->B`; `k1:A ring`; `f1:B ring`; `(c':B->num->A) y`; `N:num`;
    `x1:B`] FFK_POLY_RELATION) THEN
  ASM_SIMP_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "tr" MP_TAC THEN
  REWRITE_TAC[transcendental_over; algebraic_over] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;


(* A common denominator for a finite family in a field of fractions.         *)

let FIELD_OF_FRACTIONS_COMMON_DENOMINATOR_FINITE = prove
 (`!(R:A ring) (K:B ring) (j:A->B) (s:X->bool) (c:X->B).
        integral_domain R /\ field_of_fractions (R,K) j /\ FINITE s /\
        (!x. x IN s ==> c x IN ring_carrier K)
        ==> ?b. b IN ring_carrier R /\ ~(b = ring_0 R) /\
                !x. x IN s
                    ==> ?a. a IN ring_carrier R /\
                            ring_mul K (j b) (c x) = j a`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (K ALL_TAC)) (LABEL_TAC "frac"))) THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier R /\ y IN ring_carrier R
           ==> (j:A->B)(ring_mul R x y) = ring_mul K (j x) (j y)) /\
    (!x. x IN ring_carrier R ==> (j:A->B) x IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hom" MP_TAC THEN
    REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `ring_1 R:A` THEN
    ASM_SIMP_TAC[RING_1; INTEGRAL_DOMAIN_NONTRIVIAL; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `c:X->B` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  USE_THEN "ih" (fun th -> MP_TAC(MATCH_MP th
   (ASSUME `!x:X. x IN s ==> (c:X->B) x IN ring_carrier K`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den")))) THEN
  USE_THEN "frac" (fun th -> MP_TAC(MATCH_MP th
   (ASSUME `(c:X->B) x0 IN ring_carrier K`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `b':A`
   STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_mul R b b':A` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_mul R b a':A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(j:A->B) a'`)) THEN
    MATCH_MP_TAC(prove
     (`!r (p:B) q z.
          p IN ring_carrier r /\ q IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_mul r p q) z = ring_mul r p (ring_mul r q z)`,
      REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[])) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    USE_THEN "den" (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `(x:X) IN s`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul R b' a:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(j:A->B) a`)) THEN
    MATCH_MP_TAC(prove
     (`!r (p:B) q z.
          p IN ring_carrier r /\ q IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_mul r p q) z = ring_mul r q (ring_mul r p z)`,
      REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[])) THEN
    ASM_SIMP_TAC[]]);;

(* More elements than the degree over k2(x2): a nontrivial polynomial        *)
(* relation among them.                                                      *)

let EXISTS_POLY_RELATION_OF_CARD_GT_DEGREE = prove
 (`!(k2:C ring) (f2:D ring) (h2:C->D) x2 (s:B->bool) (lf:B->D).
        field_extension (k2,f2) h2 /\ x2 IN ring_carrier f2 /\
        finite_extension
         (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),f2)
         I /\
        FINITE s /\ (!y. y IN s ==> lf y IN ring_carrier f2) /\
        (!y y'. y IN s /\ y' IN s /\ lf y = lf y' ==> y = y') /\
        extension_degree
         (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),f2) I
        < CARD s
        ==> ?N (c:B->num->C).
              (!y m. y IN s ==> c y m IN ring_carrier k2) /\
              (?y m. y IN s /\ m <= N /\ ~(c y m = ring_0 k2)) /\
              ring_sum f2 s
               (\y. ring_mul f2
                     (ring_sum f2 (0..N)
                       (\m. ring_mul f2 (h2 (c y m)) (ring_pow f2 x2 m)))
                     (lf y)) = ring_0 f2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `field (k2:C ring) /\ field (f2:D ring) /\
    ring_homomorphism(k2,f2) (h2:C->D)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k2,f2) (h2:C->D)` THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f2:D ring`; `(x2:D) INSERT IMAGE (h2:C->D) (ring_carrier k2)`]
   FIELD_OF_FRACTIONS_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integral_domain
     (subring_generated f2
       ((x2:D) INSERT IMAGE (h2:C->D) (ring_carrier k2))) /\
    field
     (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2))) /\
    ring_homomorphism
     (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),f2)
     (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN;
                 FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  ABBREV_TAC
   `kk2 = subfield_generated f2
           ((x2:D) INSERT IMAGE (h2:C->D) (ring_carrier k2))` THEN
  ABBREV_TAC
   `rr2 = subring_generated f2
           ((x2:D) INSERT IMAGE (h2:C->D) (ring_carrier k2))` THEN
  SUBGOAL_THEN
   `ring_0 (kk2:D ring) = ring_0 f2 /\ ring_mul kk2 = ring_mul f2 /\
    ring_0 (rr2:D ring) = ring_0 f2 /\ ring_mul rr2 = ring_mul f2 /\
    (!z:D. z IN ring_carrier kk2 ==> z IN ring_carrier f2) /\
    (!z:D. z IN ring_carrier rr2 ==> z IN ring_carrier f2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["kk2"; "rr2"] THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; CONJUNCT2 SUBRING_GENERATED;
                GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:D->D`; `kk2:D ring`; `f2:D ring`;
                 `IMAGE (lf:B->D) s`] RING_INDEPENDENT_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`I:D->D`; `kk2:D ring`; `f2:D ring`;
                 `IMAGE (lf:B->D) s`]
    RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
  USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "inj" (fun th -> ASM_SIMP_TAC[MATCH_MP CARD_IMAGE_INJ
   (CONJ th (ASSUME `FINITE (s:B->bool)`))]) THEN
  ASM_SIMP_TAC[ARITH_RULE `d < n ==> ~(n <= d)`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  USE_THEN "inj" (fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th]) THEN
  REWRITE_TAC[o_DEF; EXISTS_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:D->D` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "inkk"))
   (X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!y:B. y IN s ==> (cc:D->D) ((lf:B->D) y) IN ring_carrier f2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!z:D. z IN ring_carrier kk2 ==> z IN ring_carrier f2` THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "inkk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rr2:D ring`; `kk2:D ring`; `I:D->D`; `s:B->bool`;
                 `\y:B. (cc:D->D) ((lf:B->D) y)`]
    FIELD_OF_FRACTIONS_COMMON_DENOMINATOR_FINITE) THEN
  ASM_REWRITE_TAC[I_THM;
    MESON[] `(?a:D. P a /\ t = a) <=> P t`] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:D` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bmul")))) THEN
  SUBGOAL_THEN `(b:D) IN ring_carrier f2` ASSUME_TAC THENL
   [UNDISCH_TAC `!z:D. z IN ring_carrier rr2 ==> z IN ring_carrier f2` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h2:C->D`; `k2:C ring`; `f2:D ring`; `x2:D`]
    IMAGE_POLY_EXTEND_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "img" o SYM) THEN
  SUBGOAL_THEN
   `?p. !y:B. y IN s
              ==> p y IN ring_carrier(poly_ring (k2:C ring) (:1)) /\
                  poly_extend (k2,f2) (h2:C->D) (\v:1. x2) (p y) =
                  ring_mul f2 (b:D) ((cc:D->D) ((lf:B->D) y))`
  (X_CHOOSE_THEN `p:B->(1->num)->C` (LABEL_TAC "p")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "bmul" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(y:B) IN s`))) THEN
    USE_THEN "img" (fun th -> REWRITE_TAC[th; IN_IMAGE]) THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:B. poly_deg (k2:C ring) ((p:B->(1->num)->C) y)`;
                 `s:B->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `\(y:B) (m:num). coeff m ((p:B->(1->num)->C) y)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    USE_THEN "p" (fun th ->
      MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(y:B) IN s`)))) THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial];
    EXISTS_TAC `y0:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((p:B->(1->num)->C) y0 = poly_0 k2)` MP_TAC THENL
     [DISCH_TAC THEN
      REMOVE_THEN "p" (fun th ->
        MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(y0:B) IN s`)))) THEN
      ASM_SIMP_TAC[POLY_EXTEND_0] THEN
      GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `poly_deg (k2:C ring) ((p:B->(1->num)->C) y0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "p" (fun th ->
        MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(y0:B) IN s`)))) THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    TRANS_TAC EQ_TRANS
     `ring_sum f2 (s:B->bool)
       (\y. ring_mul f2 b
             (ring_mul f2 ((cc:D->D) ((lf:B->D) y)) (lf y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k2:C ring`; `f2:D ring`; `h2:C->D`; `\v:1. (x2:D)`;
                     `(p:B->(1->num)->C) y`; `N:num`]
        POLY_EXTEND_UNIVARIATE_LE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC];
      MP_TAC(ISPECL
       [`f2:D ring`;
        `\y:B. ring_mul f2 ((cc:D->D) ((lf:B->D) y)) (lf y)`;
        `b:D`; `s:B->bool`] RING_SUM_LMUL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
      USE_THEN "rel" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]]]);;


let RING_SPAN_IMAGE_MUL_SUBSET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a s.
        ring_homomorphism(k,l) h /\ a IN ring_carrier l /\
        s SUBSET ring_carrier l
        ==> ring_span (k,l) h (IMAGE (ring_mul l a) s) SUBSET
            IMAGE (ring_mul l a) (ring_span (k,l) h s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
    RING_SPAN_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 l:B` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SPAN_0];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_add l y z:B` THEN
    ASM_SIMP_TAC[RING_SPAN_ADD; RING_ADD_LDISTRIB];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_mul l ((h:A->B) c) y` THEN
    ASM_SIMP_TAC[RING_SPAN_MUL] THEN MATCH_MP_TAC(prove
     (`!r (a:B) b c.
          a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
          ==> ring_mul r b (ring_mul r a c) = ring_mul r a (ring_mul r b c)`,
      REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[])) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> c INTER IMAGE (f:B->B) s SUBSET IMAGE f t`) THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]]);;

let RING_INDEPENDENT_IMAGE_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a s.
        ring_homomorphism(k,l) h /\ field l /\ a IN ring_carrier l /\
        ~(a = ring_0 l) /\ ring_independent (k,l) h s
        ==> ring_independent (k,l) h (IMAGE (ring_mul l a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_independent; ring_dependent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
  DISCH_THEN(LABEL_TAC "ind") THEN
  SUBGOAL_THEN `IMAGE (ring_mul l (a:B)) s SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
            ring_mul l a x = ring_mul l a y ==> x = y`
  (LABEL_TAC "canc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `a:B`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `b:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_mul l (a:B)) s DELETE ring_mul l a b =
    IMAGE (ring_mul l a) (s DELETE b)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ b IN s
      ==> IMAGE (f:B->B) s DELETE f b = IMAGE f (s DELETE b)`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "canc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:B`; `s DELETE (b:B)`]
    RING_SPAN_IMAGE_MUL_SUBSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `ring_mul l (a:B) b`) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `b:B = y` SUBST_ALL_TAC THENL
   [USE_THEN "canc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]];
    REMOVE_THEN "ind" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(y:B) IN s`))) THEN
    ASM_REWRITE_TAC[]]);;

let RING_SPAN_OF_LARGE_INDEPENDENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s t.
        field k /\ ring_homomorphism(k,l) h /\ t SUBSET ring_carrier l /\
        FINITE t /\ ring_independent (k,l) h s /\
        s SUBSET ring_span (k,l) h t /\ CARD t <= CARD s
        ==> t SUBSET ring_span (k,l) h s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `b:B` THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l /\ b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INDEPENDENT_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~((b:B) IN s)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((b:B) IN ring_span (k,l) (h:A->B) s)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`; `t:B->bool`]
    RING_INDEPENDENT_LE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `(b:B) INSERT s`;
                 `t:B->bool`] RING_INDEPENDENT_LE_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INDEPENDENT_INSERT];
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT] THEN ASM_ARITH_TAC]);;

(* A field generated by a multiplicatively closed set whose independent      *)
(* subsets have at most d elements is finite of degree at most d.            *)

let FINITE_EXTENSION_OF_BOUNDED_INDEPENDENT_GENERATORS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) gs d.
        field_extension (k,l) h /\ gs SUBSET ring_carrier l /\
        ring_1 l IN gs /\
        (!x y. x IN gs /\ y IN gs ==> ring_mul l x y IN gs) /\
        ring_carrier l SUBSET
        ring_carrier
         (subfield_generated l (IMAGE h (ring_carrier k) UNION gs)) /\
        (!s. FINITE s /\ s SUBSET gs /\ ring_independent (k,l) h s
             ==> CARD s <= d)
        ==> finite_extension (k,l) h /\ extension_degree (k,l) h <= d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "bd")))))) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\
    ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fe" MP_TAC THEN REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\n. ?s:B->bool. FINITE s /\ s SUBSET gs /\
                    ring_independent (k,l) (h:A->B) s /\ CARD s = n`
   num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`0`; `{}:B->bool`] THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; RING_INDEPENDENT_EMPTY;
                  CARD_CLAUSES];
      EXISTS_TAC `d:num` THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
      UNDISCH_THEN `CARD(s:B->bool) = n` (SUBST1_TAC o SYM) THEN
      USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) (LABEL_TAC "max"))) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(gs:B->bool) SUBSET ring_span (k,l) (h:A->B) b`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(m:B) IN ring_carrier l /\ ~(m IN b)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((m:B) IN ring_span (k,l) (h:A->B) b)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_INC THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "max" (MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`] THEN
    EXISTS_TAC `(m:B) INSERT b` THEN
    ASM_SIMP_TAC[FINITE_INSERT; INSERT_SUBSET; CARD_CLAUSES;
                 RING_INDEPENDENT_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `gs:B->bool`]
    RING_SPAN_MUL_CLOSED_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "car")) THEN
  SUBGOAL_THEN `ring_span (k,l) (h:A->B) gs = ring_span (k,l) h b`
  (LABEL_TAC "eq") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET_RING_SPAN] THEN ASM SET_TAC[];
      MATCH_MP_TAC RING_SPAN_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_span (k,l) (h:A->B) b subring_of l` ASSUME_TAC THENL
   [USE_THEN "eq" (SUBST1_TAC o SYM) THEN USE_THEN "sub" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN ring_span (k,l) (h:A->B) b
          ==> ring_inv l a IN ring_span (k,l) h b`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `a:B = ring_0 l` THENL
     [ASM_REWRITE_TAC[RING_INV_0; RING_SPAN_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `IMAGE (ring_mul l (a:B)) b`; `b:B->bool`]
      RING_SPAN_OF_LARGE_INDEPENDENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_INDEPENDENT_IMAGE_MUL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
        DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_INC THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`ring_mul l (a:B)`; `b:B->bool`] CARD_IMAGE_INJ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`l:B ring`; `a:B`] THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM SET_TAC[]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_1 l IN IMAGE (ring_mul l (a:B)) (ring_span (k,l) (h:A->B) b)`
    MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!t:B->bool. x IN t /\ t SUBSET u ==> x IN u`) THEN
      EXISTS_TAC `ring_span (k,l) (h:A->B) (IMAGE (ring_mul l (a:B)) b)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!t:B->bool. x IN t /\ t SUBSET u ==> x IN u`) THEN
        EXISTS_TAC `ring_span (k,l) (h:A->B) b` THEN CONJ_TAC THENL
         [ASM SET_TAC[];
          REWRITE_TAC[SUBSET_RING_SPAN] THEN ASM SET_TAC[]];
        MATCH_MP_TAC RING_SPAN_IMAGE_MUL_SUBSET THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_inv l (a:B) = y` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_span (k,l) (h:A->B) b = ring_carrier l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
    USE_THEN "gen" (fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS) th)) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [USE_THEN "eq" (SUBST1_TAC o SYM) THEN
      USE_THEN "car" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(SET_RULE
       `!c. s SUBSET c /\ c INTER s SUBSET (t:B->bool) ==> s SUBSET t`) THEN
      EXISTS_TAC `ring_carrier (l:B ring)` THEN
      REWRITE_TAC[SUBRING_GENERATED_SUBSET_CARRIER] THEN
      ASM_REWRITE_TAC[UNION_SUBSET] THEN
      UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      SIMP_TAC[ring_homomorphism];
      MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[finite_extension] THEN
    USE_THEN "fe" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
      EXTENSION_DEGREE_EQ_CARD_BASIS) THEN
    ASM_REWRITE_TAC[ring_basis; ring_spanning] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_THEN `CARD(b:B->bool) = n` (SUBST1_TAC o SYM) THEN
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Independent sets downstairs are bounded by the degree upstairs when       *)
(* polynomial relations of the lifts come down.                              *)

let INDEPENDENT_CARD_LE_OF_RELATION_TRANSFER = prove
 (`!(k1:A ring) (f1:B ring) (h1:A->B) x1 (k2:C ring) (f2:D ring) (h2:C->D)
    x2 (s:B->bool) (lf:B->D).
        field_extension (k1,f1) h1 /\ transcendental_over (k1,f1) h1 x1 /\
        field_extension (k2,f2) h2 /\ x2 IN ring_carrier f2 /\
        finite_extension
         (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),f2)
         I /\
        FINITE s /\
        ring_independent
         (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1)),f1)
         I s /\
        (!y. y IN s ==> lf y IN ring_carrier f2) /\
        (!y y'. y IN s /\ y' IN s /\ lf y = lf y' ==> y = y') /\
        (!N (c:B->num->C).
            (!y m. y IN s ==> c y m IN ring_carrier k2) /\
            (?y m. y IN s /\ m <= N /\ ~(c y m = ring_0 k2)) /\
            ring_sum f2 s
             (\y. ring_mul f2
                   (ring_sum f2 (0..N)
                     (\m. ring_mul f2 (h2 (c y m)) (ring_pow f2 x2 m)))
                   (lf y)) = ring_0 f2
            ==> ?c':B->num->A.
                  (!y m. y IN s ==> c' y m IN ring_carrier k1) /\
                  (?y m. y IN s /\ m <= N /\ ~(c' y m = ring_0 k1)) /\
                  ring_sum f1 s
                   (\y. ring_mul f1
                         (ring_sum f1 (0..N)
                           (\m. ring_mul f1 (h1 (c' y m))
                                            (ring_pow f1 x1 m)))
                         y) = ring_0 f1)
        ==> CARD s <=
            extension_degree
             (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),
              f2) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "tr")))))))))) THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k2:C ring`; `f2:D ring`; `h2:C->D`; `x2:D`; `s:B->bool`;
                 `lf:B->D`] EXISTS_POLY_RELATION_OF_CARD_GT_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `c:B->num->C`
   (fun th -> REMOVE_THEN "tr" (fun tr -> MP_TAC(MATCH_MP tr th))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':B->num->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k1:A ring`; `f1:B ring`; `h1:A->B`; `x1:B`; `s:B->bool`;
                 `N:num`; `c':B->num->A`]
    POLY_RELATION_COEFF_ZERO_OF_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);;

(* The two together: a function field generated by a multiplicative set     *)
(* of liftable elements is finite over k1(x1), of degree at most the degree  *)
(* upstairs.                                                                 *)

let FINITE_EXTENSION_OF_RELATION_TRANSFER = prove
 (`!(k1:A ring) (f1:B ring) (h1:A->B) x1 (k2:C ring) (f2:D ring) (h2:C->D)
    x2 (gs:B->bool) (lf:B->D).
        field_extension (k1,f1) h1 /\ transcendental_over (k1,f1) h1 x1 /\
        field_extension (k2,f2) h2 /\ x2 IN ring_carrier f2 /\
        finite_extension
         (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),f2)
         I /\
        gs SUBSET ring_carrier f1 /\ ring_1 f1 IN gs /\
        (!x y. x IN gs /\ y IN gs ==> ring_mul f1 x y IN gs) /\
        ring_carrier f1 SUBSET
        ring_carrier
         (subfield_generated f1 (IMAGE h1 (ring_carrier k1) UNION gs)) /\
        (!y. y IN gs ==> lf y IN ring_carrier f2) /\
        (!y y'. y IN gs /\ y' IN gs /\ lf y = lf y' ==> y = y') /\
        (!s N (c:B->num->C).
            FINITE s /\ s SUBSET gs /\
            (!y m. y IN s ==> c y m IN ring_carrier k2) /\
            (?y m. y IN s /\ m <= N /\ ~(c y m = ring_0 k2)) /\
            ring_sum f2 s
             (\y. ring_mul f2
                   (ring_sum f2 (0..N)
                     (\m. ring_mul f2 (h2 (c y m)) (ring_pow f2 x2 m)))
                   (lf y)) = ring_0 f2
            ==> ?c':B->num->A.
                  (!y m. y IN s ==> c' y m IN ring_carrier k1) /\
                  (?y m. y IN s /\ m <= N /\ ~(c' y m = ring_0 k1)) /\
                  ring_sum f1 s
                   (\y. ring_mul f1
                         (ring_sum f1 (0..N)
                           (\m. ring_mul f1 (h1 (c' y m))
                                            (ring_pow f1 x1 m)))
                         y) = ring_0 f1)
        ==> finite_extension
             (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1)),
              f1) I /\
            extension_degree
             (subfield_generated f1 (x1 INSERT IMAGE h1 (ring_carrier k1)),
              f1) I <=
            extension_degree
             (subfield_generated f2 (x2 INSERT IMAGE h2 (ring_carrier k2)),
              f2) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "gen") (CONJUNCTS_THEN2 (LABEL_TAC "lf")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "tr")))))))))))) THEN
  SUBGOAL_THEN
   `field (f1:B ring) /\ ring_homomorphism(k1,f1) (h1:A->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k1,f1) (h1:A->B)` THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_EXTENSION_OF_BOUNDED_INDEPENDENT_GENERATORS THEN
  EXISTS_TAC `gs:B->bool` THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  CONJ_TAC THENL
   [USE_THEN "gen" (fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS) th)) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> s UNION u SUBSET t UNION (u:B->bool)`) THEN
    MATCH_MP_TAC(SET_RULE
     `!c v. s SUBSET c /\ s SUBSET v /\ c INTER v SUBSET (t:B->bool)
            ==> s SUBSET t`) THEN
    EXISTS_TAC `ring_carrier (f1:B ring)` THEN
    EXISTS_TAC `(x1:B) INSERT IMAGE (h1:A->B) (ring_carrier k1)` THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    UNDISCH_TAC `ring_homomorphism(k1,f1) (h1:A->B)` THEN
    SIMP_TAC[ring_homomorphism];
    X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k1:A ring`; `f1:B ring`; `h1:A->B`; `x1:B`; `k2:C ring`; `f2:D ring`;
      `h2:C->D`; `x2:D`; `s:B->bool`; `lf:B->D`]
     INDEPENDENT_CARD_LE_OF_RELATION_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "lf" MATCH_MP_TAC THEN ASM SET_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`N:num`; `c:B->num->C`] THEN STRIP_TAC THEN
      USE_THEN "tr" MATCH_MP_TAC THEN EXISTS_TAC `c:B->num->C` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `y:B` THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[]]]);;

(* The polynomial relations as sums over pairs.                              *)

let POLY_RELATION_SUM_PAIRS = prove
 (`!(k:A ring) (f:B ring) (h:A->B) x (s:Y->bool) N (c:Y->num->A) (z:Y->B).
        ring_homomorphism(k,f) h /\ x IN ring_carrier f /\ FINITE s /\
        (!y. y IN s ==> z y IN ring_carrier f) /\
        (!y m. y IN s ==> c y m IN ring_carrier k)
        ==> ring_sum f s
             (\y. ring_mul f
                   (ring_sum f (0..N)
                     (\m. ring_mul f (h (c y m)) (ring_pow f x m)))
                   (z y)) =
            ring_sum f (s CROSS (0..N))
             (\p. ring_mul f (h (c (FST p) (SND p)))
                    (ring_mul f (ring_pow f x (SND p)) (z (FST p))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier f`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,f) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (s:Y->bool)
     (\y. ring_sum f (0..N)
           (\m. ring_mul f ((h:A->B) (c y m))
                  (ring_mul f (ring_pow f x m) (z y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`f:B ring`;
      `\m. ring_mul f ((h:A->B) (c (y:Y) m)) (ring_pow f x m)`;
      `(z:Y->B) y`; `0..N`] RING_SUM_RMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `s:Y->bool`; `\y:Y. 0..N`;
    `\(y:Y) (m:num). ring_mul f ((h:A->B) (c y m))
                       (ring_mul f (ring_pow f x m) (z y))`]
   RING_SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let POLY_RELATION_OF_PAIRS = prove
 (`!(k:A ring) (f:B ring) (h:A->B) x (s:Y->bool) N (d:Y#num->A) (z:Y->B).
        ring_homomorphism(k,f) h /\ x IN ring_carrier f /\ FINITE s /\
        (!y. y IN s ==> z y IN ring_carrier f) /\
        (!p. p IN s CROSS (0..N) ==> d p IN ring_carrier k) /\
        (?p. p IN s CROSS (0..N) /\ ~(d p = ring_0 k)) /\
        ring_sum f (s CROSS (0..N))
         (\p. ring_mul f (h (d p))
                (ring_mul f (ring_pow f x (SND p)) (z (FST p)))) =
        ring_0 f
        ==> ?c. (!y m. y IN s ==> c y m IN ring_carrier k) /\
                (?y m. y IN s /\ m <= N /\ ~(c y m = ring_0 k)) /\
                ring_sum f s
                 (\y. ring_mul f
                       (ring_sum f (0..N)
                         (\m. ring_mul f (h (c y m)) (ring_pow f x m)))
                       (z y)) = ring_0 f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "din") (CONJUNCTS_THEN2 MP_TAC
     (LABEL_TAC "rel"))))))) THEN
  REWRITE_TAC[EXISTS_IN_CROSS; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:Y` (X_CHOOSE_THEN `m0:num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `\(y:Y) (m:num). if m <= N then (d:Y#num->A) (y,m) else ring_0 k` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
    USE_THEN "din" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_CROSS; IN_NUMSEG; LE_0];
    MAP_EVERY EXISTS_TAC [`y0:Y`; `m0:num`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `f:B ring`; `h:A->B`; `x:B`; `s:Y->bool`; `N:num`;
      `\(y:Y) (m:num). if m <= N then (d:Y#num->A) (y,m) else ring_0 k`;
      `z:Y->B`] POLY_RELATION_SUM_PAIRS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0] THEN USE_THEN "din" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_CROSS; IN_NUMSEG; LE_0];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0] THEN
    SIMP_TAC[]]);;

the_interface := mg_ffk_red_saved_interface;;
