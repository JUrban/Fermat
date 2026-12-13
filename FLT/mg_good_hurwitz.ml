(* ========================================================================= *)
(* Hurwitz counts for a function x on a curve over an algebraically closed   *)
(* field, in terms of the places over two finite values a, b and over        *)
(* infinity, and the count for j on the q-expansion function field of a      *)
(* group between Gamma_1(M) and SL2(Z) over the algebraic closure of Q.      *)
(*                                                                           *)
(* With d =                                                                  *)
(* [l : k(x)], g the genus, and za, zb, p the sets of the zeros of x - a, of *)
(* x - b and of the poles of x,                                              *)
(*                                                                           *)
(*   CURVE_ZEROS_SUB_ONE_SUM, CURVE_POLES_SUB_ONE_SUM   the orders minus one *)
(*       over a fibre sum to d minus the number of its places;               *)
(*   CURVE_HURWITZ_TWO_VALUES_POLES_LE   d + 2 <= 2 g + |za| + |zb| + |p|    *)
(*       when l is separable over k(x) (CURVE_SUM_ORD_SUB_ONE_LE);           *)
(*   CURVE_HURWITZ_TWO_VALUES_POLES_EQ   2 g + |za| + |zb| + |p| = d + 2 in  *)
(*       characteristic 0 when x - c has order at most 1 at every place for  *)
(*       every constant c other than a, b (CURVE_HURWITZ_ORD_SUM_CHAR_0).    *)
(*                                                                           *)
(* The main statement: over an algebraically closed field algebraic over Q,  *)
(* the genus of the function field of G and the numbers of its places over   *)
(* j = 0, 1728 and infinity satisfy 2 g + n_inf + n_0 + n_1728 <= d + 2      *)
(* (with equality: TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_LBC_QEXP_FIELD), since   *)
(* j - c has order at most 1 for the other constants c                       *)
(* (ORD_J_LE_THREE_TWO_ONE_LBC_QEXP_FIELD).                                  *)
(* ========================================================================= *)

let mg_good_hurwitz_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_ram.ml";;
type_invention_error := true;;

let mg_good_hurwitz_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The orders minus one over the zeros of x - a, and over the poles of x,    *)
(* sum to the degree minus the number of places.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_ZEROS_SUB_ONE_SUM = prove
 (`!k l (h:A->B) x a s.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k /\
        (!w. w IN s <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h a)))
        ==> FINITE s /\
            isum s (\w. curve_ord l w (ring_sub l x (h a)) - &1) =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I) -
            &(CARD s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `s:(B->bool)->bool = t` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_SUB; ISUM_CONST] THEN INT_ARITH_TAC);;

let CURVE_POLES_SUB_ONE_SUM = prove
 (`!k l (h:A->B) x s.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!w. w IN s <=> curve_place (k,l) h w /\ curve_ord l w x < &0)
        ==> FINITE s /\
            isum s (\w. --(curve_ord l w x) - &1) =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I) -
            &(CARD s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLES_SUM_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `s:(B->bool)->bool = t` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_SUB; ISUM_CONST] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three fibres over two distinct values a, b and over infinity: finite, *)
(* pairwise disjoint, with their sums. (The first step: two constants a, b   *)
(* with x - a and x - b of positive order at one place are equal.)           *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_VALUES_POLES_FIBRES = prove
 (`!k l (h:A->B) x a b za zb p.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
        (!w. w IN za <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h a))) /\
        (!w. w IN zb <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h b))) /\
        (!w. w IN p <=> curve_place (k,l) h w /\ curve_ord l w x < &0)
        ==> FINITE za /\ FINITE zb /\ FINITE p /\
            DISJOINT za zb /\ DISJOINT za p /\ DISJOINT zb p /\
            isum za (\w. curve_ord l w (ring_sub l x (h a)) - &1) =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I) -
            &(CARD za) /\
            isum zb (\w. curve_ord l w (ring_sub l x (h b)) - &1) =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I) -
            &(CARD zb) /\
            isum p (\w. --(curve_ord l w x) - &1) =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I) -
            &(CARD p)`,
  let lemma = prove
   (`!k l (h:A->B) w y a b.
       field_extension (k,l) h /\ curve_place (k,l) h w /\
       y IN ring_carrier l /\ a IN ring_carrier k /\ b IN ring_carrier k /\
       &0 < curve_ord l w (ring_sub l y (h a)) /\
       &0 < curve_ord l w (ring_sub l y (h b))
       ==> a = b`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    ASM_CASES_TAC `a:A = b` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(ring_sub l (y:B) (h(a:A)) = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `&0 < curve_ord l w (ring_sub l (y:B) (h(a:A)))` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub l (h(a:A)) (h b):B = ring_0 l)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l w (ring_sub l (h(a:A)) (h b):B) = &0`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_sub l (h(a:A)) (h b):B = h(ring_sub k a b)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `ring_sub k a b:A`] CURVE_ORD_CONST) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_sub l (h(a:A)) (h b):B`; `ring_sub l (y:B) (h(a:A))`]
      CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN
     `ring_add l (ring_sub l (h(a:A)) (h b)) (ring_sub l y (h a)):B =
      ring_sub l y (h b)` SUBST1_TAC THENL
     [UNDISCH_TAC `(h:A->B) a IN ring_carrier l` THEN
      UNDISCH_TAC `(h:A->B) b IN ring_carrier l` THEN
      UNDISCH_TAC `(y:B) IN ring_carrier l` THEN RING_TAC;
      DISCH_TAC THEN
      UNDISCH_TAC `&0 < curve_ord l w (ring_sub l (y:B) (h(b:A)))` THEN
      ASM_REWRITE_TAC[INT_LT_REFL]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
                 `za:(B->bool)->bool`] CURVE_ZEROS_SUB_ONE_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:A`;
                 `zb:(B->bool)->bool`] CURVE_ZEROS_SUB_ONE_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `p:(B->bool)->bool`] CURVE_POLES_SUB_ONE_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `a:A`; `b:A`] lemma) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `a:A`] CURVE_ORD_NONNEG_OF_SUB_CONST) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    UNDISCH_TAC `curve_ord l w (x:B) < &0` THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `b:A`] CURVE_ORD_NONNEG_OF_SUB_CONST) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    UNDISCH_TAC `curve_ord l w (x:B) < &0` THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hurwitz's lower bound for the genus: if l is separable over k(x), then    *)
(* d + 2 <= 2 g + |za| + |zb| + |p| for the fibres of x over two distinct    *)
(* values and over infinity (every place of a fibre counts for its order     *)
(* minus one at least).                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_HURWITZ_TWO_VALUES_POLES_LE = prove
 (`!k l (h:A->B) x a b za zb p.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
        (!w. w IN za <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h a))) /\
        (!w. w IN zb <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h b))) /\
        (!w. w IN p <=> curve_place (k,l) h w /\ curve_ord l w x < &0)
        ==> FINITE za /\ FINITE zb /\ FINITE p /\
            extension_degree
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I +
            2 <=
            2 * curve_genus (k,l) h + CARD za + CARD zb + CARD p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `b:A`;
    `za:(B->bool)->bool`; `zb:(B->bool)->bool`; `p:(B->bool)->bool`]
   CURVE_TWO_VALUES_POLES_FIBRES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `za UNION zb:(B->bool)->bool`;
    `\w:B->bool. if w IN za then (a:A) else b`; `p:(B->bool)->bool`]
   CURVE_SUM_ORD_SUB_ONE_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) a))` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
  ASM_SIMP_TAC[ISUM_UNION] THEN
  SUBGOAL_THEN
   `isum za (\w. curve_ord l w
                  (ring_sub l x ((h:A->B) (if w IN za then a else b))) -
                 &1) =
    isum za (\w. curve_ord l w (ring_sub l x (h a)) - &1) /\
    isum zb (\w. curve_ord l w
                  (ring_sub l x ((h:A->B) (if w IN za then a else b))) -
                 &1) =
    isum zb (\w. curve_ord l w (ring_sub l x (h b)) - &1)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~((w:B->bool) IN za)` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `DISJOINT (za:(B->bool)->bool) zb` THEN
      UNDISCH_TAC `(w:B->bool) IN zb` THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hurwitz's formula in characteristic 0 for a function x that is            *)
(* unramified outside two values a, b and infinity:                          *)
(* 2 g + |za| + |zb| + |p| = d + 2.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_HURWITZ_TWO_VALUES_POLES_EQ = prove
 (`!k l (h:A->B) x a b za zb p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
        (!c w. c IN ring_carrier k /\ ~(c = a) /\ ~(c = b) /\
               curve_place (k,l) h w
               ==> curve_ord l w (ring_sub l x (h c)) <= &1) /\
        (!w. w IN za <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h a))) /\
        (!w. w IN zb <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h b))) /\
        (!w. w IN p <=> curve_place (k,l) h w /\ curve_ord l w x < &0)
        ==> FINITE za /\ FINITE zb /\ FINITE p /\
            2 * curve_genus (k,l) h + CARD za + CARD zb + CARD p =
            extension_degree
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I +
            2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "unr" o check (fun th ->
    length(fst(strip_forall(concl th))) = 2)) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_TOWER_SEPARABLE_CHAR_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `b:A`;
    `za:(B->bool)->bool`; `zb:(B->bool)->bool`; `p:(B->bool)->bool`]
   CURVE_TWO_VALUES_POLES_FIBRES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> (x IN w <=> &0 <= curve_ord l w x) /\
            (x IN w
             ==> &0 < curve_ord l w
                       (ring_sub l x (h(curve_eval (k,l) h w x)))) /\
            (~(x IN w)
             ==> curve_ord l w (ring_sub l x (h(curve_eval (k,l) h w x))) =
                 curve_ord l w x)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
      CURVE_ORD_DX_LOCAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c w. c IN ring_carrier k /\ curve_place (k,l) (h:A->B) w /\
          &0 < curve_ord l w (ring_sub l x (h c))
          ==> abs(curve_ord l w
                   (ring_sub l x (h(curve_eval (k,l) h w x)))) - &1 =
              curve_ord l w (ring_sub l x (h c)) - &1`
  (LABEL_TAC "val") THENL
   [MAP_EVERY X_GEN_TAC [`c:A`; `w:B->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= curve_ord l w (x:B)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                           `x:B`; `c:A`] CURVE_ORD_NONNEG_OF_SUB_CONST) THEN
      ASM_SIMP_TAC[INT_LT_IMP_LE];
      ALL_TAC] THEN
    USE_THEN "loc" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    FIRST_X_ASSUM(fun th -> ASSUME_TAC(MP th (ASSUME `(x:B) IN w`))) THEN
    ABBREV_TAC `e = curve_eval (k,l) (h:A->B) w x` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `c:A = e` THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) e))` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c:A`; `e:A`;
      `{u:B->bool | curve_place (k,l) (h:A->B) u /\
                    &0 < curve_ord l u (ring_sub l x (h c))}`;
      `{u:B->bool | curve_place (k,l) (h:A->B) u /\
                    &0 < curve_ord l u (ring_sub l x (h e))}`;
      `p:(B->bool)->bool`] CURVE_TWO_VALUES_POLES_FIBRES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum za (\w. abs(curve_ord l w
                      (ring_sub l x (h(curve_eval (k,l) (h:A->B) w x)))) -
                 &1) =
    &(extension_degree
       (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) -
    &(CARD za) /\
    isum zb (\w. abs(curve_ord l w
                      (ring_sub l x (h(curve_eval (k,l) (h:A->B) w x)))) -
                 &1) =
    &(extension_degree
       (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) -
    &(CARD zb) /\
    isum p (\w. abs(curve_ord l w
                     (ring_sub l x (h(curve_eval (k,l) (h:A->B) w x)))) -
                &1) =
    &(extension_degree
       (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) -
    &(CARD p)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `isum za (\w. curve_ord l w (ring_sub l x ((h:A->B) a)) - &1)`;
      TRANS_TAC EQ_TRANS
       `isum zb (\w. curve_ord l w (ring_sub l x ((h:A->B) b)) - &1)`;
      TRANS_TAC EQ_TRANS `isum p (\w. --(curve_ord l w (x:B)) - &1)`] THEN
    (CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]) THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "loc" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
      SUBGOAL_THEN
       `curve_ord l w (ring_sub l x ((h:A->B) (curve_eval (k,l) h w x))) =
        curve_ord l w x`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `curve_ord l w (x:B) < &0` THEN INT_ARITH_TAC;
        UNDISCH_TAC `curve_ord l w (x:B) < &0` THEN INT_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum {w | curve_place (k,l) (h:A->B) w}
      (\w. abs(curve_ord l w (ring_sub l x (h(curve_eval (k,l) h w x)))) -
           &1) =
    isum ((za UNION zb) UNION p)
      (\w. abs(curve_ord l w (ring_sub l x (h(curve_eval (k,l) h w x)))) -
           &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `w:B->bool` THENL
     [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= curve_ord l w (x:B)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((w:B->bool) IN p)` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "loc" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    FIRST_X_ASSUM(fun th -> ASSUME_TAC(MP th (ASSUME `(x:B) IN w`))) THEN
    ABBREV_TAC `e = curve_eval (k,l) (h:A->B) w x` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~(e:A = a) /\ ~(e = b)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
       [UNDISCH_TAC `~((w:B->bool) IN za)`;
        UNDISCH_TAC `~((w:B->bool) IN zb)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "unr" (MP_TAC o SPECL [`e:A`; `w:B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) e))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_HURWITZ_ORD_SUM_CHAR_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_UNION; FINITE_UNION; DISJOINT_UNION] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count for j over an algebraically closed field algebraic over Q, for  *)
(* a group G that contains Gamma_1(M): the genus and the numbers of places   *)
(* over infinity, 0 and 1728.                                                *)
(* ------------------------------------------------------------------------- *)

let TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_LBC_QEXP_FIELD = prove
 (`!(k:B ring) (h:real->B) M G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G /\
     modular_jq k IN
     ring_carrier(laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G))
     ==> FINITE {w | curve_place
                      (k,laurent_base_change (rational_field,k) h
                           (qexp_function_field_c rational_field G))
                      (laurent_const k) w /\
                     curve_ord
                      (laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G)) w
                      (modular_jq k) < &0} /\
         FINITE {w | curve_place
                      (k,laurent_base_change (rational_field,k) h
                           (qexp_function_field_c rational_field G))
                      (laurent_const k) w /\
                     &0 < curve_ord
                           (laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G)) w
                           (modular_jq k)} /\
         FINITE {w | curve_place
                      (k,laurent_base_change (rational_field,k) h
                           (qexp_function_field_c rational_field G))
                      (laurent_const k) w /\
                     &0 < curve_ord
                           (laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G)) w
                           (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728))} /\
         2 * curve_genus
              (k,laurent_base_change (rational_field,k) h
                   (qexp_function_field_c rational_field G))
              (laurent_const k) +
         CARD {w | curve_place
                    (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                    (laurent_const k) w /\
                   curve_ord
                    (laurent_base_change (rational_field,k) h
                       (qexp_function_field_c rational_field G)) w
                    (modular_jq k) < &0} +
         CARD {w | curve_place
                    (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                    (laurent_const k) w /\
                   &0 < curve_ord
                         (laurent_base_change (rational_field,k) h
                            (qexp_function_field_c rational_field G)) w
                         (modular_jq k)} +
         CARD {w | curve_place
                    (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                    (laurent_const k) w /\
                   &0 < curve_ord
                         (laurent_base_change (rational_field,k) h
                            (qexp_function_field_c rational_field G)) w
                         (ring_sub (laurent_field k) (modular_jq k)
                            (ring_of_num (laurent_field k) 1728))} =
         extension_degree
          (subfield_generated
             (laurent_base_change (rational_field,k) h
                (qexp_function_field_c rational_field G))
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G)) I +
         2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k) (h:real->B)
      (qexp_function_field_c rational_field G) =
    qexp_function_field_c k G`
  (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THENL
   [MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:B ring) 1728 = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0;
                    NUMBER_RULE `0 divides n <=> n = 0`] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c w. c IN ring_carrier k /\ ~(c = ring_0 k) /\
          ~(c = ring_of_num k 1728) /\
          curve_place (k:B ring,qexp_function_field_c k G) (laurent_const k) w
          ==> curve_ord (qexp_function_field_c k G) w
               (ring_sub (qexp_function_field_c k G) (modular_jq k)
                         (laurent_const k c)) <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FIELD_RING_SUB] THEN
    MP_TAC(ISPECL
     [`M:num`; `G:mat2->bool`; `k:B ring`; `h:real->B`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     ORD_J_LE_THREE_TWO_ONE_LBC_QEXP_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:B` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `ring_0 (k:B ring)`; `ring_of_num (k:B ring) 1728`;
    `{w | curve_place (k:B ring,qexp_function_field_c k G)
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k G) w (modular_jq k)}`;
    `{w | curve_place (k:B ring,qexp_function_field_c k G)
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k G) w
                 (ring_sub (laurent_field k) (modular_jq k)
                    (ring_of_num (laurent_field k) 1728))}`;
    `{w | curve_place (k:B ring,qexp_function_field_c k G)
                      (laurent_const k) w /\
          curve_ord (qexp_function_field_c k G) w (modular_jq k) < &0}`]
   CURVE_HURWITZ_TWO_VALUES_POLES_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_OF_NUM; IN_ELIM_THM; QEXP_FIELD_JQ_SUB];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE
   `!g p a b d. 2 * g + a + b + p = d + 2 ==> 2 * g + p + a + b = d + 2`) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let TWO_MUL_GENUS_ADD_CARD_FIBRES_LE_FINRANK_ADD_TWO_OF_GAMMA1_LE = prove
 (`!(k:B ring) (h:real->B) M G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G
     ==> let fb = laurent_base_change (rational_field,k) h
                   (qexp_function_field_c rational_field G)
         and jq = modular_jq k in
         let j1 = ring_sub (laurent_field k) jq
                    (ring_of_num (laurent_field k) 1728) in
         jq IN ring_carrier fb
         ==> FINITE {w | curve_place (k,fb) (laurent_const k) w /\
                         curve_ord fb w jq < &0} /\
             FINITE {w | curve_place (k,fb) (laurent_const k) w /\
                         &0 < curve_ord fb w jq} /\
             FINITE {w | curve_place (k,fb) (laurent_const k) w /\
                         &0 < curve_ord fb w j1} /\
             2 * curve_genus (k,fb) (laurent_const k) +
             CARD {w | curve_place (k,fb) (laurent_const k) w /\
                       curve_ord fb w jq < &0} +
             CARD {w | curve_place (k,fb) (laurent_const k) w /\
                       &0 < curve_ord fb w jq} +
             CARD {w | curve_place (k,fb) (laurent_const k) w /\
                       &0 < curve_ord fb w j1} <=
             extension_degree
              (subfield_generated fb
                 (jq INSERT IMAGE (laurent_const k) (ring_carrier k)),fb) I +
             2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `G:mat2->bool`]
    TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_LBC_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

the_interface := mg_good_hurwitz_saved_interface;;
type_invention_error := mg_good_hurwitz_saved_tie;;
