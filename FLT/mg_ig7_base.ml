(* ========================================================================= *)
(* Radical extensions of function fields and fibres of a function: general   *)
(* lemmas for the genus of the Igusa curve.                                  *)
(*                                                                           *)
(* KUMMER_RADICAL_SPLITTING_EXTENSION: over a field l that contains an       *)
(* algebraically closed field k with n not 0 in k, the field l(a) generated  *)
(* by an n-th root a of an element f <> 0 of l is a splitting field of       *)
(* X^n - f (the roots are the products of a with the n-th roots of unity of  *)
(* k).                                                                       *)
(* CURVE_GENUS_RADICAL_LOWER_BOUND: the lower bound for the genus of l(a)    *)
(* when [l(a) : l] = n and the order of a^n at the places of a finite set s  *)
(* is prime to n: n (2 g - 2) + #s (n - 1) <= 2 g' - 2.                      *)
(* CURVE_FIBRE_EQ_ZEROS, CURVE_FIBRES_FINITE_CARD: the places where a        *)
(* function x takes the value b are the zeros of x - b; the places where x   *)
(* takes a value in a finite set t are finite in number, and their number    *)
(* is the sum over t of the numbers of zeros.                                *)
(* IGUSA_HALF_ARITH, IGUSA_GENUS_LE_ARITH, INT_GCD_ONE_SUB_MUL,              *)
(* PRIME_TWO_THREE_OR_GE_FIVE, RING_OF_NUM_PRED_CHAR_NONZERO: arithmetic.    *)
(*                                                                           *)
(* No statement here rests on a hypothesis. The texts are read under         *)
(* prioritize_num with type_invention_error on; the interface is restored    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let mg_ig7_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvekummergenus.ml";;
type_invention_error := false;;
needs "FLT/curvezeros.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := mg_ig7_base_saved_tie;;

let mg_ig7_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A radical generator gives a splitting field.                              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RADICAL_SPLITTING_EXTENSION = prove
 (`!k l om (h:A->B) (j:B->C) n f a.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (l,om) j /\
        ~(ring_of_num k n = ring_0 k) /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        a IN ring_carrier om /\ ring_pow om a n = j f
        ==> splitting_extension
             (l,subfield_generated om (a INSERT IMAGE j (ring_carrier l))) j
             (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k n = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\ field (om:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,om) (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) f IN ring_carrier om` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = ring_0 (om:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow om a n = (j:B->C) f` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; field_extension];
    ALL_TAC] THEN
  ABBREV_TAC
   `ll = subfield_generated om (a INSERT IMAGE (j:B->C) (ring_carrier l))` THEN
  SUBGOAL_THEN `field_extension (l,ll) (j:B->C)` ASSUME_TAC THENL
   [EXPAND_TAC "ll" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (ll:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,ll) (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,ll) ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (ll:C ring) = ring_pow om /\ ring_mul ll = ring_mul om /\
    ring_0 ll = ring_0 om /\ ring_1 ll = ring_1 om /\
    ring_sub ll = ring_sub om`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ll" THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; FUN_EQ_THM; ring_sub;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN ring_carrier ll ==> y IN ring_carrier om`
  ASSUME_TAC THENL
   [EXPAND_TAC "ll" THEN
    REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:C) IN ring_carrier ll` ASSUME_TAC THENL
   [EXPAND_TAC "ll" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier ll
        ==> poly_eval ll
             ((j:B->C) o poly_sub l (poly_pow l (poly_var l one) n)
                                    (poly_const l f)) y =
            ring_sub om (ring_pow om y n) (j f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `ll:C ring`; `n:num`; `f:B`; `y:C`]
      POLY_EVAL_VAR_POW_SUB_CONST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `f:B`] POLY_VAR_POW_SUB_CONST) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  ABBREV_TAC
   `p = poly_sub l (poly_pow l (poly_var l one) n) (poly_const l (f:B))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ll:C ring`; `(j:B->C) o (h:A->B)`; `n:num`]
    ALGEBRAICALLY_CLOSED_ROOTS_OF_UNITY_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `uu = {y:C | y IN ring_carrier ll /\ ring_pow om y n = ring_1 om}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `ll:C ring`; `p:(1->num)->B`;
                 `IMAGE (\u:C. ring_mul om a u) uu`]
    POLY_SPLITS_OVER_DISTINCT_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`ll:C ring`; `a:C`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN EXPAND_TAC "uu" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `u:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul om (a:C) u IN ring_carrier ll` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_RID; RING_SUB_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[splitting_extension] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
  ABBREV_TAC
   `tt = ring_carrier(subfield_generated ll
           (IMAGE (j:B->C) (ring_carrier l) UNION
            IMAGE (\u:C. ring_mul om a u) uu))` THEN
  SUBGOAL_THEN `(tt:C->bool) subfield_of om` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ll:C ring`;
      `IMAGE (j:B->C) (ring_carrier l) UNION
       IMAGE (\u:C. ring_mul om a u) uu`] SUBFIELD_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ll" THEN
    REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "ll" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ll:C ring`;
      `IMAGE (j:B->C) (ring_carrier l) UNION
       IMAGE (\u:C. ring_mul om a u) uu`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:C->bool) SUBSET t ==> t SUBSET u ==> s SUBSET u`) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_UNION] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_1 (om:C ring)` THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
    EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM; RING_POW_ONE] THEN
    ASM_SMT_TAC[RING_1];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISJ1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The lower bound for the genus of a radical extension l(a) of degree n     *)
(* inside a field om, with the places of a finite set s where the order of   *)
(* a^n is prime to n.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENUS_RADICAL_LOWER_BOUND = prove
 (`!k l om (h:A->B) x n a s.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (l,om) I /\
        x IN ring_carrier l /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(ring_of_num k n = ring_0 k) /\
        a IN ring_carrier om /\ ~(a = ring_0 om) /\
        ring_pow om a n IN ring_carrier l /\
        extension_degree
         (l,subfield_generated om (a INSERT ring_carrier l)) I = n /\
        FINITE s /\
        (!v. v IN s
             ==> curve_place (k,l) h v /\
                 gcd(&n,curve_ord l v (ring_pow om a n)) = &1)
        ==> (&n:int) * (&2 * (&(curve_genus (k,l) h) - &1)) +
            &(CARD s) * (&n - &1) <=
            &2 * (&(curve_genus
                     (k,subfield_generated om (a INSERT ring_carrier l)) h) -
                  &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (om:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (l:B ring) = ring_0 om` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `om:B ring`; `I:B->B`]
      RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `f:B = ring_pow om a n` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `om:B ring`; `h:A->B`; `I:B->B`;
                 `n:num`; `f:B`; `a:B`]
    KUMMER_RADICAL_SPLITTING_EXTENSION) THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN ANTS_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[FIELD_POW_EQ_0]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `subfield_generated om (a INSERT ring_carrier (l:B ring))`;
    `h:A->B`; `I:B->B`; `x:B`; `n:num`; `f:B`; `s:(B->bool)->bool`]
   CURVE_GENUS_KUMMER_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:A->B`; `I:B->B`; `k:A ring`; `l:B ring`;
        `subfield_generated om (a INSERT ring_carrier (l:B ring))`]
       FIELD_EXTENSION_TRANS) THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[splitting_extension];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum s (\v:B->bool. (&n:int) - gcd(&n,curve_ord l v (f:B))) =
    &(CARD s) * (&n - &1)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `isum (s:(B->bool)->bool) (\v. (&n:int) - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[ISUM_CONST]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The places where x takes the value b are the zeros of x - b; the          *)
(* places where x takes a value in a finite set.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_FIBRE_EQ_ZEROS = prove
 (`!k l (h:A->B) x b.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN ring_carrier k
        ==> (!w. curve_place (k,l) h w /\ x IN w /\
                 curve_eval (k,l) h w x = b <=>
                 curve_place (k,l) h w /\
                 &0 < curve_ord l w (ring_sub l x (h b))) /\
            FINITE {w | curve_place (k,l) h w /\
                        &0 < curve_ord l w (ring_sub l x (h b))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_EVAL_EQ_CONST THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[TRANSCENDENTAL_OVER_NE_IMAGE]];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:A`]
      CURVE_ZEROS_SUM_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `{w | curve_place (k,l) (h:A->B) w /\
           &0 < curve_ord l w (ring_sub l x (h b))} = s`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]; ASM_REWRITE_TAC[]]]);;

let CURVE_FIBRES_FINITE_CARD = prove
 (`!k l (h:A->B) x t.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        FINITE t /\ t SUBSET ring_carrier k
        ==> FINITE {w | curve_place (k,l) h w /\ x IN w /\
                        curve_eval (k,l) h w x IN t} /\
            CARD {w | curve_place (k,l) h w /\ x IN w /\
                      curve_eval (k,l) h w x IN t} =
            nsum t (\b. CARD {w | curve_place (k,l) h w /\
                                  &0 < curve_ord l w (ring_sub l x (h b))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b IN t
        ==> (!w. curve_place (k,l) (h:A->B) w /\ x IN w /\
                 curve_eval (k,l) h w x = b <=>
                 curve_place (k,l) h w /\
                 &0 < curve_ord l w (ring_sub l x (h b))) /\
            FINITE {w | curve_place (k,l) h w /\
                        &0 < curve_ord l w (ring_sub l x (h b))}`
  (LABEL_TAC "p1") THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_FIBRE_EQ_ZEROS THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | curve_place (k,l) (h:A->B) w /\ x IN w /\
         curve_eval (k,l) h w x IN t} =
    UNIONS (IMAGE (\b. {w | curve_place (k,l) h w /\
                            &0 < curve_ord l w (ring_sub l x (h b))}) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    MP_TAC(ISPECL
     [`\b. {w | curve_place (k,l) (h:A->B) w /\
                &0 < curve_ord l w (ring_sub l x (h b))}`;
      `t:A->bool`] CARD_UNIONS_IMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic. A number that is 1 modulo n is prime to n; the inequality of  *)
(* the genera from the three inequalities (with gx, gd, gi, gn the genera,   *)
(* s the number of supersingular places); the half of the genus formula      *)
(* from the genus formulas of the levels, the count and the Hurwitz bound.   *)
(* ------------------------------------------------------------------------- *)

let INT_GCD_ONE_SUB_MUL = prove
 (`!n t:int. gcd(n,&1 - n * t) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_COPRIME_GCD] THEN
  CONV_TAC INTEGER_RULE);;

let IGUSA_HALF_ARITH = prove
 (`!gx gd gi gn s q.
        2 <= q /\ gx + (q - 1) <= (q - 1) * gd + 1 /\
        (3 <= q ==> gx + 1 <= 2 * gi + s) /\
        (q - 1) * 2 * gn + s * (q - 2) + 2 <= 2 * gi + 2 * (q - 1)
        ==> gx + 2 * gn <= gd + 2 * gi`,
  let lemma = prove
   (`!m a b. (m + 1) * a <= (m + 1) * b ==> a <= b`,
    REWRITE_TAC[LE_MULT_LCANCEL; ADD_EQ_0; ARITH_EQ]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `(2 + m) - 1 = m + 1 /\ (2 + m) - 2 = m`] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC lemma THEN EXISTS_TAC `m:num` THEN
  SUBGOAL_THEN `m * (gx + 1) <= m * (2 * gi + s)` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN ARITH_TAC);;

let IGUSA_GENUS_LE_ARITH = prove
 (`!q gx gn gi s im cm inn cn.
        2 <= q /\
        12 * gx + 6 * cm = im + 12 /\ im = (q EXP 2 - 1) * inn /\
        cm = 2 * (q - 1) * cn /\ 12 * gn + 6 * cn = inn + 12 /\
        (q - 1) * inn <= 12 * s /\
        (q - 1) * 2 * gn + s * (q - 2) + 2 <= 2 * gi + 2 * (q - 1)
        ==> gx + 1 <= 2 * gi + s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `(2 + m) - 1 = m + 1 /\ (2 + m) - 2 = m`] THEN
  SUBGOAL_THEN `(2 + m) EXP 2 - 1 = (m + 1) * (m + 3)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_2; ADD_SUB;
                ARITH_RULE `(2 + m) * (2 + m) = (m + 1) * (m + 3) + 1`];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`m + 1`; `(m + 1) * inn`; `12 * s`] LE_MULT_LCANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(AP_TERM `( * ) (m + 1)`
   (ASSUME `12 * gn + 6 * cn = inn + 12`)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN ARITH_TAC);;

(* A prime is 2, 3 or at least 5; p - 1 is not 0 in characteristic p.        *)
let PRIME_TWO_THREE_OR_GE_FIVE = prove
 (`!p. prime p ==> p = 2 \/ p = 3 \/ 5 <= p`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `p = 4` THENL
   [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `2` o CONJUNCT2) THEN
    REWRITE_TAC[ARITH_EQ; divides] THEN
    MATCH_MP_TAC(TAUT `p ==> (~p ==> q)`) THEN
    EXISTS_TAC `2` THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let RING_OF_NUM_PRED_CHAR_NONZERO = prove
 (`!(k:A ring) p.
        prime p /\ ring_char k = p
        ==> ~(ring_of_num k (p - 1) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC);;

the_interface := mg_ig7_base_saved_interface;;
type_invention_error := mg_ig7_base_saved_tie;;
