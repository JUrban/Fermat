(* ========================================================================= *)
(* The L-polynomial of a curve over a finite field at 1 is the class number. *)
(*                                                                           *)
(* CURVE_LPOLYNOMIAL_EVAL_ONE_PIC0.                                          *)
(*                                                                           *)
(* Route: q = #k, A n = the number of effective divisors of degree n. The    *)
(* series identity (1 - X)(1 - qX) sum A_n X^n = L gives the coefficients of *)
(* L as T n - T(n - 1) with T n = A n - q A(n - 1) (C4_SERIES_COEFF, by      *)
(* POWSER_VAR_MUL and POWSER_MUL_CONST), so L(1) = T n for n >= deg L        *)
(* (C4_EVAL_ONE, a telescoping sum). For large n, (q - 1) A n =              *)
(* #Pic0 (q^(n + 1 - g) - 1) (CURVE_EFFECTIVE_DIVISORS_CARD, with n times a  *)
(* divisor of degree one, CURVE_DIVISOR_DEGREE_ONE_EXISTS), hence T n =      *)
(* #Pic0 (C4_TAIL).                                                          *)
(*                                                                           *)
(* No new constants. The file needs FLT/curvedegreeone.ml and                *)
(* FLT/curvepic0finite.ml.                                                   *)
(*                                                                           *)
(* CURVE_LPOLYNOMIAL_EXISTS: over a finite constant field, (1 - X)(1 - qX)   *)
(* times the series of the numbers A n of effective divisors of degree n is  *)
(* an integer polynomial L of degree at most 2g with L(0) = 1 and the        *)
(* functional-equation symmetry L_(2g - i) q^i = q^g L_i.                    *)
(*                                                                           *)
(* Route: the effective divisors of degree n are counted class by class      *)
(* (C11A_CLASS_NSUM, C11A_ELL_COSET, C11A_SN). A canonical divisor           *)
(* (C11A_CANONICAL, by CURVE_WEIL_CANONICAL_RIEMANN_ROCH of                  *)
(* FLT/curveweil.ml) gives an involution of the classes (C11A_PIC0_CHOICE,   *)
(* C11A_RHO), hence the relation of the counts in degrees n and 2g - 2 - n   *)
(* (C11A_REFLECT); Riemann-Roch gives the counts in degree at least 2g - 1   *)
(* (C11A_LARGE), and A 0 = 1 (C11A_A0). The coefficient algebra              *)
(* (C11A_ALGEBRA, by the C11A_U_* lemmas and C11A_SERIES_COEFF, a copy of    *)
(* the local C4_SERIES_COEFF of CURVE_LPOLYNOMIAL_EVAL_ONE_PIC0) gives L.    *)
(* FLT/curveweil.ml is in the needs closure.                                 *)
(* ========================================================================= *)

needs "FLT/curvedegreeone.ml";;
needs "FLT/curvepic0finite.ml";;

(* ------------------------------------------------------------------------- *)
(* The L-polynomial at 1 is the class number                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_LPOLYNOMIAL_EVAL_ONE_PIC0 =
  let C4_SERIES_COEFF =
    let RPS = prove
     (`!p:(1->num)->int. ring_powerseries integer_ring p`,
      REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; INFINITE] THEN
      REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{one}` THEN REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
      MESON_TAC[one])
    and ONE_EQ = prove
     (`!v:1. v = one <=> T`,
      MESON_TAC[one])
    and RID = RING_RULE
     `ring_mul r (ring_mul r (ring_sub r (ring_1 r) a)
                            (ring_sub r (ring_1 r) (ring_mul r b a))) (c:A) =
      ring_sub r (ring_sub r c (ring_mul r b (ring_mul r a c)))
               (ring_mul r a (ring_sub r c (ring_mul r b (ring_mul r a c))))` in
    let PCAR = prove
     (`!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`,
      REWRITE_TAC[GSYM(CONJUNCT1 POWSER_CLAUSES); IN_ELIM_THM; RPS]) in
    prove
     (`!q (S:(1->num)->int) T L.
          (!d. T d = S(\v. d) - q * (if d = 0 then &0 else S(\v. d - 1))) /\
          poly_mul integer_ring
           (poly_mul integer_ring
             (poly_sub integer_ring (poly_1 integer_ring)
                (poly_var integer_ring (one:1)))
             (poly_sub integer_ring (poly_1 integer_ring)
                (poly_mul integer_ring (poly_const integer_ring q)
                   (poly_var integer_ring (one:1)))))
           S = L
          ==> !d. coeff d L = T d - (if d = 0 then &0 else T(d - 1))`,
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      REWRITE_TAC[POWSER_CLAUSES] THEN
      SIMP_TAC[RID; PCAR] THEN REWRITE_TAC[GSYM POWSER_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN GEN_TAC THEN
      SIMP_TAC[COEFF; POWSER_VAR_MUL; POWSER_MUL_CONST; RPS; INTEGER_RING;
               IN_UNIV] THEN
      REWRITE_TAC[poly_sub; INTEGER_RING_SUB; INTEGER_RING] THEN
      REWRITE_TAC[monomial_divides; monomial_div; monomial_var; ONE_EQ] THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`] THEN
      REWRITE_TAC[COND_SWAP]) in
  let C4_EVAL_ONE = prove
     (`!(L:(1->num)->int) T n.
          ring_polynomial integer_ring L /\ poly_deg integer_ring L <= n /\
          (!d. coeff d L = T d - (if d = 0 then &0 else T(d - 1)))
          ==> poly_eval integer_ring L (&1) = T n`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`integer_ring`; `L:(1->num)->int`; `&1:int`; `n:num`]
        POLY_EVAL_COEFF) THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_SUM;
                      INTEGER_RING_POW; INT_POW_ONE; INT_MUL_RID] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`n:num`,`n:num`) THEN
      INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0; NOT_SUC] THEN
      ASM_REWRITE_TAC[SUC_SUB1] THEN INT_ARITH_TAC) in
  let C4_TAIL =
    let INT_ID = prove
     (`!c a b h q e:int.
          ~(c = &0) /\ c = q - &1 /\ c * a = h * (q * e - &1) /\
          c * b = h * (e - &1)
          ==> a - q * b = h`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `c * (a - q * b):int = c * h` MP_TAC THENL
       [UNDISCH_TAC `c * a:int = h * (q * e - &1)` THEN
        UNDISCH_TAC `c * b:int = h * (e - &1)` THEN
        UNDISCH_TAC `c:int = q - &1` THEN CONV_TAC INT_RING;
        ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL]]) in
    prove
     (`!q g h (A:num->num) N.
          2 <= q /\ g <= N /\
          (!n. N <= n ==> (q - 1) * A n = h * (q EXP ((n + 1) - g) - 1))
          ==> !n. N + 1 <= n ==> &(A n) - &q * &(A(n - 1)):int = &h`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n - 1`) THEN
      ASM_SIMP_TAC[ARITH_RULE `N + 1 <= n ==> N <= n - 1 /\ N <= n`] THEN
      SUBGOAL_THEN `(n - 1 + 1) - g = n - g /\ (n + 1) - g = SUC(n - g)`
        (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXP] THEN
      SUBGOAL_THEN `1 <= q EXP (n - g) /\ 1 <= q * q EXP (n - g) /\ 1 <= q`
        STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0; EXP_EQ_0] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                   GSYM INT_OF_NUM_SUB] THEN
      REPEAT DISCH_TAC THEN MATCH_MP_TAC INT_ID THEN
      MAP_EVERY EXISTS_TAC [`&q - &1:int`; `&(q EXP (n - g)):int`] THEN
      ASM_REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC) in
  prove
   (`!k l (h:A->B) (L:(1->num)->int).
          field_extension (k,l) h /\ FINITE (ring_carrier k) /\
          finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
          curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
          ring_polynomial integer_ring L /\
          poly_mul integer_ring
           (poly_mul integer_ring
             (poly_sub integer_ring (poly_1 integer_ring)
                (poly_var integer_ring (one:1)))
             (poly_sub integer_ring (poly_1 integer_ring)
                (poly_mul integer_ring
                   (poly_const integer_ring (&(CARD (ring_carrier k))))
                   (poly_var integer_ring (one:1)))))
           (\m:1->num.
              (&(CARD {d | d IN group_carrier
                                 (free_abelian_group
                                   {w | curve_place (k,l) h w}) /\
                           (!w. &0 <= dest_frag d w) /\
                           curve_divisor_degree (k,l) h d = &(m one)}):int)) =
          L
          ==> poly_eval integer_ring L (&1) =
              (&(CARD (group_carrier (curve_pic0 (k,l) h))):int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(ring_0 k:A = ring_1 k)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_NONTRIVIAL; field_extension]; ALL_TAC] THEN
      MP_TAC(ISPECL [`{ring_0 k:A,ring_1 k}`; `ring_carrier k:A->bool`]
        CARD_SUBSET) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_DIVISOR_DEGREE_ONE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_EFFECTIVE_DIVISORS_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`CARD(ring_carrier(k:A ring))`; `curve_genus (k,l) (h:A->B)`;
      `CARD(group_carrier(curve_pic0 (k,l) (h:A->B)))`;
      `\n. CARD {d | d IN group_carrier
                           (free_abelian_group
                             {w | curve_place (k,l) (h:A->B) w}) /\
                     (!w. &0 <= dest_frag d w) /\
                     curve_divisor_degree (k,l) h d = &n}`;
      `N:num`] C4_TAIL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      EXISTS_TAC `frag_cmul (&n) (d1:(B->bool)frag)` THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RID] THEN
      UNDISCH_TAC `d1 IN group_carrier
                     (free_abelian_group
                       {w | curve_place (k,l) (h:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
      REWRITE_TAC[] THEN DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`&(CARD(ring_carrier(k:A ring))):int`;
      `\m:1->num.
         (&(CARD {d | d IN group_carrier
                            (free_abelian_group
                              {w | curve_place (k,l) (h:A->B) w}) /\
                      (!w. &0 <= dest_frag d w) /\
                      curve_divisor_degree (k,l) h d = &(m one)}):int)`;
      `\n. (&(CARD {d | d IN group_carrier
                              (free_abelian_group
                                {w | curve_place (k,l) (h:A->B) w}) /\
                        (!w. &0 <= dest_frag d w) /\
                        curve_divisor_degree (k,l) h d = &n}):int) -
           &(CARD(ring_carrier(k:A ring))) *
           (if n = 0 then &0 else
            &(CARD {d | d IN group_carrier
                               (free_abelian_group
                                 {w | curve_place (k,l) (h:A->B) w}) /\
                         (!w. &0 <= dest_frag d w) /\
                         curve_divisor_degree (k,l) h d = &(n - 1)}))`;
      `L:(1->num)->int`] C4_SERIES_COEFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL
     [`L:(1->num)->int`;
      `\n. (&(CARD {d | d IN group_carrier
                              (free_abelian_group
                                {w | curve_place (k,l) (h:A->B) w}) /\
                        (!w. &0 <= dest_frag d w) /\
                        curve_divisor_degree (k,l) h d = &n}):int) -
           &(CARD(ring_carrier(k:A ring))) *
           (if n = 0 then &0 else
            &(CARD {d | d IN group_carrier
                               (free_abelian_group
                                 {w | curve_place (k,l) (h:A->B) w}) /\
                         (!w. &0 <= dest_frag d w) /\
                         curve_divisor_degree (k,l) h d = &(n - 1)}))`;
      `MAX (poly_deg integer_ring (L:(1->num)->int)) (N + 1)`]
      C4_EVAL_ONE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `a <= MAX a b`] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(MAX (poly_deg integer_ring (L:(1->num)->int)) (N + 1) = 0)`
      (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The L-polynomial of a curve over a finite field                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_LPOLYNOMIAL_EXISTS =
  let C11A_A0 = prove
   (`!k l (h:A->B).
       curve_over (k,l) h
       ==> CARD {d | d IN group_carrier
                            (free_abelian_group {w | curve_place (k,l) h w}) /\
                     (!w. &0 <= dest_frag d w) /\
                     curve_divisor_degree (k,l) h d = &0} = 1`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[CARD_SING] `!s a:(B->bool)frag. s = {a} ==> CARD s = 1`)
      THEN
    EXISTS_TAC `frag_0:(B->bool)frag` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
      REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; EXTENSION; NOT_IN_EMPTY] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\w. dest_frag d w * &(curve_place_degree (k,l) (h:A->B) w)`;
        `frag_support (d:(B->bool)frag)`] ISUM_POS_EQ_0) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN CONJ_TAC THENL
         [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
          MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS];
          UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) d = &0` THEN
          REWRITE_TAC[curve_divisor_degree]];
        DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN BETA_TAC THEN
        ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
          CURVE_PLACE_DEGREE_GE_1) THEN
        ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(w:B->bool) IN frag_support d` THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
        MESON_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`]];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                  EMPTY_SUBSET; DEST_FRAG_0; curve_divisor_degree;
                  ISUM_CLAUSES] THEN
      BETA_TAC THEN REWRITE_TAC[INT_LE_REFL]]) in
  let C11A_SERIES_COEFF =
      let RPS = prove
       (`!p:(1->num)->int. ring_powerseries integer_ring p`,
        REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; INFINITE] THEN
        REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{one}` THEN REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
        MESON_TAC[one])
      and ONE_EQ = prove
       (`!v:1. v = one <=> T`,
        MESON_TAC[one])
      and RID = RING_RULE
       `ring_mul r (ring_mul r (ring_sub r (ring_1 r) a)
                              (ring_sub r (ring_1 r) (ring_mul r b a))) (c:A) =
        ring_sub r (ring_sub r c (ring_mul r b (ring_mul r a c)))
                 (ring_mul r a (ring_sub r c (ring_mul r b (ring_mul r a c))))`
                   in
      let PCAR = prove
       (`!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`,
        REWRITE_TAC[GSYM(CONJUNCT1 POWSER_CLAUSES); IN_ELIM_THM; RPS]) in
      prove
       (`!q (S:(1->num)->int) T L.
            (!d. T d = S(\v. d) - q * (if d = 0 then &0 else S(\v. d - 1))) /\
            poly_mul integer_ring
             (poly_mul integer_ring
               (poly_sub integer_ring (poly_1 integer_ring)
                  (poly_var integer_ring (one:1)))
               (poly_sub integer_ring (poly_1 integer_ring)
                  (poly_mul integer_ring (poly_const integer_ring q)
                     (poly_var integer_ring (one:1)))))
             S = L
            ==> !d. coeff d L = T d - (if d = 0 then &0 else T(d - 1))`,
        REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        REWRITE_TAC[POWSER_CLAUSES] THEN
        SIMP_TAC[RID; PCAR] THEN REWRITE_TAC[GSYM POWSER_CLAUSES] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN GEN_TAC THEN
        SIMP_TAC[COEFF; POWSER_VAR_MUL; POWSER_MUL_CONST; RPS; INTEGER_RING;
                 IN_UNIV] THEN
        REWRITE_TAC[poly_sub; INTEGER_RING_SUB; INTEGER_RING] THEN
        REWRITE_TAC[monomial_divides; monomial_div; monomial_var; ONE_EQ] THEN
        ASM_REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`] THEN
        REWRITE_TAC[COND_SWAP]) in
  let C11A_U_COEFF = prove
   (`!q h (A:num->num) (u:num->int) L.
       (!j. u j = if j < 2 then &h else (&q - &1) * &(A(j - 2)) + &h) /\
       poly_mul integer_ring
        (poly_mul integer_ring
          (poly_sub integer_ring (poly_1 integer_ring)
             (poly_var integer_ring (one:1)))
          (poly_sub integer_ring (poly_1 integer_ring)
             (poly_mul integer_ring (poly_const integer_ring (&q))
                (poly_var integer_ring (one:1)))))
        (\m:1->num. &(A(m one))) = L
       ==> !m. (&q - &1) * coeff m L =
               u(m + 2) - (&q + &1) * u(m + 1) + &q * u m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&q:int`; `(\m:1->num. &(A(m one))):(1->num)->int`;
                   `\d. &(A d) - &q * (if d = 0 then &0 else &(A(d - 1))):int`;
                   `L:(1->num)->int`] C11A_SERIES_COEFF) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `m = 0` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_CASES_TAC `m = 1` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE
     `~(m = 0) /\ ~(m = 1)
      ==> ~(m - 1 = 0) /\ ~(m + 2 < 2) /\ ~(m + 1 < 2) /\ ~(m < 2)`;
     ADD_SUB; ARITH_RULE `(m + 1) - 2 = m - 1`;
     ARITH_RULE `(m - 1) - 1 = m - 2`] THEN
    CONV_TAC INT_RING) in
  let C11A_U_DEG =
    let CANCEL = prove
     (`!z a b:int. ~(z = &0) /\ z * a = z * b ==> a = b`,
      MESON_TAC[INT_EQ_MUL_LCANCEL]) in
    prove
   (`!q g h (u:num->int) (L:(1->num)->int).
       2 <= q /\
       (!j. 2 * g + 1 <= j ==> &q pow (g + 1) * u j = &h * &q pow j) /\
       (!m. (&q - &1) * coeff m L = u(m + 2) - (&q + &1) * u(m + 1) + &q * u m)
       ==> (!m. 2 * g + 1 <= m ==> coeff m L = &0) /\
           ring_polynomial integer_ring L /\
           poly_deg integer_ring L <= 2 * g`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lg") (LABEL_TAC "cf"))) THEN
    SUBGOAL_THEN `!m. 2 * g + 1 <= m ==> coeff m (L:(1->num)->int) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `2 * g + 1 <= m + 1 /\ 2 * g + 1 <= m + 2` STRIP_ASSUME_TAC
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "cf" (MP_TAC o SPEC `m:num`) THEN
      USE_THEN "lg" (MP_TAC o C MATCH_MP (ASSUME `2 * g + 1 <= m`)) THEN
      USE_THEN "lg" (MP_TAC o C MATCH_MP (ASSUME `2 * g + 1 <= m + 1`)) THEN
      USE_THEN "lg" (MP_TAC o C MATCH_MP (ASSUME `2 * g + 1 <= m + 2`)) THEN
      REPEAT DISCH_TAC THEN MATCH_MP_TAC CANCEL THEN
      EXISTS_TAC `(&q - &1) * (&q:int) pow (g + 1)` THEN CONJ_TAC THENL
       [REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_SUB_0; INT_OF_NUM_EQ] THEN
        ASM_ARITH_TAC;
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_polynomial integer_ring (L:(1->num)->int)` ASSUME_TAC
      THENL
     [REWRITE_TAC[RING_POLYNOMIAL_COEFF; INTEGER_RING; IN_UNIV] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..2 * g` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[ARITH_RULE `~(d <= 2 * g) ==> 2 * g + 1 <= d`];
      ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ; INTEGER_RING] THEN
      ASM_MESON_TAC[ARITH_RULE `~(d <= 2 * g) ==> 2 * g + 1 <= d`]]) in
  let C11A_U_LARGE = prove
   (`!q g h (A:num->num) (u:num->int).
       2 <= q /\
       (!j. u j = if j < 2 then &h else (&q - &1) * &(A(j - 2)) + &h) /\
       (!n. 2 * g <= n + 1 ==> q EXP g * ((q - 1) * A n + h) = h * q EXP (n +
         1))
       ==> !j. 2 * g + 1 <= j ==> &q pow (g + 1) * u j = &h * &q pow j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `g = 0 /\ j = 1` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[ADD_CLAUSES; INT_POW_1] THEN CONV_TAC
         INT_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `?n. j = n + 2` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [EXISTS_TAC `j - 2` THEN ASM_ARITH_TAC; REWRITE_TAC[ADD_SUB]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `1 <= q` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
                 GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_SUB] THEN
    REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING) in
  let C11A_U_REFLECT =
    let CANCEL = prove
     (`!z a b:int. ~(z = &0) /\ z * a = z * b ==> a = b`,
      MESON_TAC[INT_EQ_MUL_LCANCEL]) in
    prove
   (`!q g h (A:num->num) (u:num->int).
       2 <= q /\
       (!j. u j = if j < 2 then &h else (&q - &1) * &(A(j - 2)) + &h) /\
       (!n m. n + m + 2 = 2 * g
              ==> q EXP g * ((q - 1) * A n + h) =
                  q EXP (n + 1) * ((q - 1) * A m + h)) /\
       (!n. 2 * g <= n + 1 ==> q EXP g * ((q - 1) * A n + h) = h * q EXP (n +
         1))
       ==> !j. j <= 2 * g + 2
               ==> &q pow (g + 1) * u j = &q pow j * u((2 * g + 2) - j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `g:num`; `h:num`; `A:num->num`; `u:num->int`]
      C11A_U_LARGE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `1 <= q` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `2 * g + 1 <= j` THENL
     [FIRST_ASSUM(SUBST1_TAC o C MATCH_MP (ASSUME `2 * g + 1 <= j`)) THEN
      ASM_SIMP_TAC[ARITH_RULE `2 * g + 1 <= j ==> (2 * g + 2) - j < 2`] THEN
      REWRITE_TAC[INT_MUL_SYM];
      ALL_TAC] THEN
    ASM_CASES_TAC `j <= 1` THENL
     [SUBGOAL_THEN
       `(&q:int) pow (g + 1) * (u:num->int)((2 * g + 2) - j) =
        &h * &q pow ((2 * g + 2) - j)`
      MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(u:num->int) j = &h` SUBST1_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `j <= 1 ==> j < 2`]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(&q:int) pow j * &q pow ((2 * g + 2) - j) =
        &q pow (g + 1) * &q pow (g + 1)`
      MP_TAC THENL
       [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CANCEL THEN
      EXISTS_TAC `(&q:int) pow (g + 1)` THEN CONJ_TAC THENL
       [REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM MP_TAC THEN FIRST_X_ASSUM MP_TAC THEN CONV_TAC INT_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `?n m. j = n + 2 /\ 2 * g = n + m + 2` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`j - 2`; `2 * g - j`] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(2 * g + 2) - j = m + 2` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(n + 2 < 2)`; ADD_SUB] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
             GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_SUB; ASSUME `1 <= q`] THEN
    REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING) in
  let C11A_U_SYM =
    let CANCEL = prove
     (`!z a b:int. ~(z = &0) /\ z * a = z * b ==> a = b`,
      MESON_TAC[INT_EQ_MUL_LCANCEL])
    and INTEQ th = is_eq(concl th) && type_of(lhand(concl th)) = `:int` in
    prove
   (`!q g (u:num->int) (L:(1->num)->int).
       2 <= q /\
       (!j. j <= 2 * g + 2
            ==> &q pow (g + 1) * u j = &q pow j * u((2 * g + 2) - j)) /\
       (!m. (&q - &1) * coeff m L = u(m + 2) - (&q + &1) * u(m + 1) + &q * u m)
       ==> !i. i <= 2 * g
               ==> coeff (2 * g - i) L * &q pow i = &q pow g * coeff i L`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rf") (LABEL_TAC "cf"))) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?j. 2 * g = i + j` (X_CHOOSE_TAC `j:num`) THENL
     [EXISTS_TAC `2 * g - i` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `2 * g - i = j` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "rf" (MP_TAC o SPEC `j + 2`) THEN
    USE_THEN "rf" (MP_TAC o SPEC `j + 1`) THEN
    USE_THEN "rf" (MP_TAC o SPEC `j:num`) THEN
    USE_THEN "cf" (MP_TAC o SPEC `j:num`) THEN
    USE_THEN "cf" (MP_TAC o SPEC `i:num`) THEN
    SUBGOAL_THEN
     `j + 2 <= 2 * g + 2 /\ j + 1 <= 2 * g + 2 /\ j <= 2 * g + 2 /\
      (2 * g + 2) - (j + 2) = i /\ (2 * g + 2) - (j + 1) = i + 1 /\
      (2 * g + 2) - j = i + 2`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&q:int) pow i * &q pow j = &q pow g * &q pow g` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC CANCEL THEN
    EXISTS_TAC `(&q - &1) * (&q:int) pow (g + 1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_SUB_0; INT_OF_NUM_EQ] THEN
      ASM_ARITH_TAC;
      REPEAT(FIRST_X_ASSUM(MP_TAC o check INTEQ)) THEN
      REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING]) in
  let C11A_ALGEBRA =
    let CANCEL = prove
     (`!z a b:int. ~(z = &0) /\ z * a = z * b ==> a = b`,
      MESON_TAC[INT_EQ_MUL_LCANCEL]) in
    prove
   (`!q g hh (A:num->num).
       2 <= q /\ A 0 = 1 /\
       (!n m. n + m + 2 = 2 * g
              ==> q EXP g * ((q - 1) * A n + hh) =
                  q EXP (n + 1) * ((q - 1) * A m + hh)) /\
       (!n. 2 * g <= n + 1
            ==> q EXP g * ((q - 1) * A n + hh) = hh * q EXP (n + 1))
       ==> ?L:(1->num)->int.
             ring_polynomial integer_ring L /\
             poly_deg integer_ring L <= 2 * g /\
             coeff 0 L = &1 /\
             (!i. i <= 2 * g
                  ==> coeff (2 * g - i) L * &q pow i = &q pow g * coeff i L) /\
             poly_mul integer_ring
              (poly_mul integer_ring
                (poly_sub integer_ring (poly_1 integer_ring)
                   (poly_var integer_ring (one:1)))
                (poly_sub integer_ring (poly_1 integer_ring)
                   (poly_mul integer_ring (poly_const integer_ring (&q))
                      (poly_var integer_ring (one:1)))))
              (\m:1->num. &(A(m one))) = L`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(fun (_,w) -> EXISTS_TAC(lhand(funpow 4 rand (snd(dest_exists w))))) THEN
    W(fun (_,w) -> ABBREV_TAC(mk_eq(`L:(1->num)->int`,
                                    lhand(funpow 4 rand w)))) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `?u:num->int. !j. u j = if j < 2 then &hh else (&q - &1) * &(A(j - 2)) +
       &hh`
    (X_CHOOSE_TAC `u:num->int`) THENL
     [EXISTS_TAC `\j. if j < 2 then &hh else (&q - &1) * &(A(j - 2)) + &hh:int`
       THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `g:num`; `hh:num`; `A:num->num`; `u:num->int`]
      C11A_U_LARGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`q:num`; `g:num`; `hh:num`; `A:num->num`; `u:num->int`]
      C11A_U_REFLECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`q:num`; `hh:num`; `A:num->num`; `u:num->int`;
                  `L:(1->num)->int`] C11A_U_COEFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cf")] THEN
    MP_TAC(SPECL [`q:num`; `g:num`; `hh:num`; `u:num->int`; `L:(1->num)->int`]
      C11A_U_DEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`q:num`; `g:num`; `u:num->int`; `L:(1->num)->int`]
      C11A_U_SYM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cf" (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC CANCEL THEN EXISTS_TAC `&q - &1:int` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING]) in
  let C11A_CANONICAL = prove
   (`!k l (h:A->B).
       perfect_field k /\ finitely_generated_extension (k,l) h /\
       curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
       ==> ?wd. wd IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h wd =
                &2 * &(curve_genus (k,l) h) - &2 /\
                !d. d IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w})
                    ==> &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h d))) -
                        &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h (frag_sub wd d)))) =
                        curve_divisor_degree (k,l) h d + &1 -
                        &(curve_genus (k,l) h)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_WEIL_CANONICAL_RIEMANN_ROCH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `wd:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `wd:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `frag_0:(B->bool)frag` th) THEN
      MP_TAC(SPEC `wd:(B->bool)frag` th)) THEN
    REWRITE_TAC[prove(`frag_sub wd wd = frag_0:(B->bool)frag`,
                      CONV_TAC FRAG_MODULE);
                prove(`frag_sub wd frag_0 = wd:(B->bool)frag`,
                      CONV_TAC FRAG_MODULE);
                CURVE_DIVISOR_DEGREE_0] THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN INT_ARITH_TAC) in
  let C11A_PIC0_CHOICE = prove
   (`!k l (h:A->B) X.
       field_extension (k,l) h /\ X IN group_carrier (curve_pic0 (k,l) h)
       ==> CHOICE X IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
           curve_divisor_degree (k,l) h (CHOICE X) = &0 /\
           right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0}) (CHOICE X) = X`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `X IN group_carrier (curve_pic0 (k,l) (h:A->B))` THEN
    ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:(B->bool)frag`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPEC
     `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       (curve_principal_divisors (k,l) h INTER
        {d | curve_divisor_degree (k,l) h d = &0}) c0` CHOICE_DEF) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RIGHT_COSET_NONEMPTY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC
     (`CHOICE (right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B)
       w})
       (curve_principal_divisors (k,l) h INTER
        {d | curve_divisor_degree (k,l) h d = &0}) c0)`, `z:(B->bool)frag`) THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[right_coset; group_setmul; IN_ELIM_THM;
                                     IN_SING; FREE_ABELIAN_GROUP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
     (X_CHOOSE_THEN `y:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(p:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
      curve_divisor_degree (k,l) h p = &0`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(p:(B->bool)frag) IN curve_principal_divisors (k,l) (h:A->B) INTER
                            {d | curve_divisor_degree (k,l) h d = &0}` THEN
      SIMP_TAC[IN_INTER; curve_principal_divisors; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD;
                 INT_ADD_LID] THEN
    MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {d | curve_divisor_degree (k,l) h d = &0}`;
      `frag_add p c0:(B->bool)frag`; `c0:(B->bool)frag`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
    SUBGOAL_THEN `frag_add (frag_add p c0) (frag_neg c0) = p:(B->bool)frag`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ASM_REWRITE_TAC[]]) in
  let C11A_LARGE = prove
   (`!k l (h:A->B) d1 wd n.
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d1 = &1 /\
       wd IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h wd = &2 * &(curve_genus (k,l) h) - &2 /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w})
            ==> &(module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h d))) -
                &(module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h (frag_sub wd d)))) =
                curve_divisor_degree (k,l) h d + &1 -
                &(curve_genus (k,l) h)) /\
       2 * curve_genus (k,l) h <= n + 1
       ==> CARD (ring_carrier k) EXP curve_genus (k,l) h *
           nsum (group_carrier (curve_pic0 (k,l) h))
            (\X. CARD (ring_carrier k) EXP
                 module_dimension k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h
                      (frag_add (frag_cmul (&n) d1) (CHOICE X))))) =
           CARD (group_carrier (curve_pic0 (k,l) h)) *
           CARD (ring_carrier k) EXP (n + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    SUBGOAL_THEN `FINITE (group_carrier (curve_pic0 (k,l) (h:A->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PIC0_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `group_carrier (curve_pic0 (k,l) (h:A->B))` CARD_EQ_NSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM NSUM_LMUL; GSYM NSUM_RMUL] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `X:(B->bool)frag->bool` THEN
    DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
    ABBREV_TAC `c = CHOICE X:(B->bool)frag` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `X:(B->bool)frag->bool`] C11A_PIC0_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `frag_add (frag_cmul (&n) d1) c:(B->bool)frag`
      o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD;
                 CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RID; INT_ADD_RID] THEN
    SUBGOAL_THEN
     `module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h
           (frag_sub wd (frag_add (frag_cmul (&n) d1) c)))) = 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0 THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
                   CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_CMUL;
                   INT_MUL_RID; INT_ADD_RID] THEN
      UNDISCH_TAC `2 * curve_genus (k,l) (h:A->B) <= n + 1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
                  GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC) in
  let C11A_ELL_COSET = prove
   (`!k l (h:A->B) c e.
       field_extension (k,l) h /\
       c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
       ==> module_dimension k
            (submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h
                (frag_add e
                  (CHOICE (right_coset
                            (free_abelian_group {w | curve_place (k,l) h w})
                            (curve_principal_divisors (k,l) h INTER
                             {d | curve_divisor_degree (k,l) h d = &0}) c))))) =
           module_dimension k
            (submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h (frag_add e c)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC
     `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       (curve_principal_divisors (k,l) h INTER
        {d | curve_divisor_degree (k,l) h d = &0}) c` CHOICE_DEF) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RIGHT_COSET_NONEMPTY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC
     (`CHOICE (right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B)
       w})
       (curve_principal_divisors (k,l) h INTER
        {d | curve_divisor_degree (k,l) h d = &0}) c)`, `z:(B->bool)frag`) THEN
    GEN_TAC THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                FREE_ABELIAN_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
     (X_CHOOSE_THEN `y:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(p:(B->bool)frag) IN curve_principal_divisors (k,l) (h:A->B) INTER
                          {d | curve_divisor_degree (k,l) h d = &0}` THEN
    REWRITE_TAC[IN_INTER; curve_principal_divisors; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `frag_add e (frag_add p c) = frag_add (frag_add e c) p:(B->bool)frag`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    MATCH_MP_TAC CURVE_LSPACE_DIMENSION_PRINCIPAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]) in
  let C11A_RHO = prove
   (`!k l (h:A->B) w0 X.
       field_extension (k,l) h /\
       w0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h w0 = &0 /\
       X IN group_carrier (curve_pic0 (k,l) h)
       ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0})
            (frag_sub w0 (CHOICE X)) IN group_carrier (curve_pic0 (k,l) h) /\
           right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0})
            (frag_sub w0
              (CHOICE (right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {d | curve_divisor_degree (k,l) h d = &0})
                        (frag_sub w0 (CHOICE X))))) = X`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `c = CHOICE X:(B->bool)frag` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `X:(B->bool)frag->bool`] C11A_PIC0_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC
     `Y = right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
           (curve_principal_divisors (k,l) h INTER
            {d | curve_divisor_degree (k,l) h d = &0}) (frag_sub w0 c)` THEN
    SUBGOAL_THEN `Y IN group_carrier (curve_pic0 (k,l) (h:A->B))` ASSUME_TAC
    THENL
     [EXPAND_TAC "Y" THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `frag_sub w0 c:(B->bool)frag`
        THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
                   INT_SUB_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c' = CHOICE Y:(B->bool)frag` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `Y:(B->bool)frag->bool`] C11A_PIC0_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `X:(B->bool)frag->bool`)) THEN
    SUBGOAL_THEN
     `frag_add (frag_sub w0 c) (frag_neg c') IN
      curve_principal_divisors (k,l) (h:A->B) INTER
      {d | curve_divisor_degree (k,l) h d = &0}`
    MP_TAC THENL
     [MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `curve_principal_divisors (k,l) (h:A->B) INTER
         {d | curve_divisor_degree (k,l) h d = &0}`;
        `frag_sub w0 c:(B->bool)frag`; `c':(B->bool)frag`] RIGHT_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
      REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {d | curve_divisor_degree (k,l) h d = &0}`;
      `frag_sub w0 c':(B->bool)frag`; `c:(B->bool)frag`] RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
    SUBGOAL_THEN
     `frag_add (frag_sub w0 c') (frag_neg c) =
      frag_add (frag_sub w0 c) (frag_neg c'):(B->bool)frag`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ASM_REWRITE_TAC[]]) in
  let C11A_REFLECT = prove
   (`!k l (h:A->B) d1 wd n m.
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d1 = &1 /\
       wd IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h wd = &2 * &(curve_genus (k,l) h) - &2 /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w})
            ==> &(module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h d))) -
                &(module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h (frag_sub wd d)))) =
                curve_divisor_degree (k,l) h d + &1 -
                &(curve_genus (k,l) h)) /\
       n + m + 2 = 2 * curve_genus (k,l) h
       ==> CARD (ring_carrier k) EXP curve_genus (k,l) h *
           nsum (group_carrier (curve_pic0 (k,l) h))
            (\X. CARD (ring_carrier k) EXP
                 module_dimension k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h
                      (frag_add (frag_cmul (&n) d1) (CHOICE X))))) =
           CARD (ring_carrier k) EXP (n + 1) *
           nsum (group_carrier (curve_pic0 (k,l) h))
            (\X. CARD (ring_carrier k) EXP
                 module_dimension k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h
                      (frag_add (frag_cmul (&m) d1) (CHOICE X)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    ABBREV_TAC
     `w0 = frag_sub (frag_sub wd (frag_cmul (&n) d1)) (frag_cmul (&m) d1):
           (B->bool)frag` THEN
    SUBGOAL_THEN
     `w0 IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      /\ curve_divisor_degree (k,l) h w0 = &0`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w0" THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
                   CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RID] THEN
      UNDISCH_TAC `n + m + 2 = 2 * curve_genus (k,l) (h:A->B)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
                  GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\X. CARD (ring_carrier k) EXP
           module_dimension k
            (submodule_generated k (algebra_module (k,l) (h:A->B))
              (curve_lspace (k,l) h
                (frag_add (frag_cmul (&m) d1) (CHOICE X))))`;
      `\X. right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
            (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0})
            (frag_sub w0 (CHOICE X))`;
      `group_carrier (curve_pic0 (k,l) (h:A->B))`] NSUM_BIJECTION) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `Y:(B->bool)frag->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:(B->bool)frag`;
                       `Y:(B->bool)frag->bool`] C11A_RHO) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `Y:(B->bool)frag->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:(B->bool)frag`;
                     `Y:(B->bool)frag->bool`] C11A_RHO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[EXISTS_UNIQUE] THEN
      EXISTS_TAC
       `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
         (curve_principal_divisors (k,l) h INTER
          {d | curve_divisor_degree (k,l) h d = &0})
         (frag_sub w0 (CHOICE Y))` THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:(B->bool)frag`;
                     `x:(B->bool)frag->bool`] C11A_RHO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
    X_GEN_TAC `X:(B->bool)frag->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN
    ABBREV_TAC `c = CHOICE X:(B->bool)frag` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `X:(B->bool)frag->bool`] C11A_PIC0_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[C11A_ELL_COSET; FREE_ABELIAN_GROUP_CLOSURE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `frag_add (frag_cmul (&n) d1) c:(B->bool)frag`
      o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD;
                 CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RID; INT_ADD_RID] THEN
    SUBGOAL_THEN
     `frag_sub wd (frag_add (frag_cmul (&n) d1) c) =
      frag_add (frag_cmul (&m) d1) (frag_sub w0 c):(B->bool)frag`
    SUBST1_TAC THENL [EXPAND_TAC "w0" THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC) in
  let C11A_CLASS_NSUM = prove
   (`!k l (h:A->B) n d1 (M:((B->bool)frag->bool)->num).
          field_extension (k,l) h /\ FINITE (ring_carrier k) /\
          finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
          curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
          d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
          curve_divisor_degree (k,l) h d1 = &n /\
          (!c. c IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
               curve_divisor_degree (k,l) h c = &0
               ==> (CARD (ring_carrier k) - 1) *
                   CARD {d | d IN group_carrier
                                   (free_abelian_group
                                     {w | curve_place (k,l) h w}) /\
                             (!w. &0 <= dest_frag d w) /\
                             frag_sub d (frag_add d1 c) IN
                             curve_principal_divisors (k,l) h} =
                   M (right_coset
                       (free_abelian_group {w | curve_place (k,l) h w})
                       (curve_principal_divisors (k,l) h INTER
                        {e | curve_divisor_degree (k,l) h e = &0}) c))
          ==> (CARD (ring_carrier k) - 1) *
              CARD {d | d IN group_carrier
                              (free_abelian_group {w | curve_place (k,l) h w})
                                /\
                        (!w. &0 <= dest_frag d w) /\
                        curve_divisor_degree (k,l) h d = &n} =
              nsum (group_carrier (curve_pic0 (k,l) h)) M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    ABBREV_TAC
     `ef = {d | d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
               (!w. &0 <= dest_frag d w) /\
               curve_divisor_degree (k,l) h d = &(n:num)}` THEN
    ABBREV_TAC `pz = group_carrier (curve_pic0 (k,l) (h:A->B))` THEN
    ABBREV_TAC
     `cl = \d:(B->bool)frag.
            right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0})
             (frag_sub d d1)` THEN
    SUBGOAL_THEN `FINITE (ef:(B->bool)frag->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "ef" THEN MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_FINITE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (pz:((B->bool)frag->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "pz" THEN MATCH_MP_TAC CURVE_PIC0_FINITE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (cl:(B->bool)frag->(B->bool)frag->bool) ef SUBSET pz`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["cl"; "ef"; "pz"] THEN
      SIMP_TAC[CURVE_PIC0; ASSUME `field (l:B ring)`] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(B->bool)frag` THEN STRIP_TAC THEN
      EXISTS_TAC `frag_sub x d1:(B->bool)frag` THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
                   INT_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPEC `ef:(B->bool)frag->bool` CARD_EQ_NSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`cl:(B->bool)frag->(B->bool)frag->bool`;
                   `(\x:(B->bool)frag. (1:num))`;
                   `ef:(B->bool)frag->bool`;
                   `pz:((B->bool)frag->bool)->bool`] NSUM_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM NSUM_LMUL] THEN
    MATCH_MP_TAC NSUM_EQ THEN
    X_GEN_TAC `y:(B->bool)frag->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    UNDISCH_TAC `(y:(B->bool)frag->bool) IN pz` THEN EXPAND_TAC "pz" THEN
    SIMP_TAC[CURVE_PIC0; ASSUME `field (l:B ring)`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:(B->bool)frag`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT;
             ASSUME `FINITE (ef:(B->bool)frag->bool)`] THEN
    SUBGOAL_THEN
     `{x | x IN ef /\
           (cl:(B->bool)frag->(B->bool)frag->bool) x =
           right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
            (curve_principal_divisors (k,l) h INTER
             {e | curve_divisor_degree (k,l) h e = &0}) c0} =
      {d | d IN group_carrier
                (free_abelian_group {w | curve_place (k,l) h w}) /\
           (!w. &0 <= dest_frag d w) /\
           frag_sub d (frag_add d1 c0) IN curve_principal_divisors (k,l) h}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:(B->bool)frag` THEN
      MAP_EVERY EXPAND_TAC ["ef"; "cl"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC
       `(x:(B->bool)frag) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `curve_principal_divisors (k,l) (h:A->B) INTER
         {e | curve_divisor_degree (k,l) h e = &0}`;
        `frag_sub x d1:(B->bool)frag`; `c0:(B->bool)frag`] RIGHT_COSET_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP; FREE_ABELIAN_GROUP_CLOSURE];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `frag_add (frag_sub x d1) (frag_neg c0) =
        frag_sub x (frag_add d1 c0):(B->bool)frag`
      SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD] THEN
      ASM_REWRITE_TAC[INT_ADD_RID; INT_SUB_0] THEN
      ASM_CASES_TAC
       `frag_sub x (frag_add d1 c0) IN
        curve_principal_divisors (k,l) (h:A->B)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `frag_sub x (frag_add d1 c0):(B->bool)frag`]
        CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD;
                      INT_ADD_RID; INT_SUB_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD;
                 INT_ADD_RID]) in
  let C11A_SN = prove
   (`!k l (h:A->B) d1 n.
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h d1 = &1
       ==> (CARD (ring_carrier k) - 1) *
           CARD {d | d IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w}) /\
                     (!w. &0 <= dest_frag d w) /\
                     curve_divisor_degree (k,l) h d = &n} +
           CARD (group_carrier (curve_pic0 (k,l) h)) =
           nsum (group_carrier (curve_pic0 (k,l) h))
             (\X. CARD (ring_carrier k) EXP
                  module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h
                       (frag_add (frag_cmul (&n) d1) (CHOICE X)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (group_carrier (curve_pic0 (k,l) (h:A->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PIC0_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(CARD(ring_carrier(k:A ring)) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[RING_0];
      ALL_TAC] THEN
    ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
      `frag_cmul (&n) d1:(B->bool)frag`;
      `\X. q EXP module_dimension k
                 (submodule_generated k (algebra_module (k,l) (h:A->B))
                   (curve_lspace (k,l) h
                     (frag_add (frag_cmul (&n) d1) (CHOICE X)))) - 1`]
      C11A_CLASS_NSUM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_CMUL;
                     INT_MUL_RID];
        ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_CMUL;
                     INT_MUL_RID];
        ALL_TAC] THEN
      X_GEN_TAC `c:(B->bool)frag` THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[C11A_ELL_COSET; FREE_ABELIAN_GROUP_CLOSURE] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `frag_add (frag_cmul (&n) d1) c:(B->bool)frag`]
        CURVE_EFFECTIVE_CLASS_CARD) THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ADD_SUB];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_NSUM; GSYM NSUM_ADD] THEN
    MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ARITH_RULE `x - 1 + 1 = x <=> ~(x = 0)`; EXP_EQ_0] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!k l (h:A->B).
       field_extension (k,l) h /\ FINITE (ring_carrier k) /\
       finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
       ==> ?L:(1->num)->int.
             ring_polynomial integer_ring L /\
             poly_deg integer_ring L <= 2 * curve_genus (k,l) h /\
             coeff 0 L = &1 /\
             (!i. i <= 2 * curve_genus (k,l) h
                  ==> coeff (2 * curve_genus (k,l) h - i) L *
                      &(CARD (ring_carrier k)) pow i =
                      &(CARD (ring_carrier k)) pow curve_genus (k,l) h *
                      coeff i L) /\
             poly_mul integer_ring
              (poly_mul integer_ring
                (poly_sub integer_ring (poly_1 integer_ring)
                   (poly_var integer_ring (one:1)))
                (poly_sub integer_ring (poly_1 integer_ring)
                   (poly_mul integer_ring
                      (poly_const integer_ring (&(CARD (ring_carrier k))))
                      (poly_var integer_ring (one:1)))))
              (\m:1->num.
                 (&(CARD {d | d IN group_carrier
                                    (free_abelian_group
                                      {w | curve_place (k,l) h w}) /\
                              (!w. &0 <= dest_frag d w) /\
                              curve_divisor_degree (k,l) h d = &(m one)}):int))
                                =
             L`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_DIVISOR_DEGREE_ONE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] C11A_CANONICAL) THEN
    ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT] THEN
    DISCH_THEN(X_CHOOSE_THEN `wd:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`CARD(ring_carrier(k:A ring))`; `curve_genus (k,l) (h:A->B)`;
       `CARD(group_carrier(curve_pic0 (k,l) (h:A->B)))`;
       `\n. CARD {d | d IN group_carrier
                            (free_abelian_group
                              {w | curve_place (k,l) (h:A->B) w}) /\
                      (!w. &0 <= dest_frag d w) /\
                      curve_divisor_degree (k,l) h d = &n}`]
      C11A_ALGEBRA)) THEN
    ASM_SIMP_TAC[FINITE_FIELD_CARD_GE_2; C11A_A0] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                    `wd:(B->bool)frag`; `n:num`; `m:num`] C11A_REFLECT) THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                    `m:num`] C11A_SN) THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                    `n:num`] C11A_SN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                    `wd:(B->bool)frag`; `n:num`] C11A_LARGE) THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                    `n:num`] C11A_SN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;
