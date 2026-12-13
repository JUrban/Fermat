(* ========================================================================= *)
(* Complex polynomial functions and monic division (for the remaining        *)
(* classical properties of the modular polynomials: Phi_n(x, y) = Phi_n(y,   *)
(* x) for n > 1 and Kronecker's congruence).                                 *)
(* cpolyfun f says that f is a polynomial function with complex              *)
(* coefficients; such a function vanishing at all the values of j is zero,   *)
(* one with infinitely many zeros is zero, and one without zeros is constant *)
(* (FTA). Division by a monic polynomial in x whose coefficients lie in a    *)
(* class of functions closed under differences, products and constants       *)
(* (POLY_MONIC_DIVISION_CLASS).                                              *)
(*                                                                           *)
(*   cpolyfun, CPOLYFUN_EQ, CPOLYFUN_MONOMIAL, CPOLYFUN_CONST, CPOLYFUN_POW, *)
(*   CPOLYFUN_ADD, CPOLYFUN_NEG, CPOLYFUN_SUB, CPOLYFUN_VSUM,                *)
(*   CPOLYFUN_MUL_MONOMIAL, CPOLYFUN_MUL, CPOLYFUN_NUMSEG,                   *)
(*   CPOLYFUN_NUMSEG_FORM, INTPOLYFUN_IMP_CPOLYFUN, CPOLYFUN_JINV_ZERO,      *)
(*   CPOLYFUN_FINITE_ROOTS, CPOLYFUN_NO_ROOTS_CONST and                      *)
(*   CPOLYFUN_NUMSEG_FORM_FAMILY.                                            *)
(*                                                                           *)
(*   VSUM_POW_SHIFT and POLY_MONIC_DIVISION_CLASS.                           *)
(*                                                                           *)
(* Proofs. The closure properties as for intpolyfun. The uniqueness on the   *)
(* values of j is JINV_POLY_UNIQUE, the finitely many roots                  *)
(* COMPLEX_POLYFUN_FINITE_ROOTS, and FTA gives the constancy. The division   *)
(* is a strong induction on the degree m: for m <= K the remainder is the    *)
(* dividend; otherwise subtract b_m x^(m-K-1) times the divisor              *)
(* (VSUM_POW_SHIFT), which lowers the degree.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

needs "FLT/mf_modpolyint.ml";;
let mf_cpolyfun_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Complex polynomial functions: cpolyfun f says that                        *)
(* f w = sum_(k in s) c_k w^k for a finite set s of exponents (as            *)
(* intpolyfun, with complex coefficients). Monomials, constants, powers, and *)
(* closure under sums, negation, differences, finite sums and products.      *)
(* ------------------------------------------------------------------------- *)

let cpolyfun = new_definition
 `cpolyfun (f:complex->complex) <=>
    ?c s. FINITE s /\ !w. f w = vsum s (\k. c k * w pow k)`;;

let CPOLYFUN_EQ = prove
 (`!f g. cpolyfun f /\ (!w. f w = g w) ==> cpolyfun g`,
  REWRITE_TAC[cpolyfun] THEN MESON_TAC[]);;

let CPOLYFUN_MONOMIAL = prove
 (`!c k. cpolyfun (\w. c * w pow k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cpolyfun] THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. if i = k then (c:complex) else Cx(&0)`; `{k:num}`] THEN
  REWRITE_TAC[FINITE_SING; VSUM_SING]);;

let CPOLYFUN_CONST = prove
 (`!c. cpolyfun (\w. c)`,
  GEN_TAC THEN MATCH_MP_TAC CPOLYFUN_EQ THEN
  EXISTS_TAC `\w. (c:complex) * w pow 0` THEN
  REWRITE_TAC[CPOLYFUN_MONOMIAL; complex_pow; COMPLEX_MUL_RID]);;

let CPOLYFUN_ADD = prove
 (`!f g. cpolyfun f /\ cpolyfun g ==> cpolyfun (\w. f w + g w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cpolyfun] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:num->complex` (X_CHOOSE_THEN `s:num->bool`
      STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `d:num->complex` (X_CHOOSE_THEN `t:num->bool`
      STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`\k. (if k IN s then (c:num->complex) k else Cx(&0)) +
         (if k IN t then (d:num->complex) k else Cx(&0))`;
    `(s:num->bool) UNION t`] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  GEN_TAC THEN REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_UNION] THEN BINOP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum s (\k. (if k IN s then (c:num->complex) k else Cx(&0)) *
                  w pow k)`;
    TRANS_TAC EQ_TRANS
     `vsum t (\k. (if k IN t then (d:num->complex) k else Cx(&0)) *
                  w pow k)`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[];
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
     REWRITE_TAC[SUBSET_UNION] THEN
     SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]));;

let CPOLYFUN_NEG = prove
 (`!f. cpolyfun f ==> cpolyfun (\w. --(f w))`,
  GEN_TAC THEN REWRITE_TAC[cpolyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (X_CHOOSE_THEN `s:num->bool`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`\k. --((c:num->complex) k)`; `s:num->bool`] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LNEG; VSUM_NEG]);;

let CPOLYFUN_SUB = prove
 (`!f g. cpolyfun f /\ cpolyfun g ==> cpolyfun (\w. f w - g w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `\w. --((g:complex->complex) w)`]
    CPOLYFUN_ADD) THEN
  ASM_SIMP_TAC[CPOLYFUN_NEG; ETA_AX]);;

let CPOLYFUN_VSUM = prove
 (`!(f:A->complex->complex) k.
        FINITE k /\ (!i. i IN k ==> cpolyfun (f i))
        ==> cpolyfun (\w. vsum k (\i. f i w))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_VEC_0; CPOLYFUN_CONST];
    MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(f:A->complex->complex) x`;
                   `\w. vsum s (\i. (f:A->complex->complex) i w)`]
      CPOLYFUN_ADD) THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let CPOLYFUN_MUL_MONOMIAL = prove
 (`!c i g. cpolyfun g ==> cpolyfun (\w. c * w pow i * g w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cpolyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->complex` (X_CHOOSE_THEN `t:num->bool`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\k. c * (d:num->complex)(k - i)`; `IMAGE (\j. i + j) (t:num->bool)`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[o_THM; ADD_SUB2; COMPLEX_POW_ADD] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let CPOLYFUN_MUL = prove
 (`!f g. cpolyfun f /\ cpolyfun g ==> cpolyfun (\w. f w * g w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[cpolyfun])
    ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (X_CHOOSE_THEN `s:num->bool`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CPOLYFUN_EQ THEN
  EXISTS_TAC `\w. vsum s (\i. (c:num->complex) i * w pow i *
                              (g:complex->complex) w)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\i w. (c:num->complex) i * w pow i * (g:complex->complex) w`;
      `s:num->bool`] CPOLYFUN_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CPOLYFUN_MUL_MONOMIAL];
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient form over 0..m (also with a common m for finitely many    *)
(* functions), integer polynomial functions are complex ones, a polynomial   *)
(* function vanishing at all j(z) is zero (JINV_POLY_UNIQUE), one with       *)
(* infinitely many zeros is zero, and one without zeros is constant (FTA).   *)
(* ------------------------------------------------------------------------- *)

let CPOLYFUN_NUMSEG = prove
 (`!m (c:num->complex). cpolyfun (\w. vsum (0..m) (\k. c k * w pow k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cpolyfun] THEN
  MAP_EVERY EXISTS_TAC [`c:num->complex`; `0..m`] THEN
  REWRITE_TAC[FINITE_NUMSEG]);;

let CPOLYFUN_NUMSEG_FORM = prove
 (`!f. cpolyfun f
       ==> ?m (c:num->complex). !w. f w = vsum (0..m) (\k. c k * w pow k)`,
  GEN_TAC THEN REWRITE_TAC[cpolyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (X_CHOOSE_THEN `s:num->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:num` o REWRITE_RULE[num_FINITE]) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `\k. if k IN s then (c:num->complex) k else Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\k. (if k IN s then (c:num->complex) k else Cx(&0)) *
                w pow k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET; IN_NUMSEG; LE_0; COMPLEX_MUL_LZERO;
                 COMPLEX_VEC_0]]);;

let CPOLYFUN_JINV_ZERO = prove
 (`!g. cpolyfun g /\ (!z. z IN upper_halfplane ==> g(klein_j z) = Cx(&0))
       ==> !y. g y = Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP CPOLYFUN_NUMSEG_FORM) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num->complex`
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`m:num`; `c:num->complex`; `\i:num. Cx(&0)`]
    JINV_POLY_UNIQUE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `klein_j z`) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_NUMSEG; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

let CPOLYFUN_FINITE_ROOTS = prove
 (`!g. cpolyfun g /\ INFINITE {w | g w = Cx(&0)} ==> !w. g w = Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP CPOLYFUN_NUMSEG_FORM) MP_TAC) THEN
  REWRITE_TAC[INFINITE] THEN
  DISCH_THEN(fun th -> DISCH_THEN(X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:num->complex` ASSUME_TAC)) THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[COMPLEX_POLYFUN_FINITE_ROOTS; NOT_EXISTS_THM] THEN
  REWRITE_TAC[TAUT `~(a /\ ~b) <=> a ==> b`] THEN DISCH_TAC THEN
  GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

let CPOLYFUN_NO_ROOTS_CONST = prove
 (`!g. cpolyfun g /\ (!w. ~(g w = Cx(&0))) ==> !w. g w = g(Cx(&0))`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP CPOLYFUN_NUMSEG_FORM) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num->complex`
    ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `~((c:num->complex) 0 = Cx(&0)) /\ (!k. k IN 1..m ==> c k = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:num->complex`; `m:num`] FTA) THEN
    MATCH_MP_TAC(TAUT `~c ==> (a \/ ~b ==> c) ==> ~a /\ b`) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `z:complex` THEN
    UNDISCH_TAC `!w:complex. ~(g w = Cx(&0))` THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `c:num->complex`; `(c:num->complex) 0`]
    COMPLEX_POLYFUN_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let CPOLYFUN_NUMSEG_FORM_FAMILY = prove
 (`!(f:num->complex->complex) m.
        (!k. k <= m ==> cpolyfun (f k))
        ==> ?L c. !k w. k <= m ==> f k w = vsum (0..L) (\i. c k i * w pow i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. ?L (c:num->complex).
          k <= m ==> !w. (f:num->complex->complex) k w =
                         vsum (0..L) (\i. c i * w pow i)`
  MP_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `k <= m:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CPOLYFUN_NUMSEG_FORM THEN ASM_SIMP_TAC[ETA_AX];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num->num`
    (X_CHOOSE_TAC `C:num->num->complex`)) THEN
  MP_TAC(ISPEC `IMAGE (M:num->num) (0..m)` num_FINITE) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_TAC `L:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`L:num`;
    `\k i. if i <= (M:num->num) k then (C:num->num->complex) k i
           else Cx(&0)`] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`\i. (if i <= (M:num->num) k then (C:num->num->complex) k i
          else Cx(&0)) * w pow i`; `0..(M:num->num) k`; `0..L`]
   VSUM_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `(M:num->num) k` THEN ASM_SIMP_TAC[];
      SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Division by a monic polynomial in x whose coefficients lie in a class P   *)
(* of functions closed under differences, products and constants: sum_(k<=m) *)
(*  b_k(z) x^k = (x^(K+1) + sum_(k<=K) a_k(z) x^k) sum_(k<=m) h_k(z) x^k + s *)
(* um_(k<=K) r_k(z) x^k with h_k, r_k in P (strong induction on m: subtract  *)
(* b_m(z) x^(m-K-1) times the divisor, VSUM_POW_SHIFT).                      *)
(* ------------------------------------------------------------------------- *)

let VSUM_POW_SHIFT = prove
 (`!K e (a:num->complex) x.
        x pow e * vsum (0..K) (\k. a k * x pow k) =
        vsum (0..K + e)
         (\j. (if e <= j then a(j - e) else Cx(&0)) * x pow j)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\j. (if e <= j then (a:num->complex)(j - e) else Cx(&0)) * x pow j`;
    `e..K + e`; `0..K + e`] VSUM_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL [ARITH_TAC;
     ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(e <= j:num)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `e..K + e = (0 + e)..(K + e)` SUBST1_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES]; REWRITE_TAC[VSUM_OFFSET]] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[LE_ADDR; ADD_SUB; COMPLEX_POW_ADD] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let POLY_MONIC_DIVISION_CLASS = prove
 (`!(P:(complex->complex)->bool) K (a:num->complex->complex).
        (!f g. P f /\ P g ==> P (\z. f z - g z)) /\
        (!f g. P f /\ P g ==> P (\z. f z * g z)) /\
        (!c. P (\z. c)) /\ (!k. P (a k))
        ==> !m (b:num->complex->complex).
              (!k. P (b k))
              ==> ?h r. (!k. P (h k)) /\ (!k. P (r k)) /\
                        !x z. vsum (0..m) (\k. b k z * x pow k) =
                              (x pow (SUC K) +
                               vsum (0..K) (\k. a k z * x pow k)) *
                              vsum (0..m) (\k. h k z * x pow k) +
                              vsum (0..K) (\k. r k z * x pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
    (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "const")
      (LABEL_TAC "a")))) THEN
  SUBGOAL_THEN
   `!f g. (P:(complex->complex)->bool) f /\ P g ==> P (\z. f z + g z)`
  (LABEL_TAC "add") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\z:complex. f z + g z) = (\z. f z - (\z. Cx(&0) - g z) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MP_TAC o SPECL
      [`\z:complex. Cx(&0)`; `g:complex->complex`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `b:num->complex->complex` THEN DISCH_THEN(LABEL_TAC "b") THEN
  ASM_CASES_TAC `m <= K:num` THENL
   [MAP_EVERY EXISTS_TAC
     [`\k:num z:complex. Cx(&0)`;
      `\k z. if k <= m then (b:num->complex->complex) k z else Cx(&0)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      GEN_TAC THEN ASM_CASES_TAC `k <= m:num` THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
      MP_TAC(ISPECL
       [`\k. (if k <= m then (b:num->complex->complex) k z else Cx(&0)) *
             x pow k`; `0..m`; `0..K`] VSUM_SUPERSET) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL
         [ASM_ARITH_TAC; SIMP_TAC[LE_0; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_NUMSEG]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LE]) THEN
  ABBREV_TAC `e = m - SUC K` THEN
  SUBGOAL_THEN `m = SUC(K + e)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `K + e:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\j z. (b:num->complex->complex) j z -
          (if e <= j then b m z * a (j - e) z else Cx(&0))`) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX] THEN ASM_CASES_TAC `e <= k:num` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "mul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->complex->complex`
    (X_CHOOSE_THEN `r:num->complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "id"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`\j z. (if j <= K + e then (h:num->complex->complex) j z else Cx(&0)) +
           (if j = e then (b:num->complex->complex) m z else Cx(&0))`;
    `r:num->complex->complex`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_CASES_TAC `k <= K + e:num`; ASM_CASES_TAC `k:num = e`] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `z:complex`] THEN
  SUBGOAL_THEN
   `vsum (0..m)
      (\k. ((if k <= K + e then (h:num->complex->complex) k z else Cx(&0)) +
            (if k = e then (b:num->complex->complex) m z else Cx(&0))) *
           x pow k) =
    vsum (0..K + e) (\k. h k z * x pow k) + b m z * x pow e`
  SUBST1_TAC THENL
   [SIMP_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD; FINITE_NUMSEG] THEN
    BINOP_TAC THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0;
                      ARITH_RULE `~(SUC n <= n)`; COMPLEX_MUL_LZERO;
                      COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_NUMSEG];
      TRANS_TAC EQ_TRANS
       `vsum (0..m) (\k. if k = e then (b:num->complex->complex) m z *
                                       x pow e else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        SUBGOAL_THEN `e <= m:num` ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0]]]];
    ALL_TAC] THEN
  USE_THEN "id" (MP_TAC o SPECL [`x:complex`; `z:complex`]) THEN
  SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
  SUBGOAL_THEN
   `vsum (0..K + e)
      (\k. (if e <= k then (b:num->complex->complex) m z * a (k - e) z
            else Cx(&0)) * x pow k) =
    b m z * (x pow e * vsum (0..K) (\k. (a:num->complex->complex) k z *
                                         x pow k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[VSUM_POW_SHIFT] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (0..m) (\k. (b:num->complex->complex) k z * x pow k) =
    vsum (0..K + e) (\k. b k z * x pow k) + b m z * x pow m`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:complex) pow m = x pow e * x pow (SUC K)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;
the_interface := mf_cpolyfun_saved_interface;;
