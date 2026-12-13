(* ========================================================================= *)
(* Integral expansions in q^(1/n). With                                      *)
(* zeta = e^(2 pi i / n) and T = nome (&n) z = e^(2 pi i z / n),             *)
(* zetaqseries n is the class of functions f t z whose T-expansions have     *)
(* integer polynomial functions of zeta^t as coefficients (t indexes the     *)
(* conjugates zeta -> zeta^t). It is closed under sums and products and      *)
(* contains the coefficients of finite products prod_s (x - A s t z) of      *)
(* members; a member invariant under t -> v t for all v prime to n has an    *)
(* integral T-expansion at t = 1 (ZETAQSERIES_INVARIANT_INTEGRAL); and       *)
(* T^(n^2) j((a z + t b) / d) is a member for a d = n                        *)
(* (ZETAQSERIES_JINV_HNF).                                                   *)
(*                                                                           *)
(*   zetaqseries, ZETAQSERIES_EQ, ZETAQSERIES_CONST, ZETAQSERIES_QPOW,       *)
(*   ZETAQSERIES_ZETAPOW, ZETAQSERIES_ADD, ZETAQSERIES_SUB and               *)
(*   ZETAQSERIES_MUL.                                                        *)
(*                                                                           *)
(*   ZETAQSERIES_CPRODUCT_SUB, ZETAQSERIES_INVARIANT_INTEGRAL,               *)
(*   QNOME_HNF_ZETA, ZETAQSERIES_QJ_DILATE and ZETAQSERIES_JINV_HNF.         *)
(*                                                                           *)
(* Proofs. Products are Cauchy products (QEXPANSION_MUL), and the product    *)
(* expansion is an induction on the finite set as in CPRODUCT_SUB_EXPANSION. *)
(* For an invariant member the uniqueness of T-expansions                    *)
(* (QEXPANSION_UNIQUE) gives a_r(zeta^(v t)) = a_r(zeta^t) for the           *)
(* coefficient functions, so a_r(zeta) is an integer                         *)
(* (INTPOLYFUN_ROOT_UNITY_INVARIANT_INTEGER). For tau = (a z + t b) / d,     *)
(* nome (&1) tau = (zeta^t)^(a b) T^(a^2), so the q-expansion of             *)
(* q(tau) j(tau) (JINV_QEXPANSION), dilated by a^2 (SUMS_DILATE), is a       *)
(* member, and T^(n^2) j(tau) is its product with T^(a^2 (d^2 - 1)) and      *)
(* (zeta^t)^(a b (d - 1)), since zeta^(t a b d) = 1.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

needs "FLT/mf_rootunityint.ml";;
let mf_zetaqseries_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The class zetaqseries n of functions f t z, t the index of the conjugate  *)
(* zeta -> zeta^t (zeta = e^(2 pi i / n)), whose expansions in               *)
(* T = nome (&n) z have integer polynomial functions of zeta^t as            *)
(* coefficients. Integer constants, the powers of T and the powers of zeta^t *)
(* are members.                                                              *)
(* ------------------------------------------------------------------------- *)

let zetaqseries = new_definition
 `zetaqseries n (f:num->complex->complex) <=>
    ?a. (!r. intpolyfun (a r)) /\
        !t z. z IN upper_halfplane
              ==> ((\r. a r (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) *
                        nome (&n) z pow r) sums f t z) (from 0)`;;

let ZETAQSERIES_EQ = prove
 (`!n f g. zetaqseries n f /\ (!t z. z IN upper_halfplane ==> f t z = g t z)
           ==> zetaqseries n g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zetaqseries] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC)
    (LABEL_TAC "eq")) THEN
  EXISTS_TAC `a:num->complex->complex` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `z:complex`] THEN DISCH_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o SPECL [`t:num`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);;

let ZETAQSERIES_CONST = prove
 (`!n c. integer c ==> zetaqseries n (\t z. Cx c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[zetaqseries] THEN
  EXISTS_TAC `\r:num w:complex. if r = 0 then Cx c else Cx(&0)` THEN
  REWRITE_TAC[SUMS_QNOME_CONST] THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INTPOLYFUN_CONST; INTEGER_CLOSED]);;

let ZETAQSERIES_QPOW = prove
 (`!n p. zetaqseries n (\t z. nome (&n) z pow p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zetaqseries] THEN
  EXISTS_TAC `\r:num w:complex. if r = p then Cx(&1) else Cx(&0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[INTPOLYFUN_CONST; INTEGER_CLOSED];
    REPEAT STRIP_TAC] THEN
  MP_TAC(ISPECL [`\r. (if r = p then Cx(&1) else Cx(&0)) *
                      nome (&n) z pow r`;
                 `{p:num}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{p:num} INTER from 0 = {p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; REWRITE_TAC[]]);;

let ZETAQSERIES_ZETAPOW = prove
 (`!n m. zetaqseries n
           (\t z. (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zetaqseries] THEN
  EXISTS_TAC `\r:num w:complex. if r = 0 then w pow m else Cx(&0)` THEN
  REWRITE_TAC[SUMS_QNOME_CONST] THEN GEN_TAC THEN
  ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[INTPOLYFUN_POW] THEN
  SIMP_TAC[INTPOLYFUN_CONST; INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Closure under sums, differences and products (Cauchy products,            *)
(* QEXPANSION_MUL).                                                          *)
(* ------------------------------------------------------------------------- *)

let ZETAQSERIES_SUB = prove
 (`!n f g. zetaqseries n f /\ zetaqseries n g
           ==> zetaqseries n (\t z. f t z - g t z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zetaqseries] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b:num->complex->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\r w. (a:num->complex->complex) r w - b r w` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTPOLYFUN_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[]]);;

let ZETAQSERIES_MUL = prove
 (`!n f g. ~(n = 0) /\ zetaqseries n f /\ zetaqseries n g
           ==> zetaqseries n (\t z. f t z * g t z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zetaqseries] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b:num->complex->complex` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\r w. vsum(0..r) (\i. (a:num->complex->complex) i w *
                                    b (r - i) w)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\i w. (a:num->complex->complex) i w * b (r - i) w`;
                   `0..r`] INTPOLYFUN_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INTPOLYFUN_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    MAP_EVERY X_GEN_TAC [`t:num`; `z:complex`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&n:real`; `(f:num->complex->complex) t`;
      `(g:num->complex->complex) t`;
      `\r. (a:num->complex->complex) r
             (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t)`;
      `\r. (b:num->complex->complex) r
             (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t)`]
      QEXPANSION_MUL) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of prod_(s in S) (x - A s t z) as a polynomial in x are  *)
(* members when the A s are (as CPRODUCT_SUB_EXPANSION, by induction on S).  *)
(* ------------------------------------------------------------------------- *)

let ZETAQSERIES_CPRODUCT_SUB = prove
 (`!n (A:K->num->complex->complex) S.
        ~(n = 0) /\ FINITE S /\ (!s. s IN S ==> zetaqseries n (A s))
        ==> ?G. G (CARD S) = (\t z. Cx(&1)) /\
                (!k. CARD S < k ==> G k = (\t z. Cx(&0))) /\
                (!k. zetaqseries n (G k)) /\
                (!x t z. cproduct S (\s. x - A s t z) =
                         vsum (0..CARD S) (\k. G k t z * x pow k))`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\k:num t:num z:complex. if k = 0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; NUMSEG_SING; VSUM_SING] THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_RID] THEN
    SIMP_TAC[ARITH_RULE `0 < k ==> ~(k = 0)`] THEN
    GEN_TAC THEN COND_CASES_TAC THEN MATCH_MP_TAC ZETAQSERIES_CONST THEN
    REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:K`; `S:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP ih (CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  ABBREV_TAC `m = CARD(S:K->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `G:num->num->complex->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(G:num->num->complex->complex) (SUC m) = (\t z. Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\k t z. (if k = 0 then Cx(&0)
             else (G:num->num->complex->complex) (k - 1) t z) -
            (A:K->num->complex->complex) r t z * G k t z` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(k = 0) /\ m < k - 1 /\ m < k` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    X_GEN_TAC `k:num` THEN MATCH_MP_TAC ZETAQSERIES_SUB THEN CONJ_TAC THENL
     [ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC ZETAQSERIES_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
      MATCH_MP_TAC ZETAQSERIES_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
    MAP_EVERY X_GEN_TAC [`x:complex`; `t:num`; `z:complex`] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    MP_TAC(ISPECL [`m:num`; `\k. (G:num->num->complex->complex) k t z`;
                   `(A:K->num->complex->complex) r t z`; `x:complex`]
      VSUM_MUL_LINEAR_FACTOR) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A member f with f (v t) z = f t z for all v prime to n has an integral    *)
(* T-expansion at t = 1: its coefficients a_r satisfy                        *)
(* a_r(zeta^(v t)) = a_r(zeta^t) (QEXPANSION_UNIQUE), so a_r(zeta) is an     *)
(* integer (INTPOLYFUN_ROOT_UNITY_INVARIANT_INTEGER).                        *)
(* ------------------------------------------------------------------------- *)

let ZETAQSERIES_INVARIANT_INTEGRAL = prove
 (`!n f. ~(n = 0) /\ zetaqseries n f /\
         (!v t z. coprime(v,n) /\ z IN upper_halfplane ==> f (v * t) z = f t z)
         ==> ?c. (!r. integer(c r)) /\
                 !z. z IN upper_halfplane
                     ==> ((\r. Cx(c r) * nome (&n) z pow r) sums f 1 z)
                         (from 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zetaqseries] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cls")))
    (LABEL_TAC "inv"))) THEN
  SUBGOAL_THEN
   `!r v t. coprime(v,n)
            ==> (a:num->complex->complex) r
                  (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow (v * t)) =
                a r (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`&n:real`; `(f:num->complex->complex) t`;
      `\r. (a:num->complex->complex) r
             (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow (v * t))`;
      `\r. (a:num->complex->complex) r
             (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t)`]
     QEXPANSION_UNIQUE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
      CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THENL
       [SUBGOAL_THEN `(f:num->complex->complex) t z = f (v * t) z`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "inv" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          USE_THEN "cls" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        USE_THEN "cls" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `r:num`) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. ?x. integer x /\
            (a:num->complex->complex) r
              (cexp(Cx(&2) * Cx pi * ii / Cx(&n))) = Cx x`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTPOLYFUN_ROOT_UNITY_INVARIANT_INTEGER THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "cls" (fun th ->
      MP_TAC(MP (SPECL [`1`; `z:complex`] th) (ASSUME `z IN upper_halfplane`)))
      THEN
    ASM_REWRITE_TAC[COMPLEX_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* The j-factor: for a d = n and tau = (a z + t b) / d,                      *)
(* nome (&1) tau = (zeta^t)^(a b) T^(a^2), so q(tau) j(tau)                  *)
(* (JINV_QEXPANSION, dilated by a^2) and                                     *)
(* T^(n^2) j(tau) = T^(a^2 (d^2 - 1)) (zeta^t)^(a b (d - 1)) q(tau) j(tau)   *)
(* are members.                                                              *)
(* ------------------------------------------------------------------------- *)

let QNOME_HNF_ZETA = prove
 (`!n a b d t z.
        a * d = n /\ ~(n = 0)
        ==> nome (&1) ((Cx(&a) * z + Cx(&(t * b))) / Cx(&d)) =
            (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow (a * b) *
            nome (&n) z pow (a * a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[nome; COMPLEX_POW_POW; GSYM CEXP_N; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN SUBST1_TAC(SYM(ASSUME `a * d = n:num`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  UNDISCH_TAC `~(a = 0)` THEN UNDISCH_TAC `~(d = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let ZETAQSERIES_QJ_DILATE = prove
 (`!n a b d.
        a * d = n /\ ~(n = 0)
        ==> zetaqseries n
             (\t z. nome (&1) ((Cx(&a) * z + Cx(&(t * b))) / Cx(&d)) *
                    klein_j((Cx(&a) * z + Cx(&(t * b))) / Cx(&d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC JINV_QEXPANSION THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "qj" o last o CONJUNCTS))) THEN
  REWRITE_TAC[zetaqseries] THEN
  EXISTS_TAC
   `\r w. if (a * a) divides r
          then Cx((c:num->real)(r DIV (a * a))) *
               w pow (a * b * r DIV (a * a))
          else Cx(&0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `(a * a) divides (r:num)` THEN
    ASM_SIMP_TAC[INTPOLYFUN_MONOMIAL; INTPOLYFUN_CONST; INTEGER_CLOSED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `z:complex`] THEN DISCH_TAC THEN
  ABBREV_TAC `w = (Cx(&a) * z + Cx(&(t * b))) / Cx(&d)` THEN
  SUBGOAL_THEN `(w:complex) IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_UPPER_HALFPLANE; IM_HNF_MOEBIUS] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "qj" (MP_TAC o C MATCH_MP (ASSUME `(w:complex) IN upper_halfplane`))
  THEN
  MP_TAC(ISPECL [`\m. Cx((c:num->real) m) * nome (&1) w pow m`;
                 `nome (&1) w * klein_j w`; `a * a:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\m. if (a * a) divides m
                  then Cx((c:num->real)(m DIV (a * a))) *
                       nome (&1) w pow (m DIV (a * a))
                  else vec 0` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(a * a) divides (r:num)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0] THEN
  MP_TAC(ISPECL [`n:num`; `a:num`; `b:num`; `d:num`; `t:num`; `z:complex`]
    QNOME_HNF_ZETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW; GSYM COMPLEX_MUL_ASSOC;
              MULT_ASSOC]);;

let ZETAQSERIES_JINV_HNF = prove
 (`!n a b d.
        a * d = n /\ ~(n = 0)
        ==> zetaqseries n
             (\t z. nome (&n) z pow (n * n) *
                    klein_j((Cx(&a) * z + Cx(&(t * b))) / Cx(&d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC ZETAQSERIES_EQ THEN
  EXISTS_TAC
   `\t z. nome (&n) z pow (a * a * (d * d - 1)) *
          (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow (a * b * (d - 1)) *
          nome (&1) ((Cx(&a) * z + Cx(&(t * b))) / Cx(&d)) *
          klein_j((Cx(&a) * z + Cx(&(t * b))) / Cx(&d))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ZETAQSERIES_MUL THEN ASM_REWRITE_TAC[ZETAQSERIES_QPOW] THEN
    MATCH_MP_TAC ZETAQSERIES_MUL THEN
    ASM_REWRITE_TAC[ZETAQSERIES_ZETAPOW] THEN
    MATCH_MP_TAC ZETAQSERIES_QJ_DILATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `z:complex`] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`n:num`; `a:num`; `b:num`; `d:num`; `t:num`; `z:complex`]
    QNOME_HNF_ZETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow (a * b * (d - 1)) *
    (cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow (a * b) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN REWRITE_TAC[COMPLEX_POW_POW] THEN
    SUBGOAL_THEN `t * (a * b * (d - 1) + a * b) = n * (t * b)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `a * b * (d - 1) + a * b = a * b * ((d - 1) + 1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(d = 0) ==> d - 1 + 1 = d`] THEN
      SUBST1_TAC(SYM(ASSUME `a * d = n:num`)) THEN REWRITE_TAC[MULT_AC];
      REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      ASM_SIMP_TAC[ROOT_UNITY_ZETA_POW_D; COMPLEX_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nome (&n) z pow (a * a * (d * d - 1)) * nome (&n) z pow (a * a) =
    nome (&n) z pow (n * n)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `a * a * (d * d - 1) + a * a = a * a * ((d * d - 1) + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `~(d * d = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(x = 0) ==> x - 1 + 1 = x`] THEN
    SUBST1_TAC(SYM(ASSUME `a * d = n:num`)) THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  SPEC_TAC(`klein_j((Cx(&a) * z + Cx(&(t * b))) / Cx(&d))`, `j:complex`) THEN
  SPEC_TAC(`nome (&n) z pow (n * n)`, `p3:complex`) THEN
  SPEC_TAC(`nome (&n) z pow (a * a)`, `p2:complex`) THEN
  SPEC_TAC(`nome (&n) z pow (a * a * (d * d - 1))`, `p1:complex`) THEN
  SPEC_TAC(`(cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow (a * b)`,
           `z2:complex`) THEN
  SPEC_TAC(`(cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow t) pow (a * b * (d - 1))`,
           `z1:complex`) THEN
  CONV_TAC COMPLEX_RING);;
the_interface := mf_zetaqseries_saved_interface;;
