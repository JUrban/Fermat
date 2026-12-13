(* ========================================================================= *)
(* Sturm's congruence theorem at level one. For f in M_k(SL2(Z)) and an      *)
(* integer m: if the coefficients a(n) with 12 n <= k are integer multiples  *)
(* of m, then so are all a(n) (STURM_ZMULTIPLE). No integrality of f is      *)
(* assumed. For integer coefficients this is the congruence form             *)
(*   (a n == 0) (mod m) for 12 n <= k  ==>  (a n == 0) (mod m) for all n     *)
(* (STURM_CONGRUENCE). For two forms of weight k with integer coefficients,  *)
(* a(n) == b(n) (mod m) for 12 n <= k implies it for all n                   *)
(* (STURM_CONGRUENCE_EQ). With m = 1, a form whose coefficients a(n),        *)
(* 12 n <= k, are integers has integer coefficients (LEVEL_ONE_INTEGRAL,     *)
(* LEVEL_ONE_ZQEXP); with m = 0 the theorem is the Sturm bound               *)
(* LEVEL_ONE_STURM.                                                          *)
(*                                                                           *)
(* zmultiple m x says that the complex number x is Cx(real_of_int(m * t))    *)
(* for an integer t. These are closed under sums, differences, finite sums   *)
(* and integer factors (ZMULTIPLE_ADD, ZMULTIPLE_SUB, ZMULTIPLE_VSUM,        *)
(* ZMULTIPLE_LMUL, ZMULTIPLE_RMUL_INTEGER), and                              *)
(* zmultiple m (Cx(real_of_int a)) is (a == 0) (mod m) (ZMULTIPLE_INT).      *)
(*                                                                           *)
(* The proof needs no integral basis: it is a strong induction on k that     *)
(* divides by Delta = q + ... once per step. For even k /= 2, g = E4^a E6^b  *)
(* with 4 a + 6 b = k is in M_k with constant term 1 and integer             *)
(* coefficients (EVEN_FOUR_SIX, LEVEL_ONE_UNIT_FORM). Then u = f - a(0) g is *)
(* a cusp form whose coefficients a(n) - a(0) a_g(n) are multiples of m for  *)
(* 12 n <= k, and the conclusion for u gives it for f (STURM_UNIT_REDUCE).   *)
(* For k < 12, u = 0; otherwise h = u/Delta is in M_(k-12) and               *)
(* a_u(n) = sum_(i<=n) tau(i) a_h(n-i). Since tau(0) = 0, tau(1) = 1 and tau *)
(* is integral, a_h(n) is a multiple of m for 12 n <= k - 12                 *)
(* (ZMULTIPLE_DELTA_DIV), so for all n by induction, and then so is a_u(n)   *)
(* (STURM_CUSP_STEP).                                                        *)
(*                                                                           *)
(* LEVEL_ONE_QCOEFF_SUBRING, after LEVEL_ONE_INTEGRAL: if f is in M_(12      *)
(* N)(SL2(Z)) and its coefficients a(n), n <= N, are in a subring R of the   *)
(* complex numbers (with 1, closed under +, * and negation), then all its    *)
(* coefficients are in R. The proof is the one of STURM_ZMULTIPLE with       *)
(* membership in R for zmultiple m, in the local lemmas QSR_FACTS,           *)
(* QSR_VSUM, QSR_DELTA_DIV, QSR_UNIT_REDUCE, QSR_CUSP_STEP and QSR_STURM.    *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 22 theorems of this file are kept.  *)

needs "FLT/mf_taurec.ml";;
let mf_sturmcong_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Complex numbers that are integer multiples of an integer m.               *)
(* ------------------------------------------------------------------------- *)

let zmultiple = new_definition
 `zmultiple (m:int) (x:complex) <=> ?t. x = Cx(real_of_int(m * t))`;;

let ZMULTIPLE_0 = prove
 (`!m. zmultiple m (Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[zmultiple] THEN EXISTS_TAC `&0:int` THEN
  REWRITE_TAC[INT_MUL_RZERO; int_of_num_th]);;

let ZMULTIPLE_ADD = prove
 (`!m x y. zmultiple m x /\ zmultiple m y ==> zmultiple m (x + y)`,
  REWRITE_TAC[zmultiple] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `t + t':int` THEN
  ASM_REWRITE_TAC[INT_ADD_LDISTRIB; int_add_th; CX_ADD]);;

let ZMULTIPLE_SUB = prove
 (`!m x y. zmultiple m x /\ zmultiple m y ==> zmultiple m (x - y)`,
  REWRITE_TAC[zmultiple] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `t - t':int` THEN
  ASM_REWRITE_TAC[INT_SUB_LDISTRIB; int_sub_th; CX_SUB]);;

let ZMULTIPLE_LMUL = prove
 (`!m a x. zmultiple m x ==> zmultiple m (Cx(real_of_int a) * x)`,
  REWRITE_TAC[zmultiple] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `a * t:int` THEN
  ASM_REWRITE_TAC[GSYM CX_MUL; GSYM int_mul_th] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;

let ZMULTIPLE_VSUM = prove
 (`!m (f:A->complex) s.
        FINITE s /\ (!i. i IN s ==> zmultiple m (f i))
        ==> zmultiple m (vsum s f)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; ZMULTIPLE_0];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    MATCH_MP_TAC ZMULTIPLE_ADD THEN ASM_MESON_TAC[IN_INSERT]]);;

let ZMULTIPLE_ONE = prove
 (`!x. zmultiple (&1) x <=> ?y. integer y /\ x = Cx y`,
  GEN_TAC THEN REWRITE_TAC[zmultiple; INT_MUL_LID] THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `real_of_int t` THEN
    ASM_REWRITE_TAC[INTEGER_REAL_OF_INT];
    STRIP_TAC THEN EXISTS_TAC `int_of_real y` THEN
    ASM_MESON_TAC[int_tybij]]);;

(* ------------------------------------------------------------------------- *)
(* Division by Delta = q + ... keeps multiples of m: if the products         *)
(* sum_(i<=n) tau(i) c(n-i) are multiples of m for n <= J, then c(n) is      *)
(* one for n < J.                                                            *)
(* ------------------------------------------------------------------------- *)

let ZMULTIPLE_DELTA_DIV = prove
 (`!m c J.
        (!n. n <= J ==> zmultiple m (vsum(0..n) (\i. rtau i * c(n - i))))
        ==> !n. n < J ==> zmultiple m (c n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `!n. n <= J ==> zmultiple m (vsum(0..n) (\i. rtau i * c(n - i)))` THEN
  DISCH_THEN(MP_TAC o SPEC `n + 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES;
           ARITH_RULE `1 <= n + 1`] THEN
  REWRITE_TAC[RTAU_0_1; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
              COMPLEX_MUL_LID; ADD_SUB; ARITH_RULE `1 + 1 = 2`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `zmultiple m (vsum(2..n+1) (\i. rtau i * c((n + 1) - i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZMULTIPLE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; TAUZ] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC ZMULTIPLE_LMUL THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c n = (c n + vsum(2..n+1) (\i. rtau i * c((n + 1) - i))) -
          vsum(2..n+1) (\i. rtau i * c((n + 1) - i))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[ZMULTIPLE_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* A form with constant term 1 and integer coefficients in each even weight  *)
(* k /= 2: E4^a E6^b with 4 a + 6 b = k.                                     *)
(* ------------------------------------------------------------------------- *)

let EVEN_FOUR_SIX = prove
 (`!k. EVEN k /\ ~(k = 2) ==> ?a b. k = 4 * a + 6 * b`,
  GEN_TAC THEN REWRITE_TAC[EVEN_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:num`) ASSUME_TAC) THEN
  DISJ_CASES_THEN (X_CHOOSE_TAC `d:num`)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS] (SPEC `c:num` EVEN_OR_ODD)) THENL
   [MAP_EVERY EXISTS_TAC [`d:num`; `0`] THEN ASM_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`d - 1`; `1`] THEN ASM_ARITH_TAC]);;

let QCOEFF_LEVEL_ONE_POW_0 = prove
 (`!k f n. modular_form k (group_carrier modular_group) f
           ==> qcoefficient (&1) (\z. f z pow n) 0 =
               qcoefficient (&1) f 0 pow n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[complex_pow] THEN SIMP_TAC[QCOEFF_CONST; REAL_LT_01];
    REWRITE_TAC[complex_pow] THEN
    MP_TAC(ISPECL [`k:num`; `n * k:num`; `f:complex->complex`;
                   `\z. (f:complex->complex) z pow n`]
           QCOEFF_LEVEL_ONE_MUL) THEN
    ASM_SIMP_TAC[MODULAR_FORM_POW] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_0]]);;

let ZQEXP_ONE = prove
 (`zqexp (\z. Cx(&1))`,
  MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `\n. if n = 0 then Cx(&1) else Cx(&0)` THEN
  REWRITE_TAC[SUMS_QNOME_CONST] THEN GEN_TAC THEN
  COND_CASES_TAC THENL [EXISTS_TAC `&1`; EXISTS_TAC `&0`] THEN
  REWRITE_TAC[INTEGER_CLOSED]);;

let ZQEXP_POW = prove
 (`!f n. zqexp f ==> zqexp (\z. f z pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow; ZQEXP_ONE] THEN
  MATCH_MP_TAC ZQEXP_MUL THEN ASM_REWRITE_TAC[ETA_AX]);;

let LEVEL_ONE_UNIT_FORM = prove
 (`!k. EVEN k /\ ~(k = 2)
       ==> ?g. modular_form k (group_carrier modular_group) g /\
           qcoefficient (&1) g 0 = Cx(&1) /\
               !n. ?x. integer x /\ qcoefficient (&1) g n = Cx x`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EVEN_FOUR_SIX) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `modular_form 4 (group_carrier modular_group) (eisenstein_e 4) /\
       modular_form 6 (group_carrier modular_group) (eisenstein_e 6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`4`; `group_carrier modular_group`; `eisenstein_e 4`; `a:num`]
         MODULAR_FORM_POW) THEN
  MP_TAC(ISPECL [`6`; `group_carrier modular_group`; `eisenstein_e 6`; `b:num`]
         MODULAR_FORM_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `4 * a + 6 * b = a * 4 + b * 6` SUBST1_TAC THENL
     [ARITH_TAC; MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`a * 4`; `b * 6`; `\z. eisenstein_e 4 z pow a`;
                   `\z. eisenstein_e 6 z pow b`] QCOEFF_LEVEL_ONE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_0] THEN
    MP_TAC(ISPECL [`4`; `eisenstein_e 4`; `a:num`] QCOEFF_LEVEL_ONE_POW_0) THEN
    MP_TAC(ISPECL [`6`; `eisenstein_e 6`; `b:num`] QCOEFF_LEVEL_ONE_POW_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SIMP_TAC[QCOEFF_EISNORM; ARITH; EISNCOEFF_0] THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID];
    MATCH_MP_TAC ZQEXP_QCOEFF THEN MATCH_MP_TAC ZQEXP_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC ZQEXP_POW THEN
    REWRITE_TAC[ZQEXP_EISNORM_4; ZQEXP_EISNORM_6; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Sturm's theorem: the coefficients a(n) with 12 n <= k decide whether all  *)
(* the coefficients of a form of weight k are multiples of m.                *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_QCOEFF_SUBRING =
  let QSR_FACTS = prove
   (`!R. Cx(&1) IN R /\
         (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
         (!x. x IN R ==> --x IN R)
         ==> Cx(&0) IN R /\
             (!x y. x IN R /\ y IN R ==> x + y IN R) /\
             (!x y. x IN R /\ y IN R ==> x - y IN R) /\
             (!x y. x IN R /\ y IN R ==> x * y IN R) /\
             (!a. Cx(real_of_int a) IN R) /\
             (!x. integer x ==> Cx x IN R)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x y. x IN (R:complex->bool) /\ y IN R ==> x + y IN R) /\
      (!x y. x IN R /\ y IN R ==> x * y IN R)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&0) IN R` ASSUME_TAC THENL
     [SUBGOAL_THEN `Cx(&0) = Cx(&1) + --Cx(&1)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN (R:complex->bool) /\ y IN R ==> x - y IN R`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[complex_sub]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. Cx(&n) IN R` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. integer x ==> Cx x IN R` ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_CASES] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[CX_NEG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_REAL_OF_INT]) in
  let QSR_VSUM = prove
   (`!R (f:A->complex).
          Cx(&0) IN R /\ (!x y. x IN R /\ y IN R ==> x + y IN R)
          ==> !s. FINITE s /\ (!i. i IN s ==> f i IN R) ==> vsum s f IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
      ASM_MESON_TAC[IN_INSERT]]) in
  let QSR_DELTA_DIV = prove
   (`!R c J.
          Cx(&1) IN R /\
          (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
          (!x. x IN R ==> --x IN R) /\
          (!n. n <= J ==> vsum(0..n) (\i. rtau i * c(n - i)) IN R)
          ==> !n. n < J ==> c n IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QSR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!n. n <= J ==> vsum(0..n) (\i. rtau i * c(n - i)) IN R` THEN
    DISCH_THEN(MP_TAC o SPEC `n + 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES;
             ARITH_RULE `1 <= n + 1`] THEN
    REWRITE_TAC[RTAU_0_1; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_MUL_LID; ADD_SUB; ARITH_RULE `1 + 1 = 2`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `vsum(2..n+1) (\i. rtau i * c((n + 1) - i)) IN R`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:complex->bool`; `\i. rtau i * c((n + 1) - i)`]
             QSR_VSUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; TAUZ] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(c:num->complex)((n + 1) - i) IN R`
      (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `c n = (c n + vsum(2..n+1) (\i. rtau i * c((n + 1) - i))) -
            vsum(2..n+1) (\i. rtau i * c((n + 1) - i))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]]) in
  let QSR_UNIT_REDUCE = prove
   (`!R k f g.
          Cx(&1) IN R /\
          (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
          (!x. x IN R ==> --x IN R) /\
          modular_form k (group_carrier modular_group) f /\
              modular_form k (group_carrier modular_group) g /\
          qcoefficient (&1) g 0 = Cx(&1) /\
          (!n. ?x. integer x /\ qcoefficient (&1) g n = Cx x) /\
          (!n. 12 * n <= k ==> qcoefficient (&1) f n IN R)
          ==> cusp_form k (group_carrier modular_group)
              (\z. f z - qcoefficient (&1) f 0 * g z) /\
              (!n. 12 * n <= k
                   ==> qcoefficient (&1)
                       (\z. f z - qcoefficient (&1) f 0 * g z) n IN R) /\
              ((!n. qcoefficient (&1) (\z. f z - qcoefficient (&1) f 0 * g z) n
                IN R)
               ==> !n. qcoefficient (&1) f n IN R)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QSR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `modular_form k (group_carrier modular_group)
        (\z. f z - qcoefficient (&1) f 0 * g z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_SUB THEN ASM_SIMP_TAC[MODULAR_FORM_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. f z - qcoefficient (&1) f 0 * g z) =
      \n. qcoefficient (&1) f n -
          qcoefficient (&1) f 0 * qcoefficient (&1) g n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `f:complex->complex`;
                     `\z. qcoefficient (&1) f 0 * (g:complex->complex) z`]
             QCOEFF_LEVEL_ONE_SUB) THEN
      ASM_SIMP_TAC[MODULAR_FORM_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:num`; `qcoefficient (&1) f 0`; `g:complex->complex`]
             QCOEFF_LEVEL_ONE_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. qcoefficient (&1) f 0 * qcoefficient (&1) g n IN R`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LE_0; MULT_CLAUSES];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FORM_LEVEL_ONE_CUSP] THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN
       `qcoefficient (&1) f n =
        (qcoefficient (&1) f n - qcoefficient (&1) f 0 * qcoefficient (&1) g n)
            +
        qcoefficient (&1) f 0 * qcoefficient (&1) g n`
      SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]]]) in
  let QSR_CUSP_STEP = prove
   (`!R k u.
          Cx(&1) IN R /\
          (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
          (!x. x IN R ==> --x IN R) /\
          cusp_form k (group_carrier modular_group) u /\ 12 <= k /\
          (!n. 12 * n <= k ==> qcoefficient (&1) u n IN R) /\
          (!h. modular_form (k - 12) (group_carrier modular_group) h /\
               (!n. 12 * n <= k - 12 ==> qcoefficient (&1) h n IN R)
               ==> !n. qcoefficient (&1) h n IN R)
          ==> !n. qcoefficient (&1) u n IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QSR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `modular_form (k - 12) (group_carrier modular_group)
        (\z. u z / modular_discriminant z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_DIV_DELTA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) u =
      \n. vsum(0..n)
          (\i. rtau i *
           qcoefficient (&1) (\z. u z / modular_discriminant z) (n - i))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `qcoefficient (&1) u =
           qcoefficient (&1)
               (\z. modular_discriminant z *
                (\z. u z / modular_discriminant z) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`12`; `k - 12`; `modular_discriminant`;
                     `\z. (u:complex->complex) z / modular_discriminant z`]
             QCOEFF_LEVEL_ONE_MUL) THEN
      ASM_REWRITE_TAC[MODULAR_FORM_DELTA] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[rtau];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. qcoefficient (&1) (\z. u z / modular_discriminant z) n IN
        R`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:complex->bool`;
                     `qcoefficient (&1)
                         (\z. (u:complex->complex) z /
                          modular_discriminant z)`;
                     `k DIV 12`] QSR_DELTA_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        UNDISCH_TAC `!n. 12 * n <= k ==> qcoefficient (&1) u n IN R` THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        UNDISCH_TAC `j <= k DIV 12` THEN SIMP_TAC[LE_RDIV_EQ; ARITH_EQ];
        DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[ARITH_RULE `n < m <=> n + 1 <= m`] THEN
        SIMP_TAC[LE_RDIV_EQ; ARITH_EQ] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MP_TAC(ISPECL
      [`R:complex->bool`;
       `\i. rtau i *
            qcoefficient (&1)
                (\z. (u:complex->complex) z / modular_discriminant z) (n - i)`]
      QSR_VSUM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; TAUZ] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[]) in
  let QSR_STURM = prove
   (`!R. Cx(&1) IN R /\
         (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
         (!x. x IN R ==> --x IN R)
         ==> !k f. modular_form k (group_carrier modular_group) f /\
                   (!n. 12 * n <= k ==> qcoefficient (&1) f n IN R)
                   ==> !n. qcoefficient (&1) f n IN R`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QSR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN
    ASM_CASES_TAC `ODD k \/ k = 2` THENL
     [SUBGOAL_THEN `!z. z IN upper_halfplane ==> f z = Cx(&0)` MP_TAC THENL
       [UNDISCH_TAC `modular_form k (group_carrier modular_group) f` THEN
        UNDISCH_TAC `ODD k \/ k = 2` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
        DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC) THEN DISCH_TAC THEN
        ASM_MESON_TAC[MODULAR_FORM_LEVEL_ONE_ODD; MODULAR_FORM_WEIGHT_TWO];
        DISCH_THEN(fun th ->
                   REWRITE_TAC[MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE
                               th])] THEN
      ASM_SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID];
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[DE_MORGAN_THM; NOT_ODD])] THEN
    MP_TAC(SPEC `k:num` LEVEL_ONE_UNIT_FORM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:complex->bool`; `k:num`; `f:complex->complex`;
                   `g:complex->complex`] QSR_UNIT_REDUCE) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`\z. (f:complex->complex) z - qcoefficient (&1) f 0 * g z`,
             `u:complex->complex`) THEN
    X_GEN_TAC `u:complex->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_CASES_TAC `k < 12` THENL
     [MP_TAC(ISPECL [`k:num`; `u:complex->complex`]
             CUSP_FORM_LEVEL_ONE_SMALL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
                 REWRITE_TAC[MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE th])
                 THEN
      ASM_SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `k - 12 < k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC QSR_CUSP_STEP THEN EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN ASM_MESON_TAC[]) in
  prove
   (`!N f (R:complex->bool).
          modular_form (12 * N) (group_carrier modular_group) f /\
          Cx(&1) IN R /\
          (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
          (!x. x IN R ==> --x IN R) /\
          (!n. n <= N ==> qcoefficient (&1) f n IN R)
          ==> !n. qcoefficient (&1) f n IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QSR_STURM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `12 * N` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL; ARITH_EQ]);;
the_interface := mf_sturmcong_saved_interface;;
