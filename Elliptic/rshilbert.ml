(* ========================================================================= *)
(* Hilbert irreducibility along progressions for psi_3 of the                *)
(* Rubin-Silverberg family.                                                  *)
(*                                                                           *)
(*   van der Waerden's theorem (VAN_DER_WAERDEN), by colour focusing         *)
(*   real approximants at infinity of the roots of the weighted quartic      *)
(*   3x^4 + 6a(t)x^2 + 12b(t)x - a(t)^2 with separable leading form: fixed   *)
(*   polynomials of degree <= 10, rational when their leading coefficient is *)
(*   (PSI3_REAL_BRANCHES; a Newton recursion and polynomial estimates)       *)
(*   the specialization statement (PSI3_SPECIALIZATION_NO_ROOT): if psi_3 of *)
(*   the rational family has no polynomial root, then along every            *)
(*   progression t = M m there are arbitrarily large m with no rational root *)
(*   (rational approximants give polynomial roots; irrational ones fail      *)
(*   along 11-term progressions by the tenth finite difference; van der      *)
(*   Waerden)                                                                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecthreefive.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rshilbert_iface = !the_interface;;
let ellport_rshilbert_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* van der Waerden's theorem.                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Packing a pattern of L colours < r into one colour < R.                   *)
(* ------------------------------------------------------------------------- *)

let VDW_DIVMOD_EQ = prove
 (`!R a b a' b':num.
        a < R /\ a' < R /\ a + R * b = a' + R * b' ==> a = a' /\ b = b'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b * R + a:num`; `R:num`; `b:num`; `a:num`]
    DIVMOD_UNIQ) THEN
  MP_TAC(SPECL [`b' * R + a':num`; `R:num`; `b':num`; `a':num`]
    DIVMOD_UNIQ) THEN
  SUBGOAL_THEN `b * R + a = b' * R + a':num` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  MESON_TAC[]);;

let VDW_CODE = prove
 (`!r L. ?R. !p:num->num->num.
        (!x j. p x j < r)
        ==> ?g:num->num.
              (!x. g x < R) /\
              (!x y. g x = g y ==> !j. j < L ==> p x j = p y j)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `1` THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `\x:num. 0` THEN REWRITE_TAC[LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `R:num`) THEN
  EXISTS_TAC `R * r:num` THEN X_GEN_TAC `p:num->num->num` THEN
  DISCH_THEN(LABEL_TAC "pr") THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num->num->num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "gr") (LABEL_TAC "gi"))) THEN
  EXISTS_TAC `\x. (g:num->num) x + R * (p:num->num->num) x L` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:num` THEN
    SUBGOAL_THEN `R * ((p:num->num->num) x L + 1) <= R * r` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      USE_THEN "pr" (MP_TAC o SPECL [`x:num`; `L:num`]) THEN ARITH_TAC;
      USE_THEN "gr" (MP_TAC o SPEC `x:num`) THEN ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`R:num`; `(g:num->num) x`; `(p:num->num->num) x L`;
                  `(g:num->num) y`; `(p:num->num->num) y L`]
      VDW_DIVMOD_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[LT] THEN
    STRIP_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An injective self-map of {i | i < r} is onto.                             *)
(* ------------------------------------------------------------------------- *)

let VDW_PIGEON = prove
 (`!r h:num->num.
        (!i. i < r ==> h i < r) /\
        (!i i'. i < r /\ i' < r /\ h i = h i' ==> i = i')
        ==> !y. y < r ==> ?i. i < r /\ h i = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{i:num | i < r}`; `h:num->num`]
    SURJECTIVE_IFF_INJECTIVE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Colour focusing.                                                          *)
(* ------------------------------------------------------------------------- *)

let VDW_FOCUS = prove
 (`!k r. 1 <= k /\
         (!r'. ?w. !c:num->num.
                 (!i. c i < r')
                 ==> ?a d. 0 < d /\ a + k * d <= w /\
                           !j. j < k ==> c(a + j * d) = c a)
         ==> !s. ?n. !c:num->num.
               (!i. c i < r)
               ==> (?a d. 0 < d /\ a + (k + 1) * d <= n /\
                          !j. j < k + 1 ==> c(a + j * d) = c a) \/
                   (?f p q.
                      f < n /\
                      (!i:num. i < s
                           ==> 0 < q i /\ p i + k * q i = f /\
                               !j. j < k ==> c(p i + j * q i) = c(p i)) /\
                      (!i i'. i < s /\ i' < s /\ c(p i) = c(p i')
                              ==> i = i'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vdw")) THEN
  SUBGOAL_THEN `!x:num. x <= k * x` (LABEL_TAC "kx") THENL
   [GEN_TAC THEN MP_TAC(SPECL [`1`; `k:num`; `x:num`] LE_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `1` THEN REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `\i:num. 0`; `\i:num. 1`] THEN
    REWRITE_TAC[LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `N:num` (LABEL_TAC "foc")) THEN
  MP_TAC(SPECL [`r:num`; `2 * N:num`] VDW_CODE) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num` (LABEL_TAC "code")) THEN
  USE_THEN "vdw" (X_CHOOSE_THEN `M:num` (LABEL_TAC "mm") o SPEC `R:num`) THEN
  EXISTS_TAC `2 * N * (M + 1):num` THEN
  X_GEN_TAC `c:num->num` THEN DISCH_THEN(LABEL_TAC "cr") THEN
  REMOVE_THEN "code" (MP_TAC o SPEC `\x j. (c:num->num)(2 * N * x + j)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "gr") (LABEL_TAC "gi"))) THEN
  REMOVE_THEN "mm" (MP_TAC o SPEC `g:num->num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `D:num`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gap"))))) THEN
  SUBGOAL_THEN
   `!j l. j < k /\ l < 2 * N
          ==> (c:num->num)(2 * N * (b + j * D) + l) = c(2 * N * b + l)`
  (LABEL_TAC "blk") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:num->num)(b + j * D) = g b` MP_TAC THENL
     [USE_THEN "gap" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "gi" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * N * b <= 2 * N * (M:num) /\
                2 * N * (b + k * D) <= 2 * N * (M:num)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "foc" (MP_TAC o SPEC `\x. (c:num->num)(2 * N * b + x)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)) THEN
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`2 * N * b + a:num`; `d:num`] THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num` (X_CHOOSE_THEN `p:num->num`
    (X_CHOOSE_THEN `q:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "dis")))))) THEN
  ASM_CASES_TAC
   `?i:num. i < s /\
            (c:num->num)(2 * N * b + f) = c(2 * N * b + (p:num->num) i)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "pq" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))) THEN
    DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`2 * N * b + (p:num->num) i`; `(q:num->num) i`] THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN CONJ_TAC THENL
     [USE_THEN "kx" (MP_TAC o SPEC `(q:num->num) i`) THEN ASM_ARITH_TAC;
      X_GEN_TAC `j:num` THEN
      REWRITE_TAC[ARITH_RULE `j < k + 1 <=> j < k \/ j = k`] THEN
      STRIP_TAC THENL
       [USE_THEN "mono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "nf" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`2 * N * (b + k * D) + f:num`;
    `\i:num. if i < s then 2 * N * b + (p:num->num) i else 2 * N * b + f`;
    `\i:num. if i < s then (q:num->num) i + 2 * N * D else 2 * N * D`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `i:num < s` THEN ASM_REWRITE_TAC[] THENL
     [REMOVE_THEN "pq" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))) THEN
      REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        ASM_ARITH_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `(c:num->num)(2 * N * (b + j * D) + (p:num->num) i + j * q i)` THEN
        CONJ_TAC THENL [AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `(c:num->num)(2 * N * b + (p:num->num) i + j * q i)` THEN
        CONJ_TAC THENL
         [USE_THEN "blk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(SPECL [`j:num`; `k:num`; `(q:num->num) i`]
            LE_MULT_RCANCEL) THEN
          ASM_ARITH_TAC;
          USE_THEN "mono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[LT_MULT] THEN ASM_ARITH_TAC;
        ARITH_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS `(c:num->num)(2 * N * (b + j * D) + f)` THEN
        CONJ_TAC THENL [AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
        USE_THEN "blk" MATCH_MP_TAC THEN ASM_ARITH_TAC]];
    MAP_EVERY X_GEN_TAC [`i:num`; `i':num`] THEN REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `i:num < s` THEN ASM_CASES_TAC `i':num < s` THEN
    ASM_REWRITE_TAC[] THENL
     [REMOVE_THEN "dis" (MP_TAC o SPECL [`i:num`; `i':num`]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
      REMOVE_THEN "nf" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
      REMOVE_THEN "nf" (MP_TAC o SPEC `i':num`) THEN ASM_REWRITE_TAC[];
      MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let VAN_DER_WAERDEN_BOUND = prove
 (`!k r. ?w. !c:num->num.
        (!i. c i < r)
        ==> ?a d. 0 < d /\ a + k * d <= w /\
                  !j. j < k ==> c(a + j * d) = c a`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `1`] THEN REWRITE_TAC[LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN EXISTS_TAC `1` THEN
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`0`; `1`] THEN
    REWRITE_TAC[ARITH_RULE `j < SUC 0 <=> j = 0`] THEN
    SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  X_GEN_TAC `r:num` THEN
  MP_TAC(SPECL [`k:num`; `r:num`] VDW_FOCUS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `r:num`) THEN
  EXISTS_TAC `2 * n:num` THEN X_GEN_TAC `c:num->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num->num`) THEN ASM_REWRITE_TAC[ADD1] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [MESON_TAC[ARITH_RULE `x <= n ==> x <= 2 * n`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num` (X_CHOOSE_THEN `p:num->num`
    (X_CHOOSE_THEN `q:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "dis")))))) THEN
  MP_TAC(SPECL [`r:num`; `\i. (c:num->num)((p:num->num) i)`] VDW_PIGEON) THEN
  REMOVE_THEN "dis" (fun th -> ASM_REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `(c:num->num) f`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "pq" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))) THEN
  MAP_EVERY EXISTS_TAC [`(p:num->num) i`; `(q:num->num) i`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`1`; `k:num`; `(q:num->num) i`] LE_MULT_RCANCEL) THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN
    REWRITE_TAC[ARITH_RULE `j < k + 1 <=> j < k \/ j = k`] THEN
    STRIP_TAC THENL
     [USE_THEN "mono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Real approximants at infinity.                                            *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* APX part 1: polynomials of bounded degree in t with coefficients in a    *)
(* subfield predicate R (deg n f: f t = sum(0..n) c_i t^i, all c_i in R).    *)
(* ========================================================================= *)

let APX_R_CLOSED = prove
 (`!R. (!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
       (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
       (!x. R x ==> R(inv x))
       ==> (!x y. R x /\ R y ==> R(x - y)) /\
           (!x y. R x /\ R y ==> R(x / y)) /\
           (!n x. R x ==> R(x pow n))`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[real_sub];
    ASM_SIMP_TAC[real_div];
    INDUCT_TAC THEN ASM_SIMP_TAC[real_pow]]);;

let APX_DEG_CONST = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !c. R c ==> deg 0 (\t. c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `\i:num. (c:real)` THEN
  ASM_REWRITE_TAC[SUM_SING_NUMSEG; real_pow; REAL_MUL_RID]);;

let APX_DEG_MONO = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !m n f. deg m f /\ m <= n ==> deg n f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) MP_TAC) THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` SUBST1_TAC) THEN
  EXISTS_TAC `\i. if i <= m then (c:num->real) i else &0` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP SUM_ADD_SPLIT (SPEC `m + 1` LE_0)] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b /\ c = &0 ==> a = b + c`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[];
    MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `m + 1 <= i ==> ~(i <= m)`; REAL_MUL_LZERO]]);;

let APX_DEG_ADD = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !n f g. deg n f /\ deg n g ==> deg n (\t. f t + g t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `c:num->real`) (X_CHOOSE_TAC `d:num->real`)) THEN
  EXISTS_TAC `\i. (c:num->real) i + d i` THEN
  ASM_SIMP_TAC[SUM_ADD_NUMSEG; REAL_ADD_RDISTRIB]);;

let APX_DEG_NEG = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !n f. deg n f ==> deg n (\t. --(f t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `c:num->real`) THEN
  EXISTS_TAC `\i. --((c:num->real) i)` THEN
  ASM_SIMP_TAC[SUM_NEG; REAL_MUL_LNEG]);;

let APX_DEG_SUB = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !n f g. deg n f /\ deg n g ==> deg n (\t. f t - g t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP APX_R_CLOSED (CONJUNCT1 th))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `c:num->real`) (X_CHOOSE_TAC `d:num->real`)) THEN
  EXISTS_TAC `\i. (c:num->real) i - d i` THEN
  ASM_SIMP_TAC[SUM_SUB_NUMSEG; REAL_SUB_RDISTRIB]);;

let APX_DEG_CMUL = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !n a f. R a /\ deg n f ==> deg n (\t. a * f t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:num->real`)) THEN
  EXISTS_TAC `\i. (a:real) * (c:num->real) i` THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; REAL_MUL_ASSOC]);;

let APX_DEG_SHIFT1 = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !n f. deg n f ==> deg (n + 1) (\t. t * f t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i = 0 then &0 else (c:num->real)(i - 1)` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV
   [MATCH_MP SUM_CLAUSES_LEFT (SPEC `n + 1` LE_0)] THEN
  REWRITE_TAC[SUM_OFFSET; ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  REWRITE_TAC[GSYM ADD1; real_pow] THEN REPEAT STRIP_TAC THEN
  REAL_ARITH_TAC);;

let APX_DEG_SHIFT = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !k n f. deg n f ==> deg (n + k) (\t. t pow k * f t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP APX_DEG_SHIFT1) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[real_pow; REAL_MUL_LID; ADD_CLAUSES; ETA_AX]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[real_pow] THEN
  REWRITE_TAC[ADD_CLAUSES; ADD1; REAL_MUL_ASSOC]);;

let APX_DEG_SUM = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !N (h:num->real->real) m.
            (!i. i <= m ==> deg N (h i))
            ==> deg N (\t. sum(0..m) (\i. h i t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP APX_DEG_ADD) THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SUM_SING_NUMSEG; LE; ETA_AX] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[LE];
    REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[LE_REFL]]);;

let APX_DEG_MUL = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !m n f g. deg m f /\ deg n g ==> deg (m + n) (\t. f t * g t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun fd ->
   let sum_rule = MATCH_MP APX_DEG_SUM fd
   and shift_rule = MATCH_MP APX_DEG_SHIFT fd
   and cmul_rule = MATCH_MP APX_DEG_CMUL fd
   and mono_rule = MATCH_MP APX_DEG_MONO fd in
   REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
   GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 fd] THEN
   DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN
    `(\t. (f:real->real) t * g t) =
     (\t. sum(0..m) (\i. (c:num->real) i * (t pow i * g t)))`
   SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
     ASM_REWRITE_TAC[GSYM SUM_RMUL; REAL_MUL_ASSOC];
     ALL_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL
    [`m + n:num`; `\i t. (c:num->real) i * (t pow i * (g:real->real) t)`;
     `m:num`] sum_rule)) THEN
   DISCH_THEN MATCH_MP_TAC THEN
   X_GEN_TAC `i:num` THEN DISCH_TAC THEN
   MATCH_MP_TAC mono_rule THEN EXISTS_TAC `n + i:num` THEN
   CONJ_TAC THENL [ALL_TAC; UNDISCH_TAC `i:num <= m` THEN ARITH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL
    [`n + i:num`; `(c:num->real) i`; `\t. t pow i * (g:real->real) t`]
    cmul_rule)) THEN
   DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
    [FIRST_ASSUM(ACCEPT_TAC o SPEC `i:num`);
     MATCH_MP_TAC shift_rule THEN FIRST_ASSUM ACCEPT_TAC]));;

let APX_DEG_POW = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !k m f. deg m f ==> deg (m * k) (\t. f t pow k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun fd ->
   let mul_rule = MATCH_MP APX_DEG_MUL fd
   and const_rule = MATCH_MP APX_DEG_CONST fd in
   INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
    [REWRITE_TAC[real_pow; MULT_CLAUSES] THEN MATCH_MP_TAC const_rule THEN
     ACCEPT_TAC(SPEC `1` (CONJUNCT1(CONJUNCT1 fd)));
     REWRITE_TAC[real_pow; MULT_CLAUSES] THEN
     MP_TAC(BETA_RULE(ISPECL
      [`m:num`; `m * k:num`; `f:real->real`; `\t. (f:real->real) t pow k`]
      mul_rule)) THEN
     DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]));;

let APX_DEG_TPOW = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !k. deg k (\t. t pow k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(fun fd ->
   MP_TAC(BETA_RULE(ISPECL [`k:num`; `0`; `\t:real. &1`]
     (MATCH_MP APX_DEG_SHIFT fd))) THEN
   REWRITE_TAC[ADD_CLAUSES; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
   MATCH_MP_TAC(MATCH_MP APX_DEG_CONST fd) THEN
   ACCEPT_TAC(SPEC `1` (CONJUNCT1(CONJUNCT1 fd)))));;

let APX_DEG_TOP = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !m n f. deg m f
                 ==> m = n + 1
                 ==> ?a. R a /\ deg n (\t. f t - a * t pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  EXISTS_TAC `(c:num->real)(n + 1)` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `c:num->real` THEN
  ASM_REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; LE_0] THEN
  REAL_ARITH_TAC);;

let APX_DEG_POLY = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !n c. (!i. R(c i)) ==> deg n (\t. sum(0..n) (\i. c i * t pow i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `c:num->real` THEN ASM_REWRITE_TAC[]);;

let APX_DEG_MAX = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> (!m n f g. deg m f /\ deg n g ==> deg (MAX m n) (\t. f t + g t)) /\
         (!m n f g. deg m f /\ deg n g ==> deg (MAX m n) (\t. f t - g t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun fd ->
   let add_rule = MATCH_MP APX_DEG_ADD fd
   and sub_rule = MATCH_MP APX_DEG_SUB fd
   and mono_rule = MATCH_MP APX_DEG_MONO fd in
   let tac = CONJ_TAC THEN MATCH_MP_TAC mono_rule THENL
    [EXISTS_TAC `m:num`; EXISTS_TAC `n:num`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ARITH_TAC in
   CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
    [MATCH_MP_TAC add_rule THEN tac; MATCH_MP_TAC sub_rule THEN tac]));;

let APX_DEG_RULES = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> (!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
         (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
         (!x. R x ==> R(inv x)) /\
         (!x y. R x /\ R y ==> R(x - y)) /\
         (!x y. R x /\ R y ==> R(x / y)) /\
         (!n x. R x ==> R(x pow n)) /\
         (!c. R c ==> deg 0 (\t. c)) /\
         (!k. deg k (\t. t pow k)) /\
         deg 1 (\t. t) /\
         (!m n f g. deg m f /\ deg n g ==> deg (MAX m n) (\t. f t + g t)) /\
         (!m n f g. deg m f /\ deg n g ==> deg (MAX m n) (\t. f t - g t)) /\
         (!n f. deg n f ==> deg n (\t. --(f t))) /\
         (!m n f g. deg m f /\ deg n g ==> deg (m + n) (\t. f t * g t)) /\
         (!k m f. deg m f ==> deg (m * k) (\t. f t pow k)) /\
         (!m n f. deg m f /\ m <= n ==> deg n f) /\
         (!n f g. deg n f /\ deg n g ==> deg n (\t. f t + g t)) /\
         (!n f g. deg n f /\ deg n g ==> deg n (\t. f t - g t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun fd ->
   let ths = CONJUNCTS(CONJUNCT1 fd) @
             CONJUNCTS(MATCH_MP APX_R_CLOSED (CONJUNCT1 fd)) @
             CONJUNCTS(MATCH_MP APX_DEG_MAX fd) @
             [MATCH_MP APX_DEG_CONST fd; MATCH_MP APX_DEG_TPOW fd;
              REWRITE_RULE[REAL_POW_1] (SPEC `1` (MATCH_MP APX_DEG_TPOW fd));
              MATCH_MP APX_DEG_NEG fd; MATCH_MP APX_DEG_MUL fd;
              MATCH_MP APX_DEG_POW fd; MATCH_MP APX_DEG_MONO fd;
              MATCH_MP APX_DEG_ADD fd; MATCH_MP APX_DEG_SUB fd] in
   REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC ths)));;

(* ------------------------------------------------------------------------- *)
(* APX_DEG_TAC proves goals deg n (\t. e) for polynomial expressions e in t, *)
(* given an assumption FP R /\ DD R deg (the antecedent of APX_DEG_RULES),   *)
(* assumptions R x for the constants and deg d f (or deg d (\t. e')) for the *)
(* atoms; APX_R_TAC proves R e for expressions built from R-constants.       *)
(* ------------------------------------------------------------------------- *)

let apx_is_bin s tm =
  match tm with Comb(Comb(Const(s',_),_),_) -> s' = s | _ -> false;;

let apx_is_un s tm =
  match tm with Comb(Const(s',_),_) -> s' = s | _ -> false;;

let apx_dest_deg tm =
  let l,f = dest_comb tm in let d,n = dest_comb l in d,n,f;;

let apx_rules asl =
  let fd = find (can (MATCH_MP APX_DEG_RULES)) (map snd asl) in
  CONJUNCTS(MATCH_MP APX_DEG_RULES fd);;

let apx_r_prove rules asms =
  let rl n = el n rules in
  let rv = rator(concl(SPEC `0` (rl 0))) in
  let rec r_prove tm =
    let goal = mk_comb(rv,tm) in
    try find (fun th -> aconv (concl th) goal) asms with Failure _ ->
    try tryfind (fun th -> PART_MATCH I th goal) asms with Failure _ ->
    if is_comb tm && rator tm = `real_of_num` then SPEC (rand tm) (rl 0)
    else if apx_is_bin "real_add" tm then
      MATCH_MP (rl 1) (CONJ (r_prove(lhand tm)) (r_prove(rand tm)))
    else if apx_is_bin "real_mul" tm then
      MATCH_MP (rl 2) (CONJ (r_prove(lhand tm)) (r_prove(rand tm)))
    else if apx_is_un "real_neg" tm then MATCH_MP (rl 3) (r_prove(rand tm))
    else if apx_is_un "real_inv" tm then MATCH_MP (rl 4) (r_prove(rand tm))
    else if apx_is_bin "real_sub" tm then
      MATCH_MP (rl 5) (CONJ (r_prove(lhand tm)) (r_prove(rand tm)))
    else if apx_is_bin "real_div" tm then
      MATCH_MP (rl 6) (CONJ (r_prove(lhand tm)) (r_prove(rand tm)))
    else if apx_is_bin "real_pow" tm then
      MATCH_MP (SPEC (rand tm) (rl 7)) (r_prove(lhand tm))
    else failwith ("APX_R_TAC: no fact for " ^ string_of_term tm) in
  r_prove;;

let APX_R_TAC : tactic =
  fun (asl,w) ->
    let rules = apx_rules asl in
    ACCEPT_TAC (apx_r_prove rules (map snd asl) (rand w)) (asl,w);;

let APX_DEG_TAC : tactic =
  let degnorm =
    RATOR_CONV(RAND_CONV(REWRITE_CONV[ADD_CLAUSES; MULT_CLAUSES] THENC
                         NUM_REDUCE_CONV)) in
  let beta2 = RAND_CONV(ABS_CONV(BINOP_CONV(TRY_CONV BETA_CONV))) in
  let beta1 = RAND_CONV(ABS_CONV(RAND_CONV(TRY_CONV BETA_CONV))) in
  let betap = RAND_CONV(ABS_CONV(LAND_CONV(TRY_CONV BETA_CONV))) in
  fun (asl,w) ->
    let asms = map snd asl in
    let rules = apx_rules asl in
    let rl n = el n rules in
    let r_prove = apx_r_prove rules asms in
    let dv = rator(rator(concl(SPEC `0` (rl 9)))) in
    let is_deg_of f th =
      try let d,_,f' = apx_dest_deg(concl th) in d = dv && aconv f f'
      with Failure _ -> false in
    let rec deg_of t tm =
      let lam = mk_abs(t,tm) in
      try find (is_deg_of lam) asms with Failure _ ->
      if not(vfree_in t tm) then MATCH_MP (rl 8) (r_prove tm)
      else if tm = t then rl 10
      else if apx_is_bin "real_pow" tm && lhand tm = t &&
              not(vfree_in t (rand tm))
      then SPEC (rand tm) (rl 9)
      else if apx_is_bin "real_add" tm then
        CONV_RULE (beta2 THENC degnorm)
          (MATCH_MP (rl 11) (CONJ (deg_of t (lhand tm)) (deg_of t (rand tm))))
      else if apx_is_bin "real_sub" tm then
        CONV_RULE (beta2 THENC degnorm)
          (MATCH_MP (rl 12) (CONJ (deg_of t (lhand tm)) (deg_of t (rand tm))))
      else if apx_is_un "real_neg" tm then
        CONV_RULE (beta1 THENC degnorm) (MATCH_MP (rl 13) (deg_of t (rand tm)))
      else if apx_is_bin "real_mul" tm then
        CONV_RULE (beta2 THENC degnorm)
          (MATCH_MP (rl 14) (CONJ (deg_of t (lhand tm)) (deg_of t (rand tm))))
      else if apx_is_bin "real_pow" tm && not(vfree_in t (rand tm)) then
        CONV_RULE (betap THENC degnorm)
          (SPEC (rand tm) (MATCH_MP (rl 15) (deg_of t (lhand tm))))
      else if is_comb tm && rand tm = t && is_var(rator tm) then
        let f = rator tm in
        let th = find (is_deg_of f) asms in
        EQ_MP (AP_TERM (rator(concl th)) (SYM(ETA_CONV lam))) th
      else failwith ("APX_DEG_TAC: cannot handle " ^ string_of_term tm) in
    let arith_tac (asl,w) =
      let nums = filter (fun th -> let c = concl th in
          (is_binary "<=" c || is_binary "<" c ||
           (is_eq c && type_of(lhand c) = `:num`))) (map snd asl) in
      (MAP_EVERY MP_TAC nums THEN ARITH_TAC) (asl,w) in
    let rec tac (asl,w) =
      let _,_,f = apx_dest_deg w in
      let t,body = dest_abs f in
      let mono th =
        let dd = rand(rator(concl th)) in
        MATCH_MP_TAC (rl 16) THEN EXISTS_TAC dd THEN
        CONJ_TAC THENL [ACCEPT_TAC th; arith_tac] in
      match (try Some(find (is_deg_of f) asms) with Failure _ -> None) with
        Some th -> mono th (asl,w)
      | None ->
        if apx_is_bin "real_add" body then
          (MATCH_MP_TAC (rl 17) THEN CONJ_TAC THEN tac) (asl,w)
        else if apx_is_bin "real_sub" body then
          (MATCH_MP_TAC (rl 18) THEN CONJ_TAC THEN tac) (asl,w)
        else mono (deg_of t body) (asl,w) in
    tac (asl,w);;

(* ------------------------------------------------------------------------- *)
(* APX part 2b: the triangular recursion. Starting from xi t^10, adjusting   *)
(* the coefficient of t^k (k = 9, ..., 0) lowers the degree of psi_3 at the  *)
(* approximant from k + 30 to k + 29 (Newton step: L'(xi) <> 0).             *)
(* ------------------------------------------------------------------------- *)

let APX_SUM_BUMP = prove
 (`!k. k <= 9
       ==> !(p:num->real) c t.
             sum(0..9) (\i. (if i = k then p i + c else p i) * t pow i) =
             sum(0..9) (\i. p i * t pow i) + c * t pow k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (if i = k then (p:num->real) i + c else p i) * t pow i =
        p i * t pow i + (if i = k then c * t pow k else &0)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SUM_ADD_NUMSEG; SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_REWRITE_TAC[]]);;

let APX_SUM_TOP = prove
 (`!c t n. sum(0..n+1) (\i. c i * t pow i) =
           c(n + 1) * t pow (n + 1) + sum(0..n) (\i. c i * t pow i)`,
  REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; LE_0] THEN REAL_ARITH_TAC);;

let APX_STEP_ID = prove
 (`!xi al be c d.
     d = --(c * (&12 * xi pow 3 + &12 * al * xi + &12 * be))
     ==> !S A B t k.
           &3 * (xi * t pow 10 + (S + c * t pow k)) pow 4 +
           &6 * (al * t pow 20 + A) *
           (xi * t pow 10 + (S + c * t pow k)) pow 2 +
           &12 * (be * t pow 30 + B) * (xi * t pow 10 + (S + c * t pow k)) -
           (al * t pow 20 + A) pow 2 =
           ((&3 * (xi * t pow 10 + S) pow 4 +
             &6 * (al * t pow 20 + A) * (xi * t pow 10 + S) pow 2 +
             &12 * (be * t pow 30 + B) * (xi * t pow 10 + S) -
             (al * t pow 20 + A) pow 2) - d * t pow (k + 30)) +
           c * t pow k *
           (&12 * (&3 * xi pow 2 * t pow 20 * S +
                   &3 * xi * t pow 10 * S pow 2 + S pow 3 +
                   al * t pow 20 * S + xi * t pow 10 * A + A * S + B)) +
           (c * t pow k) pow 2 *
           (&18 * (xi * t pow 10 + S) pow 2 + &6 * (al * t pow 20 + A)) +
           (c * t pow k) pow 3 * (&12 * (xi * t pow 10 + S)) +
           &3 * (c * t pow k) pow 4`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_RING);;

let APX_BASE_ID = prove
 (`!xi al be.
     &3 * xi pow 4 + &6 * al * xi pow 2 + &12 * be * xi - al pow 2 = &0
     ==> !S A B t.
           &3 * (xi * t pow 10 + S) pow 4 +
           &6 * (al * t pow 20 + A) * (xi * t pow 10 + S) pow 2 +
           &12 * (be * t pow 30 + B) * (xi * t pow 10 + S) -
           (al * t pow 20 + A) pow 2 =
           &3 * (&4 * xi pow 3 * t pow 30 * S +
                 &6 * xi pow 2 * t pow 20 * S pow 2 +
                 &4 * xi * t pow 10 * S pow 3 + S pow 4) +
           &6 * (al * t pow 20 * (&2 * xi * t pow 10 * S + S pow 2) +
                 A * (xi * t pow 10 + S) pow 2) +
           &12 * (be * t pow 30 * S + B * (xi * t pow 10 + S)) -
           (&2 * al * t pow 20 * A + A pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SYM) THEN CONV_TAC REAL_RING);;

let APX_BASE = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !xi al be Al Bl (p:num->real).
           R xi /\ R al /\ R be /\ (!i. R(p i)) /\
           &3 * xi pow 4 + &6 * al * xi pow 2 + &12 * be * xi - al pow 2 =
           &0 /\
           deg 19 Al /\ deg 29 Bl
           ==> deg 39
                (\t. &3 * (xi * t pow 10 + sum(0..9) (\i. p i * t pow i))
                          pow 4 +
                     &6 * (al * t pow 20 + Al t) *
                     (xi * t pow 10 + sum(0..9) (\i. p i * t pow i)) pow 2 +
                     &12 * (be * t pow 30 + Bl t) *
                     (xi * t pow 10 + sum(0..9) (\i. p i * t pow i)) -
                     (al * t pow 20 + Al t) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun fd ->
    MP_TAC(MATCH_MP (SPECL [`9`; `p:num->real`] (MATCH_MP APX_DEG_POLY fd))
      (ASSUME `!i. (R:real->bool)((p:num->real) i)`))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[MATCH_MP (SPECL [`xi:real`; `al:real`; `be:real`] APX_BASE_ID)
   (ASSUME `&3 * xi pow 4 + &6 * al * xi pow 2 + &12 * be * xi - al pow 2 =
            &0`)] THEN
  APX_DEG_TAC);;

let APX_STEP = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !xi al be Al Bl (p:num->real) k.
           R xi /\ R al /\ R be /\ (!i. R(p i)) /\
           ~(&12 * xi pow 3 + &12 * al * xi + &12 * be = &0) /\
           deg 19 Al /\ deg 29 Bl /\ k <= 9 /\
           deg (k + 30)
            (\t. &3 * (xi * t pow 10 + sum(0..9) (\i. p i * t pow i))
                      pow 4 +
                 &6 * (al * t pow 20 + Al t) *
                 (xi * t pow 10 + sum(0..9) (\i. p i * t pow i)) pow 2 +
                 &12 * (be * t pow 30 + Bl t) *
                 (xi * t pow 10 + sum(0..9) (\i. p i * t pow i)) -
                 (al * t pow 20 + Al t) pow 2)
           ==> ?q. (!i. R(q i)) /\ (!i. ~(i = k) ==> q i = p i) /\
                   deg (k + 29)
                    (\t. &3 * (xi * t pow 10 + sum(0..9) (\i. q i * t pow i))
                              pow 4 +
                         &6 * (al * t pow 20 + Al t) *
                         (xi * t pow 10 + sum(0..9) (\i. q i * t pow i))
                         pow 2 +
                         &12 * (be * t pow 30 + Bl t) *
                         (xi * t pow 10 + sum(0..9) (\i. q i * t pow i)) -
                         (al * t pow 20 + Al t) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun fd ->
    let top = MATCH_MP APX_DEG_TOP fd in
    MP_TAC(MATCH_MP (SPECL [`9`; `p:num->real`] (MATCH_MP APX_DEG_POLY fd))
      (ASSUME `!i. (R:real->bool)((p:num->real) i)`)) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if rand(rator(concl th)) = `k + 30` then MP_TAC(MATCH_MP top th)
      else failwith "") THEN
    DISCH_THEN(MP_TAC o SPEC `k + 29`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o BETA_RULE)))) THEN
  SUBGOAL_THEN
   `?c. (R:real->bool) c /\
        d = --(c * (&12 * xi pow 3 + &12 * al * xi + &12 * be))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `--(d / (&12 * xi pow 3 + &12 * al * xi + &12 * be))` THEN
    CONJ_TAC THENL
     [APX_R_TAC;
      UNDISCH_TAC `~(&12 * xi pow 3 + &12 * al * xi + &12 * be = &0)` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i = k then (p:num->real) i + c else p i` THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN APX_R_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP APX_SUM_BUMP (ASSUME `k <= 9`)] THEN
  REWRITE_TAC[MATCH_MP
   (SPECL [`xi:real`; `al:real`; `be:real`; `c:real`; `d:real`] APX_STEP_ID)
   (ASSUME `d = --(c * (&12 * xi pow 3 + &12 * al * xi + &12 * be))`)] THEN
  APX_DEG_TAC);;

let APX_SIDE_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC; APX_R_TAC;
         GEN_TAC THEN COND_CASES_TAC THEN APX_R_TAC];;

let APX_SUM_TOP_AT n =
  GEN_ALL(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`c:num->real`; `t:real`; n] APX_SUM_TOP));;

let APX_CONSTRUCT = prove
 (`!R deg.
     ((!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
      (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
      (!x. R x ==> R(inv x))) /\
     (!n f. deg n f <=>
            ?c. (!i. R(c i)) /\ !t. f t = sum(0..n) (\i. c i * t pow i))
     ==> !ca cb xi.
           (!i. R(ca i)) /\ (!i. R(cb i)) /\ R xi /\
           &3 * xi pow 4 + &6 * ca 20 * xi pow 2 + &12 * cb 30 * xi -
           ca 20 pow 2 = &0 /\
           ~(&12 * xi pow 3 + &12 * ca 20 * xi + &12 * cb 30 = &0)
           ==> ?p. p 10 = xi /\ (!i. R(p i)) /\
                   deg 29
                    (\t. &3 * sum(0..10) (\i. p i * t pow i) pow 4 +
                         &6 * sum(0..20) (\i. ca i * t pow i) *
                         sum(0..10) (\i. p i * t pow i) pow 2 +
                         &12 * sum(0..30) (\i. cb i * t pow i) *
                         sum(0..10) (\i. p i * t pow i) -
                         sum(0..20) (\i. ca i * t pow i) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun fd ->
   let poly = MATCH_MP APX_DEG_POLY fd
   and base = MATCH_MP APX_BASE fd
   and step = MATCH_MP APX_STEP fd in
   MP_TAC(MATCH_MP (SPECL [`19`; `ca:num->real`] poly)
     (ASSUME `!i. (R:real->bool)((ca:num->real) i)`)) THEN
   MP_TAC(MATCH_MP (SPECL [`29`; `cb:num->real`] poly)
     (ASSUME `!i. (R:real->bool)((cb:num->real) i)`)) THEN
   REPEAT DISCH_TAC THEN
   SUBGOAL_THEN
    `!k. k <= 10
         ==> ?p. p 10 = xi /\ (!i. (R:real->bool)(p i)) /\
                 deg (39 - k)
                  (\t. &3 * (xi * t pow 10 + sum(0..9) (\i. p i * t pow i))
                            pow 4 +
                       &6 * ((ca:num->real) 20 * t pow 20 +
                             sum(0..19) (\i. ca i * t pow i)) *
                       (xi * t pow 10 + sum(0..9) (\i. p i * t pow i)) pow 2 +
                       &12 * ((cb:num->real) 30 * t pow 30 +
                              sum(0..29) (\i. cb i * t pow i)) *
                       (xi * t pow 10 + sum(0..9) (\i. p i * t pow i)) -
                       (ca 20 * t pow 20 + sum(0..19) (\i. ca i * t pow i))
                       pow 2)`
   (MP_TAC o SPEC `10`) THENL
    [INDUCT_TAC THENL
      [DISCH_TAC THEN EXISTS_TAC `\i. if i = 10 then xi else &0` THEN
       REWRITE_TAC[] THEN
       CONJ_TAC THENL
        [GEN_TAC THEN COND_CASES_TAC THEN APX_R_TAC; ALL_TAC] THEN
       REWRITE_TAC[SUB_0] THEN
       MP_TAC(BETA_RULE(ISPECL
        [`xi:real`; `(ca:num->real) 20`; `(cb:num->real) 30`;
         `\t. sum(0..19) (\i. (ca:num->real) i * t pow i)`;
         `\t. sum(0..29) (\i. (cb:num->real) i * t pow i)`;
         `\i. if i = 10 then xi else &0`] base)) THEN
       DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN APX_SIDE_TAC;
       ALL_TAC] THEN
     DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
     ANTS_TAC THENL [UNDISCH_TAC `SUC k <= 10` THEN ARITH_TAC; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `p:num->real` STRIP_ASSUME_TAC) THEN
     MP_TAC(BETA_RULE(ISPECL
      [`xi:real`; `(ca:num->real) 20`; `(cb:num->real) 30`;
       `\t. sum(0..19) (\i. (ca:num->real) i * t pow i)`;
       `\t. sum(0..29) (\i. (cb:num->real) i * t pow i)`;
       `p:num->real`; `9 - k`] step)) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY APX_SIDE_TAC THEN TRY ARITH_TAC THEN
       SUBGOAL_THEN `(9 - k) + 30 = 39 - k` SUBST1_TAC THENL
        [UNDISCH_TAC `SUC k <= 10` THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
       ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `q:num->real` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `q:num->real` THEN REPEAT CONJ_TAC THENL
      [TRANS_TAC EQ_TRANS `(p:num->real) 10` THEN CONJ_TAC THENL
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
       FIRST_ASSUM ACCEPT_TAC;
       SUBGOAL_THEN `39 - SUC k = (9 - k) + 29` SUBST1_TAC THENL
        [UNDISCH_TAC `SUC k <= 10` THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
     ALL_TAC] THEN
   CONV_TAC NUM_REDUCE_CONV THEN
   DISCH_THEN(X_CHOOSE_THEN `p:num->real` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `p:num->real` THEN
   CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   REWRITE_TAC[APX_SUM_TOP_AT `19`; APX_SUM_TOP_AT `29`;
               APX_SUM_TOP_AT `9`] THEN
   REWRITE_TAC[ASSUME `(p:num->real) 10 = xi`] THEN
   FIRST_ASSUM ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* APX part 3a: elementary bounds.                                           *)
(* ------------------------------------------------------------------------- *)

let APX_POLY_BOUND = prove
 (`!n c t. &1 <= abs t
           ==> abs(sum(0..n) (\i. c i * t pow i)) <=
               sum(0..n) (\i. abs(c i)) * abs t pow n`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH lhand SUM_ABS_NUMSEG o lhand o snd) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]);;

let APX_SCALE = prove
 (`!t y K n k. &1 <= abs t /\ abs y <= K * abs t pow n
               ==> abs(y / t pow (n + k)) <= K * inv(abs t) pow k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs t pow n /\ &0 < abs t pow k` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_POW; REAL_POW_ADD; REAL_POW_INV] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * abs t pow n` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  UNDISCH_TAC `&0 < abs t pow k` THEN CONV_TAC REAL_FIELD);;

let APX_SEPARABLE = prove
 (`!al be x.
     &3 * x pow 4 + &6 * al * x pow 2 + &12 * be * x - al pow 2 = &0 /\
     &12 * x pow 3 + &12 * al * x + &12 * be = &0
     ==> &4 * al pow 3 + &27 * be pow 2 = &0`,
  CONV_TAC REAL_RING);;

let APX_DIVDIFF = prove
 (`!a b X Y.
     (&3 * X pow 4 + &6 * a * X pow 2 + &12 * b * X - a pow 2) -
     (&3 * Y pow 4 + &6 * a * Y pow 2 + &12 * b * Y - a pow 2) =
     (X - Y) *
     (&3 * (X + Y) * (X pow 2 + Y pow 2) + &6 * a * (X + Y) + &12 * b)`,
  REAL_ARITH_TAC);;

let APX_CAUCHY_CORE = prove
 (`!a b X W X4 A B U.
     &3 * X4 + &6 * a * W + &12 * b * X - a pow 2 = &0 /\ X4 = W * W /\
     --(a * W) <= A * W /\ --(b * X) <= B * U /\
     &0 <= a pow 2 * (W - &1) /\ &0 <= B * (W - U)
     ==> W * (&3 * W) <= W * (a pow 2 + &6 * A + &12 * B)`,
  REAL_ARITH_TAC);;

let APX_CAUCHY = prove
 (`!a b X. &3 * X pow 4 + &6 * a * X pow 2 + &12 * b * X - a pow 2 = &0
           ==> abs X <= &1 + &2 * abs a + &4 * abs b + a pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `a:real` REAL_ABS_POS) THEN
  MP_TAC(SPEC `b:real` REAL_ABS_POS) THEN
  ASM_CASES_TAC `abs X <= &1` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs X <= X pow 2 /\ &1 <= X pow 2` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MP_TAC(SPECL [`abs X`; `abs X - &1`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * X pow 2 <= a pow 2 + &6 * abs a + &12 * abs b`
  MP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(MESON[REAL_LE_LMUL_EQ]
   `!w x y. &0 < w /\ w * x <= w * y ==> x <= y`) THEN
  EXISTS_TAC `X pow 2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC APX_CAUCHY_CORE THEN
  MAP_EVERY EXISTS_TAC [`b:real`; `X:real`; `X pow 4`; `abs X`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MP_TAC(SPEC `a * X pow 2` (REAL_ARITH `!x. --x <= abs x`)) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS];
    MP_TAC(SPEC `b * X` (REAL_ARITH `!x. --x <= abs x`)) THEN
    REWRITE_TAC[REAL_ABS_MUL];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let APX_LBOUND = prove
 (`!al be a b X e KA KB M.
     &0 <= e /\ e <= &1 /\ &0 <= KA /\ &0 <= KB /\
     abs(a - al) <= KA * e /\ abs(b - be) <= KB * e /\ abs X <= M /\
     &3 * X pow 4 + &6 * a * X pow 2 + &12 * b * X - a pow 2 = &0
     ==> abs(&3 * X pow 4 + &6 * al * X pow 2 + &12 * be * X - al pow 2) <=
         (&6 * KA * M pow 2 + &12 * KB * M + KA * (&2 * abs al + KA)) * e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&3 * X pow 4 + &6 * al * X pow 2 + &12 * be * X - al pow 2 =
    &6 * ((al - a) * X pow 2) + &12 * ((be - b) * X) -
    (al - a) * (al + a)`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `&3 * X pow 4 + &6 * a * X pow 2 + &12 * b * X - a pow 2 = &0` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!p q r. abs x <= p /\ abs y <= q /\ abs z <= r /\
            &6 * p + &12 * q + r = s
            ==> abs(&6 * x + &12 * y - z) <= s`) THEN
  EXISTS_TAC `(KA * e) * M pow 2` THEN EXISTS_TAC `(KB * e) * M` THEN
  EXISTS_TAC `(KA * e) * (&2 * abs al + KA)` THEN
  SUBGOAL_THEN `&0 <= M /\ KA * e <= KA` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `KA * e <= KA * &1 ==> KA * e <= KA`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    SIMP_TAC[REAL_ABS_POS; REAL_POW_LE] THEN
    CONJ_TAC THENL [ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN ASM_REWRITE_TAC[];
                    MATCH_MP_TAC REAL_POW_LE2 THEN
                    ASM_REWRITE_TAC[REAL_ABS_POS]];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN ASM_REWRITE_TAC[];
                    ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let APX_QH_LIP = prove
 (`!x0 al be u v w z.
     abs u <= &1 /\ abs v <= &1 /\ abs w <= &1 /\ abs z <= &1
     ==> abs((&3 * ((x0 + u) + (x0 + v)) *
              ((x0 + u) pow 2 + (x0 + v) pow 2) +
              &6 * (al + w) * ((x0 + u) + (x0 + v)) + &12 * (be + z)) -
             (&12 * x0 pow 3 + &12 * al * x0 + &12 * be))
         <= (&18 * x0 pow 2 + &18 * abs x0 + &6 * abs al + &12) *
            (abs u + abs v + abs w + abs z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&3 * ((x0 + u) + (x0 + v)) * ((x0 + u) pow 2 + (x0 + v) pow 2) +
     &6 * (al + w) * ((x0 + u) + (x0 + v)) + &12 * (be + z)) -
    (&12 * x0 pow 3 + &12 * al * x0 + &12 * be) =
    u * (&18 * x0 pow 2 + &6 * (x0 * u) + &6 * (x0 * u + x0 * v) +
         &3 * (u pow 2 + v pow 2) + &6 * al) +
    v * (&18 * x0 pow 2 + &6 * (x0 * v) + &6 * (x0 * u + x0 * v) +
         &3 * (u pow 2 + v pow 2) + &6 * al) +
    w * (&12 * x0 + &6 * (u + v)) + z * &12`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs p1 <= abs u * k /\ abs p2 <= abs v * k /\ abs p3 <= abs w * k /\
    abs p4 <= abs z * k
    ==> abs(p1 + p2 + p3 + p4) <= k * (abs u + abs v + abs w + abs z)`) THEN
  SUBGOAL_THEN
   `abs(x0 * u) <= abs x0 /\ abs(x0 * v) <= abs x0 /\
    u pow 2 <= &1 /\ v pow 2 <= &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC(REAL_ARITH `x * y <= x * &1 ==> x * y <= x`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
        NO_TAC) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 pow 2 ==> x <= &1`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `x0:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `v:real` REAL_LE_POW_2) THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  ASM_REAL_ARITH_TAC);;

let APX_FINITE_MIN = prove
 (`!(f:num->real) r.
     (!j. j < r ==> &0 < f j) ==> ?d. &0 < d /\ !j. j < r ==> d <= f j`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[LT; REAL_LT_01];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d ((f:num->real) r)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN ASM_MESON_TAC[LT]; ALL_TAC] THEN
  REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `d <= x ==> min d y <= x`) THEN
    ASM_MESON_TAC[]]);;

let APX_FINITE_MAX = prove
 (`!(f:num->real) r. ?K. !j. j < r ==> f j <= K`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `K:real`) THEN
  EXISTS_TAC `max K ((f:num->real) r)` THEN
  REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= K ==> x <= max K y`) THEN
    ASM_MESON_TAC[]]);;

let APX_ROOT_SEP = prove
 (`!al be r (xi:num->real) M delta.
     &0 < delta /\
     (!X. &3 * X pow 4 + &6 * al * X pow 2 + &12 * be * X - al pow 2 = &0
          ==> ?j. j < r /\ xi j = X)
     ==> ?m. &0 < m /\
             !X. abs X <= M /\ (!j. j < r ==> delta <= abs(X - xi j))
                 ==> m <= abs(&3 * X pow 4 + &6 * al * X pow 2 +
                              &12 * be * X - al pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "roots")) THEN
  ABBREV_TAC
   `s = {X | abs X <= M /\
            !j. j < r ==> delta <= abs(X - (xi:num->real) j)}` THEN
  SUBGOAL_THEN
   `!X. X IN s <=>
        abs X <= M /\ !j. j < r ==> delta <= abs(X - (xi:num->real) j)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_CASES_TAC `s:real->bool = {}` THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    ASM_MESON_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\X. abs(&3 * X pow 4 + &6 * al * X pow 2 + &12 * be * X - al pow 2)`;
    `s:real->bool`] REAL_CONTINUOUS_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
       [REWRITE_TAC[real_bounded] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `s = real_interval[--M,M] INTER
            INTERS {{X | X <= (xi:num->real) j - delta} UNION
                    {X | X >= xi j + delta} | j < r}`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_INTER; IN_INTERS; IN_REAL_INTERVAL;
                        FORALL_IN_GSPEC; IN_UNION; IN_ELIM_THM] THEN
        REWRITE_TAC[REAL_ARITH `abs X <= M <=> --M <= X /\ X <= M`;
                    REAL_ARITH `d <= abs(X - c) <=> X <= c - d \/ X >= c + d`];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_CLOSED_INTER THEN
      REWRITE_TAC[REAL_CLOSED_REAL_INTERVAL] THEN
      MATCH_MP_TAC REAL_CLOSED_INTERS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CLOSED_UNION THEN
      REWRITE_TAC[REAL_CLOSED_HALFSPACE_LE; REAL_CLOSED_HALFSPACE_GE];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THEN
      REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN TRY CONJ_TAC) THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `abs(&3 * X0 pow 4 + &6 * al * X0 pow 2 + &12 * be * X0 - al pow 2)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_NZ] THEN DISCH_TAC THEN
    REMOVE_THEN "roots" (MP_TAC o SPEC `X0:real`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(X0:real) IN s` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN
    ASM_REWRITE_TAC[]]);;

let APX_FINAL_BOUND = prove
 (`!d q g D K E.
     &0 < D /\ &0 <= K /\ &0 <= E /\ abs(d * q) = abs g /\
     D / &2 <= abs q /\ abs g <= K * E
     ==> abs d <= (&2 * K / D + &1) * E`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs d * (D / &2) <= K * E` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs d * abs q` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ASM_MESON_TAC[REAL_ABS_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs d <= (&2 * K / D) * E` MP_TAC THENL
   [SUBGOAL_THEN `(&2 * K / D) * E = (K * E) / (D / &2)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < D` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < D / &2` (fun th -> ASM_SIMP_TAC[REAL_LE_RDIV_EQ; th])
    THEN UNDISCH_TAC `&0 < D` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&0 <= E` THEN REAL_ARITH_TAC]);;

let APX_POINT = prove
 (`!al be xi0 a b X Y e KA KB KP K KQ D delta.
     &0 < D /\ &0 < e /\ &0 <= K /\ &0 <= KP /\ &0 <= KA /\ &0 <= KB /\
     &0 <= KQ /\ delta <= &1 /\
     abs(X - xi0) < delta /\ abs(Y - xi0) <= KP * e /\
     abs(a - al) <= KA * e /\ abs(b - be) <= KB * e /\
     KP * e <= &1 /\ KA * e <= &1 /\ KB * e <= &1 /\
     &18 * xi0 pow 2 + &18 * abs xi0 + &6 * abs al + &12 <= KQ /\
     KQ * delta <= D / &4 /\ &4 * KQ * (KP + KA + KB + &1) * e <= D /\
     D <= abs(&12 * xi0 pow 3 + &12 * al * xi0 + &12 * be) /\
     &3 * X pow 4 + &6 * a * X pow 2 + &12 * b * X - a pow 2 = &0 /\
     abs(&3 * Y pow 4 + &6 * a * Y pow 2 + &12 * b * Y - a pow 2) <=
     K * e pow 11
     ==> abs(X - Y) <= (&2 * K / D + &1) * e pow 11`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`xi0:real`; `al:real`; `be:real`; `X - xi0`; `Y - xi0`;
                `a - al`; `b - be`] APX_QH_LIP) THEN
  REWRITE_TAC[REAL_SUB_ADD2] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in is_binary "real_le" c || is_binary "real_lt" c)))
    THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = &3 * (X + Y) * (X pow 2 + Y pow 2) + &6 * a * (X + Y) + &12 * b` THEN
  ABBREV_TAC `L1 = &12 * xi0 pow 3 + &12 * al * xi0 + &12 * be` THEN
  ABBREV_TAC `KQ0 = &18 * xi0 pow 2 + &18 * abs xi0 + &6 * abs al + &12` THEN
  ABBREV_TAC
   `T1 = abs(X - xi0) + abs(Y - xi0) + abs(a - al) + abs(b - be)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `KQ0 * T1 <= KQ * (delta + (KP + KA + KB) * e)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "KQ0" THEN
      MP_TAC(SPEC `xi0:real` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `xi0:real` REAL_ABS_POS) THEN
      MP_TAC(SPEC `al:real` REAL_ABS_POS) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "T1" THEN
    MAP_EVERY UNDISCH_TAC
     [`abs(X - xi0) < delta`; `abs(Y - xi0) <= KP * e`;
      `abs(a - al) <= KA * e`; `abs(b - be) <= KB * e`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= KQ * e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `D / &2 <= abs Q` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`abs(Q - L1) <= KQ0 * T1`;
      `KQ0 * T1 <= KQ * (delta + (KP + KA + KB) * e)`;
      `KQ * delta <= D / &4`; `&4 * KQ * (KP + KA + KB + &1) * e <= D`;
      `D <= abs L1`; `&0 <= KQ * e`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC APX_FINAL_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`Q:real`; `&3 * Y pow 4 + &6 * a * Y pow 2 + &12 * b * Y - a pow 2`] THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  EXPAND_TAC "Q" THEN REWRITE_TAC[GSYM APX_DIVDIFF] THEN
  ASM_REWRITE_TAC[REAL_SUB_LZERO; REAL_ABS_NEG]);;

let APX_SCALED = prove
 (`!al be r (xi:num->real) KA KB KP K.
     ~(&4 * al pow 3 + &27 * be pow 2 = &0) /\
     (!j. j < r
          ==> &3 * xi j pow 4 + &6 * al * xi j pow 2 + &12 * be * xi j -
              al pow 2 = &0) /\
     (!X. &3 * X pow 4 + &6 * al * X pow 2 + &12 * be * X - al pow 2 = &0
          ==> ?j. j < r /\ xi j = X) /\
     &0 <= KA /\ &0 <= KB /\ &0 <= KP /\ &0 <= K
     ==> ?e0 C. &0 < e0 /\ &0 < C /\
                !e a b X (Y:num->real).
                  &0 < e /\ e <= e0 /\
                  abs(a - al) <= KA * e /\ abs(b - be) <= KB * e /\
                  &3 * X pow 4 + &6 * a * X pow 2 + &12 * b * X - a pow 2 =
                  &0 /\
                  (!j. j < r
                       ==> abs(Y j - xi j) <= KP * e /\
                           abs(&3 * Y j pow 4 + &6 * a * Y j pow 2 +
                               &12 * b * Y j - a pow 2) <= K * e pow 11)
                  ==> ?j. j < r /\ abs(X - Y j) <= C * e pow 11`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "disc")
   (CONJUNCTS_THEN2 (LABEL_TAC "isroot")
   (CONJUNCTS_THEN2 (LABEL_TAC "roots") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`\j. abs(&12 * (xi:num->real) j pow 3 + &12 * al * xi j + &12 * be)`;
    `r:num`] APX_FINITE_MIN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
    DISCH_TAC THEN REMOVE_THEN "disc" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC APX_SEPARABLE THEN EXISTS_TAC `(xi:num->real) j` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`\j. &18 * (xi:num->real) j pow 2 + &18 * abs(xi j) + &6 * abs al +
         &12`; `r:num`] APX_FINITE_MAX) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `KQ0:real`) THEN
  ABBREV_TAC `KQ = abs KQ0 + &1` THEN
  SUBGOAL_THEN
   `&0 < KQ /\
    !j. j < r
        ==> &18 * (xi:num->real) j pow 2 + &18 * abs(xi j) + &6 * abs al +
            &12 <= KQ`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KQ" THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= k ==> x <= abs k + &1`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `delta = min (&1) (D / (&4 * KQ))` THEN
  SUBGOAL_THEN `&0 < delta /\ delta <= &1 /\ KQ * delta <= D / &4`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "delta" THEN
    SUBGOAL_THEN `&0 < D / (&4 * KQ) /\ KQ * D / (&4 * KQ) = D / &4`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < KQ` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01];
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `KQ * D / (&4 * KQ)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        ASM_REWRITE_TAC[REAL_LE_REFL]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = &1 + &2 * (abs al + KA) + &4 * (abs be + KB) + (abs al + KA) pow 2`
  THEN
  MP_TAC(ISPECL [`al:real`; `be:real`; `r:num`; `xi:num->real`; `M:real`;
                 `delta:real`] APX_ROOT_SEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep"))) THEN
  ABBREV_TAC
   `K1 = &6 * KA * M pow 2 + &12 * KB * M + KA * (&2 * abs al + KA)` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    MP_TAC(SPEC `abs al + KA` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `al:real` REAL_ABS_POS) THEN
    MP_TAC(SPEC `be:real` REAL_ABS_POS) THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= KA`; `&0 <= KB`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K1` ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN
    REPEAT((MATCH_MP_TAC REAL_LE_ADD ORELSE MATCH_MP_TAC REAL_LE_MUL ORELSE
            MATCH_MP_TAC REAL_POW_LE) THEN TRY CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC
   `e0 = min (&1) (min (m / (&2 * (K1 + &1)))
                  (min (&1 / (KP + KA + KB + &1))
                       (D / (&4 * KQ * (KP + KA + KB + &1)))))` THEN
  SUBGOAL_THEN `&0 < e0` ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
    REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_LT_MUL ORELSE MATCH_MP_TAC REAL_LT_DIV) THEN
           CONJ_TAC) THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC;
           MAP_EVERY UNDISCH_TAC
            [`&0 <= K1`; `&0 <= KA`; `&0 <= KB`; `&0 <= KP`] THEN
           REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `e0:real` THEN EXISTS_TAC `&2 * K / D + &1` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:real`; `a:real`; `b:real`; `X:real`;
                       `Y:num->real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `e <= &1 /\ e <= m / (&2 * (K1 + &1)) /\
    e <= &1 / (KP + KA + KB + &1) /\
    e <= D / (&4 * KQ * (KP + KA + KB + &1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `e <= e0` THEN EXPAND_TAC "e0" THEN
    REWRITE_TAC[REAL_LE_MIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `K1 * e < m /\ e * (KP + KA + KB + &1) <= &1 /\
    &4 * KQ * (KP + KA + KB + &1) * e <= D`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`e:real`; `m:real`; `&2 * (K1 + &1)`] REAL_LE_RDIV_EQ)
      THEN ANTS_TAC THENL
       [UNDISCH_TAC `&0 <= K1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < e`; `&0 < m`] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`e:real`; `&1`; `KP + KA + KB + &1`] REAL_LE_RDIV_EQ)
      THEN ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`&0 <= KA`; `&0 <= KB`; `&0 <= KP`] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
      MP_TAC(SPECL [`e:real`; `D:real`; `&4 * KQ * (KP + KA + KB + &1)`]
                   REAL_LE_RDIV_EQ)
      THEN ANTS_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MAP_EVERY UNDISCH_TAC [`&0 <= KA`; `&0 <= KB`; `&0 <= KP`] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= KP * e /\ &0 <= KA * e /\ &0 <= KB * e /\
    KA * e <= KA /\ KB * e <= KB`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        NO_TAC) THEN
    MATCH_MP_TAC(REAL_ARITH `k * e <= k * &1 ==> k * e <= k`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `KP * e <= &1 /\ KA * e <= &1 /\ KB * e <= &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`e * (KP + KA + KB + &1) <= &1`; `&0 <= KP * e`; `&0 <= KA * e`;
      `&0 <= KB * e`; `&0 < e`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs a <= abs al + KA /\ abs b <= abs be + KB`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`abs(a - al) <= KA * e`; `abs(b - be) <= KB * e`;
      `KA * e <= KA`; `KB * e <= KB`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs X <= M` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:real`; `b:real`; `X:real`] APX_CAUCHY) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `a pow 2 <= (abs al + KA) pow 2` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW2_ABS] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    EXPAND_TAC "M" THEN
    MAP_EVERY UNDISCH_TAC [`abs a <= abs al + KA`; `abs b <= abs be + KB`]
    THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`al:real`; `be:real`; `a:real`; `b:real`; `X:real`;
                `e:real`; `KA:real`; `KB:real`; `M:real`] APX_LBOUND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. j < r /\ abs(X - (xi:num->real) j) < delta`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LT]) THEN
    DISCH_TAC THEN REMOVE_THEN "sep" (MP_TAC o SPEC `X:real`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`abs(&3 * X pow 4 + &6 * al * X pow 2 + &12 * be * X - al pow 2) <=
       K1 * e`; `K1 * e < m`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC APX_POINT THEN
  MAP_EVERY EXISTS_TAC
   [`al:real`; `be:real`; `(xi:num->real) j`; `a:real`; `b:real`;
    `KA:real`; `KB:real`; `KP:real`; `KQ:real`; `delta:real`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let APX_ROOT_APPROX = prove
 (`!ca cb xi.
     &3 * xi pow 4 + &6 * ca 20 * xi pow 2 + &12 * cb 30 * xi -
     ca 20 pow 2 = &0 /\
     ~(&12 * xi pow 3 + &12 * ca 20 * xi + &12 * cb 30 = &0)
     ==> ?p. p 10 = xi /\
             ((!i. rational(ca i)) /\ (!i. rational(cb i)) /\ rational xi
              ==> !i. rational(p i)) /\
             ?K. &0 <= K /\
                 !t. &1 <= abs t
                     ==> abs(&3 * sum(0..10) (\i. p i * t pow i) pow 4 +
                             &6 * sum(0..20) (\i. ca i * t pow i) *
                             sum(0..10) (\i. p i * t pow i) pow 2 +
                             &12 * sum(0..30) (\i. cb i * t pow i) *
                             sum(0..10) (\i. p i * t pow i) -
                             sum(0..20) (\i. ca i * t pow i) pow 2)
                         <= K * abs t pow 29`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. (!n. R(&n)) /\ (!x y. R x /\ R y ==> R(x + y)) /\
        (!x y. R x /\ R y ==> R(x * y)) /\ (!x. R x ==> R(--x)) /\
        (!x. R x ==> R(inv x)) /\
        (!i. R((ca:num->real) i)) /\ (!i. R((cb:num->real) i)) /\ R xi
        ==> ?p. p 10 = xi /\ (!i. R(p i)) /\
                ?K. &0 <= K /\
                    !t. &1 <= abs t
                        ==> abs(&3 * sum(0..10) (\i. p i * t pow i) pow 4 +
                                &6 * sum(0..20) (\i. ca i * t pow i) *
                                sum(0..10) (\i. p i * t pow i) pow 2 +
                                &12 * sum(0..30) (\i. cb i * t pow i) *
                                sum(0..10) (\i. p i * t pow i) -
                                sum(0..20) (\i. ca i * t pow i) pow 2)
                            <= K * abs t pow 29`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R:real->bool`;
      `\n f. ?c. (!i. (R:real->bool)(c i)) /\
                 !t. (f:real->real) t = sum(0..n) (\i. c i * t pow i)`]
     APX_CONSTRUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`ca:num->real`; `cb:num->real`; `xi:real`])
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `p:num->real` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `sum(0..29) (\i. abs((c:num->real) i))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_ABS_POS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC APX_POLY_BOUND THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(!i. rational((ca:num->real) i)) /\ (!i. rational((cb:num->real) i)) /\
    rational xi`
  THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `rational`) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:real. T`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

let APX_SCALE_PSI = prove
 (`!A B x t.
     ~(t = &0)
     ==> &3 * (x / t pow 10) pow 4 +
         &6 * (A / t pow 20) * (x / t pow 10) pow 2 +
         &12 * (B / t pow 30) * (x / t pow 10) - (A / t pow 20) pow 2 =
         (&3 * x pow 4 + &6 * A * x pow 2 + &12 * B * x - A pow 2) /
         t pow (29 + 11)`,
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let APX_UNSCALE = prove
 (`!t u v C.
     ~(t = &0) /\ abs(u / t pow 10 - v / t pow 10) <= C * inv(abs t) pow 11
     ==> abs(u - v) <= C / abs t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u - v = t pow 10 * (u / t pow 10 - v / t pow 10) /\
                C / abs t = abs t pow 10 * (C * inv(abs t) pow 11)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `~(abs t = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_ZERO]; ALL_TAC] THEN
    SPEC_TAC(`abs t`,`s:real`) THEN GEN_TAC THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS]]);;

let PSI3_REAL_BRANCHES = prove
 (`!ca cb al be.
        al = ca 20 /\ be = cb 30 /\
        ~(&4 * al pow 3 + &27 * be pow 2 = &0)
        ==> ?C T0 (r:num) (ps:num->num->real).
              &0 < C /\
              (!j. j < r
                   ==> &3 * ps j 10 pow 4 + &6 * al * ps j 10 pow 2 +
                       &12 * be * ps j 10 - al pow 2 = &0 /\
                       ((!i. rational(ca i)) /\ (!i. rational(cb i)) /\
                        rational(ps j 10)
                        ==> !i. rational(ps j i))) /\
              (!t x A B.
                 A = sum (0..20) (\i. ca i * t pow i) /\
                 B = sum (0..30) (\i. cb i * t pow i) /\
                 T0 <= abs t /\
                 &3 * x pow 4 + &6 * A * x pow 2 + &12 * B * x - A pow 2 = &0
                 ==> ?j. j < r /\
                         abs(x - sum (0..10) (\i. ps j i * t pow i))
                         <= C / abs t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ABBREV_TAC
   `S = {X | &3 * X pow 4 + &6 * ca 20 * X pow 2 + &12 * cb 30 * X -
             (ca:num->real) 20 pow 2 = &0}` THEN
  SUBGOAL_THEN `FINITE(S:real->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    MP_TAC(ISPECL
     [`4`; `\i. if i = 0 then --((ca:num->real) 20 pow 2)
                else if i = 1 then &12 * (cb:num->real) 30
                else if i = 2 then &6 * ca 20
                else if i = 3 then &0 else &3`] REAL_POLYFUN_FINITE_ROOTS) THEN
    MATCH_MP_TAC(TAUT `(a <=> b) /\ c ==> (a <=> c) ==> b`) THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `X:real` THEN
      CONV_TAC(LAND_CONV(LAND_CONV EXPAND_SUM_CONV)) THEN
      REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC;
      EXISTS_TAC `4` THEN REWRITE_TAC[IN_NUMSEG; ARITH] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real->bool`; `CARD(S:real->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `r = CARD(S:real->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:num->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "uniq"))) THEN
  SUBGOAL_THEN
   `(!j. j < r ==> &3 * (xi:num->real) j pow 4 + &6 * ca 20 * xi j pow 2 +
                   &12 * cb 30 * xi j - (ca:num->real) 20 pow 2 = &0) /\
    (!X. &3 * X pow 4 + &6 * ca 20 * X pow 2 + &12 * cb 30 * X -
         (ca:num->real) 20 pow 2 = &0 ==> ?j. j < r /\ (xi:num->real) j = X)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "in" MP_TAC THEN REMOVE_THEN "uniq" MP_TAC THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; EXISTS_UNIQUE_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < r ==> ~(&12 * (xi:num->real) j pow 3 + &12 * ca 20 * xi j +
                    &12 * (cb:num->real) 30 = &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `~(&4 * (ca:num->real) 20 pow 3 + &27 * (cb:num->real) 30 pow 2 = &0)`
    THEN REWRITE_TAC[] THEN MATCH_MP_TAC APX_SEPARABLE THEN
    EXISTS_TAC `(xi:num->real) j` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < r
        ==> ?p. p 10 = (xi:num->real) j /\
                ((!i. rational((ca:num->real) i)) /\
                 (!i. rational((cb:num->real) i)) /\ rational(xi j)
                 ==> !i. rational(p i)) /\
                ?K. &0 <= K /\
                    !t. &1 <= abs t
                        ==> abs(&3 * sum(0..10) (\i. p i * t pow i) pow 4 +
                                &6 * sum(0..20) (\i. ca i * t pow i) *
                                sum(0..10) (\i. p i * t pow i) pow 2 +
                                &12 * sum(0..30) (\i. cb i * t pow i) *
                                sum(0..10) (\i. p i * t pow i) -
                                sum(0..20) (\i. ca i * t pow i) pow 2)
                            <= K * abs t pow 29`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM;
                         RIGHT_AND_EXISTS_THM]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC APX_ROOT_APPROX THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:num->num->real`
   (X_CHOOSE_THEN `Kf:num->real` (LABEL_TAC "ps"))) THEN
  MP_TAC(ISPECL [`Kf:num->real`; `r:num`] APX_FINITE_MAX) THEN
  DISCH_THEN(X_CHOOSE_TAC `K0:real`) THEN
  MP_TAC(ISPECL [`\j. sum(0..9) (\i. abs((ps:num->num->real) j i))`;
                 `r:num`] APX_FINITE_MAX) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `KP0:real`) THEN
  MP_TAC(ISPECL [`(ca:num->real) 20`; `(cb:num->real) 30`; `r:num`;
                 `xi:num->real`;
                 `sum(0..19) (\i. abs((ca:num->real) i))`;
                 `sum(0..29) (\i. abs((cb:num->real) i))`;
                 `abs KP0`; `abs K0`] APX_SCALED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` (X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "scaled"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`C:real`; `max (&1) (inv e0)`; `r:num`; `ps:num->num->real`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "ps" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `x:real`; `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `&1 <= abs t /\ inv e0 <= abs t` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `max (&1) (inv e0) <= abs t` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= abs t` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(abs t) /\ inv(abs t) <= e0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN UNDISCH_TAC `&1 <= abs t` THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`inv e0`; `abs t`] REAL_LE_INV2) THEN
      ASM_REWRITE_TAC[REAL_INV_INV; REAL_LT_INV_EQ]];
    ALL_TAC] THEN
  REMOVE_THEN "scaled" (MP_TAC o SPECL
   [`inv(abs t)`;
    `sum(0..20) (\i. (ca:num->real) i * t pow i) / t pow 20`;
    `sum(0..30) (\i. (cb:num->real) i * t pow i) / t pow 30`;
    `x / t pow 10`;
    `\j. sum(0..10) (\i. (ps:num->num->real) j i * t pow i) / t pow 10`])
  THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `sum(0..20) (\i. (ca:num->real) i * t pow i) / t pow 20 - ca 20 =
        sum(0..19) (\i. ca i * t pow i) / t pow (19 + 1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[APX_SUM_TOP_AT `19`] THEN CONV_TAC NUM_REDUCE_CONV THEN
        UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD;
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
        MATCH_MP_TAC APX_SCALE THEN ASM_SIMP_TAC[APX_POLY_BOUND]];
      SUBGOAL_THEN
       `sum(0..30) (\i. (cb:num->real) i * t pow i) / t pow 30 - cb 30 =
        sum(0..29) (\i. cb i * t pow i) / t pow (29 + 1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[APX_SUM_TOP_AT `29`] THEN CONV_TAC NUM_REDUCE_CONV THEN
        UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD;
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
        MATCH_MP_TAC APX_SCALE THEN ASM_SIMP_TAC[APX_POLY_BOUND]];
      ASM_SIMP_TAC[APX_SCALE_PSI; real_div; REAL_MUL_LZERO];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "ps" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `sum(0..10) (\i. (ps:num->num->real) j i * t pow i) / t pow 10 -
          xi j =
          sum(0..9) (\i. ps j i * t pow i) / t pow (9 + 1)`
        SUBST1_TAC THENL
         [REWRITE_TAC[APX_SUM_TOP_AT `9`] THEN CONV_TAC NUM_REDUCE_CONV THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD;
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
          MATCH_MP_TAC APX_SCALE THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC
           `sum(0..9) (\i. abs((ps:num->num->real) j i)) * abs t pow 9` THEN
          ASM_SIMP_TAC[APX_POLY_BOUND] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN
          SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
          MATCH_MP_TAC(REAL_ARITH `x <= k ==> x <= abs k`) THEN
          ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[APX_SCALE_PSI] THEN MATCH_MP_TAC APX_SCALE THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(Kf:num->real) j * abs t pow 29` THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= k ==> x <= abs k`) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC APX_UNSCALE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert irreducibility along progressions for psi_3.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* psi_3 of the short family over Q; rational roots at integer t have        *)
(* bounded denominators (rational root theorem for a monic quartic).         *)
(* ------------------------------------------------------------------------- *)

let HTA_PSI3_REAL = prove
 (`!A B x. ec_psi3 (rational_field,&0,&0,&0,A,B) x =
           &3 * x pow 4 + &6 * A * x pow 2 + &12 * B * x - A pow 2`,
  REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let HTA_RATIONAL_DENOM = prove
 (`!x. rational x ==> ?D. integer D /\ &0 < D /\ integer(D * x)`,
  GEN_TAC THEN REWRITE_TAC[rational; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:real`; `n:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `(n:real) pow 2` THEN
  SUBGOAL_THEN `(n:real) pow 2 * x = n * m` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(n:real = &0)` THEN
    CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[INTEGER_CLOSED; REAL_LT_POW_2]]);;

let HTA_COMMON_DENOM = prove
 (`!n (c:num->real).
        (!i. i <= n ==> rational(c i))
        ==> ?D. integer D /\ &0 < D /\ !i. i <= n ==> integer(D * c i)`,
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[LE; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[HTA_RATIONAL_DENOM];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num->real`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LE]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `(c:num->real)(SUC n)` HTA_RATIONAL_DENOM) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `D1 * D2:real` THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; REAL_LT_MUL] THEN
    REWRITE_TAC[LE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = a * b * c`];
      ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = b * a * c`]] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let HTA_INTEGER_POLY = prove
 (`!K n p t. (!i. i <= n ==> integer(K * p i)) /\ integer t
             ==> integer(K * sum(0..n) (\i. p i * t pow i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC INTEGER_SUM THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED]);;

let HTA_MONIC4_INT = prove
 (`!p q a b c:int.
        coprime(p,q) /\
        p pow 4 + a * p pow 2 * q pow 2 + b * p * q pow 3 = c * q pow 4
        ==> q = &1 \/ q = -- &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_DIVIDES_ONE] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN INTEGER_TAC);;

let HTA_MONIC4_INTEGER = prove
 (`!y a b c. rational y /\ integer a /\ integer b /\ integer c /\
             y pow 4 + a * y pow 2 + b * y = c
             ==> integer y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN STRIP_TAC THEN
  POP_ASSUM SUBST1_TAC THEN
  X_GEN_TAC `a0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `b0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `c0:int` THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(real_of_int q = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:int`; `q:int`; `a0:int`; `b0:int`; `c0:int`]
    HTA_MONIC4_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(real_of_int q = &0)`;
      `(real_of_int p / real_of_int q) pow 4 +
       real_of_int a0 * (real_of_int p / real_of_int q) pow 2 +
       real_of_int b0 * real_of_int p / real_of_int q =
       real_of_int c0`] THEN
    CONV_TAC REAL_FIELD;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `p:int`; EXISTS_TAC `--p:int`] THEN
    REWRITE_TAC[int_neg_th; int_of_num_th] THEN CONV_TAC REAL_FIELD]);;

let HTA_PSI3_DENOM = prove
 (`!D A B x. integer D /\ &0 < D /\ integer(D * A) /\ integer(D * B) /\
             rational x /\
             &3 * x pow 4 + &6 * A * x pow 2 + &12 * B * x - A pow 2 = &0
             ==> integer(&3 * D pow 2 * x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HTA_MONIC4_INTEGER THEN
  MAP_EVERY EXISTS_TAC
   [`&18 * D pow 3 * (D * A)`; `&108 * D pow 5 * (D * B)`;
    `&27 * D pow 6 * (D * A) pow 2`] THEN
  SUBGOAL_THEN `rational D` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; RATIONAL_CLOSED] THEN
  UNDISCH_TAC
   `&3 * x pow 4 + &6 * A * x pow 2 + &12 * B * x - A pow 2 = &0` THEN
  CONV_TAC REAL_RING);;

let HTA_ROOT_DENOM = prove
 (`!ca cb. (!i. rational(ca i)) /\ (!i. rational(cb i))
           ==> ?N. integer N /\ &0 < N /\
                   !t x. integer t /\ rational x /\
                         &3 * x pow 4 +
                         &6 * sum (0..20) (\i. ca i * t pow i) * x pow 2 +
                         &12 * sum (0..30) (\i. cb i * t pow i) * x -
                         sum (0..20) (\i. ca i * t pow i) pow 2 = &0
                         ==> integer(N * x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`20`; `ca:num->real`] HTA_COMMON_DENOM) THEN
  MP_TAC(SPECL [`30`; `cb:num->real`] HTA_COMMON_DENOM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `D2:real` THEN STRIP_TAC THEN
  X_GEN_TAC `D1:real` THEN STRIP_TAC THEN
  EXISTS_TAC `&3 * (D1 * D2) pow 2` THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_LT_MUL; REAL_POW_LT;
               REAL_ARITH `&0 < &3`] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC HTA_PSI3_DENOM THEN
  MAP_EVERY EXISTS_TAC
   [`sum (0..20) (\i. ca i * t pow i)`;
    `sum (0..30) (\i. cb i * t pow i)`] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_LT_MUL] THEN
  CONJ_TAC THEN MATCH_MP_TAC HTA_INTEGER_POLY THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = b * a * c`];
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = a * b * c`]] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED]);;

let HTA_NONINTEGER_GAP = prove
 (`!y. ~integer y ==> ?e. &0 < e /\ !n. integer n ==> e <= abs(n - y)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `y:real` FLOOR) THEN
  MP_TAC(SPEC `y:real` REAL_FLOOR_LT_REFL) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `min (y - floor y) (floor y + &1 - y)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`floor y`; `n:real`] REAL_LT_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Polynomial functions: products of coefficient sums, and psi_3 of the      *)
(* family at a polynomial is a polynomial in t, so it is eventually          *)
(* nonzero unless it vanishes identically.                                   *)
(* ------------------------------------------------------------------------- *)

let HTA_PF_MUL = prove
 (`!m n (b:num->real) (c:num->real).
        ?d. !x. sum(0..m) (\i. b i * x pow i) *
                sum(0..n) (\i. c i * x pow i) =
                sum(0..m+n) (\i. d i * x pow i)`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [EXISTS_TAC `\i. (b:num->real) i * c 0` THEN
    REWRITE_TAC[SUM_SING_NUMSEG; real_pow; REAL_MUL_RID; ADD_CLAUSES] THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN GEN_TAC THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_TAC `d0:num->real` o
      SPECL [`b:num->real`; `c:num->real`]) THEN
    EXISTS_TAC
     `\i. (if i <= m + n then (d0:num->real) i else &0) +
          (if SUC n <= i then b(i - SUC n) * c(SUC n) else &0)` THEN
    X_GEN_TAC `x:real` THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_ADD_LDISTRIB] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG] THEN
    BINOP_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; SUM_CLAUSES_NUMSEG; LE_0] THEN
      REWRITE_TAC[ARITH_RULE `~(SUC(m + n) <= m + n)`; REAL_MUL_LZERO;
                  REAL_ADD_RID] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[];
      REWRITE_TAC[COND_RAND; COND_RATOR; REAL_MUL_LZERO] THEN
      REWRITE_TAC[GSYM SUM_RESTRICT_SET; IN_NUMSEG] THEN
      REWRITE_TAC[ARITH_RULE
       `(0 <= i /\ i <= m + SUC n) /\ SUC n <= i <=>
        SUC n <= i /\ i <= m + SUC n`] THEN
      REWRITE_TAC[GSYM numseg] THEN
      ONCE_REWRITE_TAC[prove
       (`SUC n..m + SUC n = 0 + SUC n..m + SUC n`,
        REWRITE_TAC[ADD_CLAUSES])] THEN
      REWRITE_TAC[SUM_OFFSET; ADD_SUB; REAL_POW_ADD] THEN
      REWRITE_TAC[GSYM SUM_RMUL] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      REAL_ARITH_TAC]]);;

let HTA_PSI3_POLY = prove
 (`!ca cb g.
        ?q. !t. &3 * sum (0..10) (\i. g i * t pow i) pow 4 +
                &6 * sum (0..20) (\i. ca i * t pow i) *
                     sum (0..10) (\i. g i * t pow i) pow 2 +
                &12 * sum (0..30) (\i. cb i * t pow i) *
                      sum (0..10) (\i. g i * t pow i) -
                sum (0..20) (\i. ca i * t pow i) pow 2 =
                sum (0..40) (\i. q i * t pow i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`10`; `10`; `g:num->real`; `g:num->real`] HTA_PF_MUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `d1:num->real`) THEN
  MP_TAC(SPECL [`20`; `20`; `d1:num->real`; `d1:num->real`] HTA_PF_MUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `d2:num->real`) THEN
  MP_TAC(SPECL [`20`; `20`; `ca:num->real`; `d1:num->real`] HTA_PF_MUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `d3:num->real`) THEN
  MP_TAC(SPECL [`30`; `10`; `cb:num->real`; `g:num->real`] HTA_PF_MUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `d4:num->real`) THEN
  MP_TAC(SPECL [`20`; `20`; `ca:num->real`; `ca:num->real`] HTA_PF_MUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `d5:num->real`) THEN
  EXISTS_TAC
   `\i. &3 * (d2:num->real) i + &6 * d3 i + &12 * d4 i - d5 i` THEN
  X_GEN_TAC `t:real` THEN
  REWRITE_TAC[REAL_ARITH `(x:real) pow 4 = (x * x) * (x * x)`;
              REAL_POW_2] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB; SUM_ADD_NUMSEG;
              SUM_SUB_NUMSEG; GSYM REAL_MUL_ASSOC; SUM_LMUL]);;

let HTA_PSI3_EVENTUALLY = prove
 (`!ca cb g.
        (?t. ~(&3 * sum (0..10) (\i. g i * t pow i) pow 4 +
               &6 * sum (0..20) (\i. ca i * t pow i) *
                    sum (0..10) (\i. g i * t pow i) pow 2 +
               &12 * sum (0..30) (\i. cb i * t pow i) *
                     sum (0..10) (\i. g i * t pow i) -
               sum (0..20) (\i. ca i * t pow i) pow 2 = &0))
        ==> ?B. !t. B <= abs t
                    ==> ~(&3 * sum (0..10) (\i. g i * t pow i) pow 4 +
                          &6 * sum (0..20) (\i. ca i * t pow i) *
                               sum (0..10) (\i. g i * t pow i) pow 2 +
                          &12 * sum (0..30) (\i. cb i * t pow i) *
                                sum (0..10) (\i. g i * t pow i) -
                          sum (0..20) (\i. ca i * t pow i) pow 2 = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`ca:num->real`; `cb:num->real`; `g:num->real`]
    HTA_PSI3_POLY) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->real` (fun th -> REWRITE_TAC[th])) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`40`; `q:num->real`] REAL_POLYFUN_FINITE_ROOTS) THEN
  MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM; REAL_POLYFUN_EQ_0] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP];
    DISCH_THEN(MP_TAC o ISPEC `abs:real->real` o
      MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN EXISTS_TAC `a + &1` THEN
    X_GEN_TAC `t:real` THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Tenth finite differences of a polynomial of degree 10 along an            *)
(* arithmetic progression, with error bounds and integrality.                *)
(* ------------------------------------------------------------------------- *)

let HTA_DIFF10 = prove
 (`!p a h (f:num->real).
        (!l. f l = sum (0..10) (\i. p i * (a + &l * h) pow i))
        ==> f 10 - &10 * f 9 + &45 * f 8 - &120 * f 7 + &210 * f 6 -
            &252 * f 5 + &210 * f 4 - &120 * f 3 + &45 * f 2 -
            &10 * f 1 + f 0 =
            &3628800 * h pow 10 * p 10`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC REAL_RING);;

let HTA_DIFF10_BOUND = prove
 (`!(u:num->real) (v:num->real) e.
        (!l. l <= 10 ==> abs(u l - v l) <= e)
        ==> abs((u 10 - &10 * u 9 + &45 * u 8 - &120 * u 7 + &210 * u 6 -
                 &252 * u 5 + &210 * u 4 - &120 * u 3 + &45 * u 2 -
                 &10 * u 1 + u 0) -
                (v 10 - &10 * v 9 + &45 * v 8 - &120 * v 7 + &210 * v 6 -
                 &252 * v 5 + &210 * v 4 - &120 * v 3 + &45 * v 2 -
                 &10 * v 1 + v 0)) <= &1024 * e`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun n -> FIRST_ASSUM(MP_TAC o SPEC (mk_small_numeral n)))
    (0--10) THEN
  REWRITE_TAC[ARITH; REAL_ABS_BOUNDS] THEN
  REAL_ARITH_TAC);;

let HTA_DIFF10_INTEGER = prove
 (`!N (u:num->real).
        (!l. l <= 10 ==> integer(N * u l))
        ==> integer(N * (u 10 - &10 * u 9 + &45 * u 8 - &120 * u 7 +
                         &210 * u 6 - &252 * u 5 + &210 * u 4 -
                         &120 * u 3 + &45 * u 2 - &10 * u 1 + u 0))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun n -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ARITH] o
                                  SPEC (mk_small_numeral n)))
    (0--10) THEN
  REWRITE_TAC[REAL_RING
   `N * (u10 - &10 * u9 + &45 * u8 - &120 * u7 + &210 * u6 - &252 * u5 +
         &210 * u4 - &120 * u3 + &45 * u2 - &10 * u1 + u0) =
    N * u10 - &10 * (N * u9) + &45 * (N * u8) - &120 * (N * u7) +
    &210 * (N * u6) - &252 * (N * u5) + &210 * (N * u4) -
    &120 * (N * u3) + &45 * (N * u2) - &10 * (N * u1) + N * u0`] THEN
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC(CONJUNCT1 INTEGER_CLOSED);
    MATCH_MP_TAC INTEGER_ADD THEN CONJ_TAC;
    MATCH_MP_TAC INTEGER_SUB THEN CONJ_TAC;
    MATCH_MP_TAC INTEGER_MUL THEN CONJ_TAC]));;

let HTA_IRR_FINAL = prove
 (`!X Y C t.
        abs(X - Y) <= &1024 * (C / t)
        ==> !N e. &0 < N /\ &0 < C /\ &0 < e /\ (&1024 * N * C) / e < t
                  ==> abs(N * X - N * Y) < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `(&1024 * N * C) / e` THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0 < &1024`];
    ALL_TAC] THEN
  UNDISCH_TAC `(&1024 * N * C) / e < t` THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < N ==> abs N = N`] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `N * &1024 * (C / t)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    SUBGOAL_THEN `N * &1024 * (C / t) = (&1024 * N * C) / t` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let HTA_DIFF10_IRR = prove
 (`!p a h (u:num->real) N C e t w.
        (!l. l <= 10
             ==> integer(N * u l) /\
                 abs(u l - sum (0..10) (\i. p i * (a + &l * h) pow i))
                 <= C / t) /\
        &0 < N /\ &0 < C /\ &0 < e /\ (&1024 * N * C) / e < t /\
        w = N * &3628800 * h pow 10 * p 10 /\
        (!n. integer n ==> e <= abs(n - w))
        ==> F`,
  REPEAT GEN_TAC THEN INTRO_TAC "facts N0 C0 e0 big w gap" THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num->real`; `a:real`; `h:real`;
    `\l. sum (0..10) (\i. (p:num->real) i * (a + &l * h) pow i)`]
   HTA_DIFF10)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "diff") THEN
  MP_TAC(BETA_RULE(ISPECL
   [`u:num->real`;
    `\l. sum (0..10) (\i. (p:num->real) i * (a + &l * h) pow i)`;
    `C / t`] HTA_DIFF10_BOUND)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "diff" SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`N:real`; `e:real`] o MATCH_MP HTA_IRR_FINAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:real`; `u:num->real`] HTA_DIFF10_INTEGER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "gap" (MP_TAC o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two kinds of branches: a rational approximant is excluded for         *)
(* large m, an irrational one on every 11-term progression far out.          *)
(* ------------------------------------------------------------------------- *)

let HTA_LE_MULT = prove
 (`!M m. ~(M = 0) ==> m <= M * m`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC);;

let HTA_CLOSE_INTEGERS = prove
 (`!K N x P C t.
        integer K /\ &0 < K /\ integer N /\ &0 < N /\ &0 < t /\
        K * N * C < t /\ abs(x - P) <= C / t /\
        integer(N * x) /\ integer(K * P)
        ==> x = P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`K * N * x:real`; `N * K * P:real`] REAL_EQ_INTEGERS) THEN
  ASM_SIMP_TAC[INTEGER_MUL] THEN
  MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_RING `K * N * x - N * K * P = (K * N) * (x - P)`] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(K * N) * C / t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
      SUBGOAL_THEN `(K * N) * C / t = (K * N * C) / t` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]];
    UNDISCH_TAC `&0 < K` THEN UNDISCH_TAC `&0 < N` THEN
    CONV_TAC REAL_FIELD]);;

let HTA_RATIONAL_BRANCH = prove
 (`!R N C M (p:num->real).
        integer N /\ &0 < N /\ ~(M = 0) /\ (!i. rational(p i)) /\
        (!t x. integer t /\ R t x ==> integer(N * x)) /\
        (?B. !t. B <= abs t ==> ~R t (sum (0..10) (\i. p i * t pow i)))
        ==> ?b. !m. b <= m
                    ==> ~(?x. R (&(M * m)) x /\
                              abs(x - sum (0..10) (\i. p i * &(M * m) pow i))
                              <= C / &(M * m))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "intN N0 M0 rat Nprop (@B. Bprop)" THEN
  MP_TAC(SPECL [`10`; `p:num->real`] HTA_COMMON_DENOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `abs B + abs(K * N * C) + &1` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `n:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&n <= &(M * m)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[HTA_LE_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = sum (0..10) (\i. p i * &(M * m) pow i)` ASSUME_TAC THENL
   [MATCH_MP_TAC HTA_CLOSE_INTEGERS THEN
    MAP_EVERY EXISTS_TAC [`K:real`; `N:real`; `C:real`; `&(M * m)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      USE_THEN "Nprop" MATCH_MP_TAC THEN
      EXISTS_TAC `&(M * m)` THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
      MATCH_MP_TAC HTA_INTEGER_POLY THEN ASM_REWRITE_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  USE_THEN "Bprop" (MP_TAC o SPEC `&(M * m)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o lhs o concl)) THEN
  ASM_REWRITE_TAC[]);;

let HTA_IRRATIONAL_BRANCH = prove
 (`!R N C M (p:num->real) d.
        integer N /\ &0 < N /\ &0 < C /\ ~(M = 0) /\ ~(d = 0) /\
        ~rational(p 10) /\
        (!t x. integer t /\ R t x ==> integer(N * x))
        ==> ?b. !m. b <= m
                    ==> ~(!l. l <= 10
                              ==> ?x. R (&(M * (m + l * d))) x /\
                                      abs(x - sum (0..10)
                                        (\i. p i * &(M * (m + l * d)) pow i))
                                      <= C / &(M * (m + l * d)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "intN N0 C0 M0 d0 irr Nprop" THEN
  ABBREV_TAC `c = N * &3628800 * (&M * &d) pow 10` THEN
  SUBGOAL_THEN `~(c = &0) /\ rational c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RATIONAL_MUL THEN ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
      MATCH_MP_TAC RATIONAL_MUL THEN REWRITE_TAC[RATIONAL_NUM] THEN
      MATCH_MP_TAC RATIONAL_POW THEN MATCH_MP_TAC RATIONAL_MUL THEN
      REWRITE_TAC[RATIONAL_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~integer(c * (p:num->real) 10)` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "irr" MP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p:num->real) 10 = (c * p 10) / c` SUBST1_TAC THENL
     [UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC RATIONAL_DIV THEN ASM_SIMP_TAC[RATIONAL_INTEGER]];
    ALL_TAC] THEN
  MP_TAC(SPEC `c * (p:num->real) 10` HTA_NONINTEGER_GAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gap"))) THEN
  MP_TAC(SPEC `(&1024 * N * C) / e` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `(n:num) + 1` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:num->real` (LABEL_TAC "xf")) THEN
  SUBGOAL_THEN `(&1024 * N * C) / e < &(M * m)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&n` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[HTA_LE_MULT] THEN UNDISCH_TAC `(n:num) + 1 <= m` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(M * m)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `(&1024 * N * C) / e` THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0 < &1024`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num->real`; `&M * &m`; `&M * &d`; `xf:num->real`;
                 `N:real`; `C:real`; `e:real`; `&(M * m)`;
                 `c * (p:num->real) 10`] HTA_DIFF10_IRR) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "xf" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "Nprop" MATCH_MP_TAC THEN
      EXISTS_TAC `&(M * (m + l * d))` THEN
      ASM_REWRITE_TAC[INTEGER_CLOSED];
      SUBGOAL_THEN `&M * &m + &l * (&M * &d) = &(M * (m + l * d))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
        CONV_TAC REAL_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `C / &(M * (m + l * d))` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE; LE_MULT_LCANCEL] THEN ARITH_TAC];
    EXPAND_TAC "c" THEN REWRITE_TAC[REAL_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* van der Waerden's theorem combines the branches.                          *)
(* ------------------------------------------------------------------------- *)

let HTA_VDW_APPLY = prove
 (`!(good:num->num->bool) r m1.
        (!m. m1 <= m ==> ?j. j < r /\ good m j) /\
        (!j d. j < r /\ ~(d = 0)
               ==> ?b. !m. b <= m ==> ~(!l. l <= 10 ==> good (m + l * d) j))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "col") MP_TAC) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:num->num->num` (LABEL_TAC "bf")) THEN
  MP_TAC(SPECL [`11`; `r:num`] VAN_DER_WAERDEN_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (LABEL_TAC "vdw")) THEN
  SUBGOAL_THEN
   `?S. (m1:num) <= S /\
        !j d. j < r /\ d <= (w:num) ==> (bf:num->num->num) j d <= S`
  (X_CHOOSE_THEN `S:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Sb")))
  THENL
   [MP_TAC(ISPECL [`\z. (bf:num->num->num) (FST z) (SND z)`;
                   `{j:num | j < r} CROSS {d:num | d <= w}`]
      UPPER_BOUND_FINITE_SET) THEN
    SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN EXISTS_TAC `a + m1:num` THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `x <= a ==> x <= a + m1:num`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = \i. @j. j < r /\ (good:num->num->bool) (S + i) j` THEN
  SUBGOAL_THEN `!i. (c:num->num) i < r /\ good (S + i) (c i)`
    (LABEL_TAC "c") THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "col" MATCH_MP_TAC THEN
    UNDISCH_TAC `(m1:num) <= S` THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "vdw" (MP_TAC o SPEC `c:num->num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `d:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))) THEN
  USE_THEN "bf" (MP_TAC o SPECL [`(c:num->num) a`; `d:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `0 < (d:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `S + a:num`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x <= S ==> x <= S + a:num`) THEN
    USE_THEN "Sb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a + 11 * d <= (w:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  USE_THEN "mono" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `(l:num) <= 10` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "c" (MP_TAC o CONJUNCT2 o SPEC `a + l * d:num`) THEN
  REWRITE_TAC[ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The specialization theorem.                                               *)
(* ------------------------------------------------------------------------- *)

let PSI3_SPECIALIZATION_NO_ROOT = prove
 (`!ca cb M m0.
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        ~(&4 * ca 20 pow 3 + &27 * cb 30 pow 2 = &0) /\
        (!N g. (!i. rational(g i))
               ==> ?t. rational t /\
                       ~(ec_psi3 (rational_field,&0,&0,&0,
                                  sum (0..20) (\i. ca i * t pow i),
                                  sum (0..30) (\i. cb i * t pow i))
                          (sum (0..N) (\i. g i * t pow i)) = &0)) /\
        ~(M = 0)
        ==> ?m. m0 <= m /\
                !x. rational x
                    ==> ~(ec_psi3 (rational_field,&0,&0,&0,
                                   sum (0..20) (\i. ca i * &(M * m) pow i),
                                   sum (0..30) (\i. cb i * &(M * m) pow i))
                           x = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HTA_PSI3_REAL] THEN
  INTRO_TAC "ra rb disc nopoly M0" THEN
  MP_TAC(SPECL [`ca:num->real`; `cb:num->real`] HTA_ROOT_DENOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Nprop")))) THEN
  MP_TAC(SPECL [`ca:num->real`; `cb:num->real`; `(ca:num->real) 20`;
                `(cb:num->real) 30`] PSI3_REAL_BRANCHES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `T0:real`
    (X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `ps:num->num->real`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "brr") (LABEL_TAC "apx"))))))) THEN
  MATCH_MP_TAC(MESON[] `(~(?m:num. P m) ==> F) ==> ?m. P m`) THEN
  DISCH_THEN(LABEL_TAC "neg" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  MP_TAC(SPEC `T0:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  MP_TAC(ISPECL
   [`\m j. ?x. (rational x /\
                &3 * x pow 4 +
                &6 * sum (0..20) (\i. (ca:num->real) i * &(M * m) pow i) *
                     x pow 2 +
                &12 * sum (0..30) (\i. (cb:num->real) i * &(M * m) pow i) *
                      x -
                sum (0..20) (\i. ca i * &(M * m) pow i) pow 2 = &0) /\
               abs(x - sum (0..10)
                         (\i. (ps:num->num->real) j i * &(M * m) pow i))
               <= C / &(M * m)`;
    `r:num`; `m0 + n0 + 1`] HTA_VDW_APPLY) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "neg" (MP_TAC o SPEC `m:num`) THEN
    SUBGOAL_THEN `(m0:num) <= m` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `m0 + n0 + 1 <= m` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    USE_THEN "apx" (MP_TAC o SPECL
     [`&(M * m)`; `x:real`;
      `sum (0..20) (\i. (ca:num->real) i * &(M * m) pow i)`;
      `sum (0..30) (\i. (cb:num->real) i * &(M * m) pow i)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n0` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `m:num` THEN CONJ_TAC THENL
       [UNDISCH_TAC `m0 + n0 + 1 <= m` THEN ARITH_TAC;
        MATCH_MP_TAC HTA_LE_MULT THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[REAL_ABS_NUM]] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `d:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `rational((ps:num->num->real) j 10)` THENL
   [SUBGOAL_THEN `!i. rational((ps:num->num->real) j i)` ASSUME_TAC THENL
     [USE_THEN "brr" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`ca:num->real`; `cb:num->real`; `(ps:num->num->real) j`]
      HTA_PSI3_EVENTUALLY) THEN
    ANTS_TAC THENL
     [USE_THEN "nopoly" (MP_TAC o SPECL [`10`; `(ps:num->num->real) j`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "Bp"))] THEN
    MP_TAC(ISPECL
     [`\t x. rational x /\
             &3 * x pow 4 +
             &6 * sum (0..20) (\i. (ca:num->real) i * t pow i) * x pow 2 +
             &12 * sum (0..30) (\i. (cb:num->real) i * t pow i) * x -
             sum (0..20) (\i. ca i * t pow i) pow 2 = &0`;
      `N:real`; `C:real`; `M:num`; `(ps:num->num->real) j`]
     HTA_RATIONAL_BRANCH) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `B:real` THEN
      USE_THEN "Bp" (fun th -> MESON_TAC[th]);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (LABEL_TAC "b")) THEN
    EXISTS_TAC `b:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LE_0; MULT_CLAUSES; ADD_CLAUSES] THEN
    REMOVE_THEN "b" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`\t x. rational x /\
             &3 * x pow 4 +
             &6 * sum (0..20) (\i. (ca:num->real) i * t pow i) * x pow 2 +
             &12 * sum (0..30) (\i. (cb:num->real) i * t pow i) * x -
             sum (0..20) (\i. ca i * t pow i) pow 2 = &0`;
      `N:real`; `C:real`; `M:num`; `(ps:num->num->real) j`; `d:num`]
     HTA_IRRATIONAL_BRANCH) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rshilbert_iface;;
type_invention_error := ellport_rshilbert_tie;;
