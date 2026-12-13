(* ========================================================================= *)
(* Haar measure on nonarchimedean local fields and on Q_p.                   *)
(*                                                                           *)
(* Generic setting LF(k,f,c,q,R): k a field with a nonarchimedean absolute   *)
(* value f whose nonzero values are exactly the c zpow n (n:int, &1 < c), a  *)
(* finite set R SUBSET k of CARD R = q residue representatives (f <= &1 on   *)
(* R, every x with f x <= &1 has exactly one r IN R with f(x - r) < &1) and  *)
(* a compact closed unit ball. The balls B(a,n) = mcball                     *)
(* (absolute_value_metric k f) (a,c zpow n) split into q balls of the next   *)
(* level, and the covering measure caratheodory_measure (ring_carrier k)     *)
(* with costs {(B(b,m),&q zpow m)} gives every ball B(a,n) the value &q zpow *)
(* n.                                                                        *)
(*                                                                           *)
(* Main results: LF_RADON (the ball measure is a Radon measure for the       *)
(* metric topology), LF_HAAR (it is a Haar measure of the additive group     *)
(* ring_additive_group k), QP_LF (Q_p with c = &2, q = p and R the residues  *)
(* of 0, ..., p - 1 is an instance) and QP_HAAR (a Haar measure on Q_p with  *)
(* measure_value of Z_p equal to &1). These need FLT/measureproduct.ml:      *)
(* PUSHFORWARD_INVARIANT_FINITE, PROD_PUSHFORWARD_INVARIANT (products of     *)
(* measure-preserving bijections preserve prod_measure),                     *)
(* LEBESGUE_MEASURE_TRANSLATION, LF_SIGMA_FINITE, LF_ADD_INVARIANT and the   *)
(* product of Lebesgue measure on real^N with the local-field measure:       *)
(* RLF_SIGMA_FINITE, RLF_RECTANGLE_SETS, RLF_TRANSLATION_INVARIANT and       *)
(* RQP_UNIT_BOX (the unit cube times Z_p has measure &1).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 75 theorems of this file are kept.  *)

needs "FLT/measurespace.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/localfield_topology.ml";;

(* ------------------------------------------------------------------------- *)
(* The ball costs: the covering sums of a ball and its value &q zpow n;      *)
(* balls are open and compact.                                               *)
(* ------------------------------------------------------------------------- *)

let LF_SUM_MEMBER = prove
 (`!(g:B->real) s x. FINITE s /\ (!y. y IN s ==> &0 <= g y) /\ x IN s
                     ==> g x <= sum s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{x:B}`; `s:B->bool`; `g:B->real`] SUM_SUBSET_SIMPLE) THEN
  ASM_SIMP_TAC[SUM_SING; IN_DIFF; SING_SUBSET]);;

let LF_SUMS_ONE = prove
 (`!x. ((\n. if n = 0 then x else &0) real_sums x) (from 0)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`(\n. if n = 0 then x else &0):num->real`; `{0:num}`;
                 `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
  REWRITE_TAC[FROM_0; INTER_UNIV; FINITE_SING; IN_SING; SUM_SING] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Balls are measurable for the ball measure.                                *)
(* ------------------------------------------------------------------------- *)

let COVERING_INF_FINITE_UNIONS = prove
 (`!(p:(A->bool)#real->bool) (e:B->A->bool).
        (!z. z IN p ==> &0 <= SND z)
        ==> !s. FINITE s
                ==> (!i. i IN s ==> ~(covering_sums p (e i) = {}))
                    ==> ~(covering_sums p (UNIONS (IMAGE e s)) = {}) /\
                        inf(covering_sums p (UNIONS (IMAGE e s))) <=
                        sum s (\i. inf(covering_sums p (e i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; SUM_CLAUSES; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[COVERING_INF_EMPTY; REAL_LE_REFL] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[COVERING_SUMS_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_INSERT] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `(e:B->A->bool) x`;
                 `UNIONS(IMAGE (e:B->A->bool) s)`] COVERING_INF_UNION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let COVERING_SUMS_COST = prove
 (`!(p:(A->bool)#real->bool) z. z IN p ==> SND z IN covering_sums p (FST z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[covering_sums] THEN
  GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
  EXISTS_TAC `\i:num. if i = 0 then (z:(A->bool)#real) else ({},&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXISTS_TAC `0:num` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC `SND(z:(A->bool)#real)` LF_SUMS_ONE) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[]]);;

let CARA_FROM_COSTS = prove
 (`!(u:A->bool) (p:(A->bool)#real->bool) s.
        (!z. z IN p ==> &0 <= SND z) /\ s SUBSET u /\
        (!z. z IN p
             ==> inf(covering_sums p (FST z INTER s)) +
                 inf(covering_sums p (FST z DIFF s)) <= SND z)
        ==> s IN measure_sets(caratheodory_measure u p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pos su cost" THEN
  USE_THEN "pos" (fun th -> REWRITE_TAC[MATCH_MP CARATHEODORY_MEASURE th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "su" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_INF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN DISCH_THEN(LABEL_TAC "r") THEN
  USE_THEN "r" (MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM] o
                REWRITE_RULE[covering_sums]) THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:num->(A->bool)#real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cp")
     (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cs")))) THEN
  SUBGOAL_THEN
   `!n. ~(covering_sums (p:(A->bool)#real->bool)
            (FST((cv:num->(A->bool)#real) n)) = {})`
  (LABEL_TAC "ne") THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    USE_THEN "cp" (DISJ_CASES_TAC o SPEC `n:num`) THENL
     [EXISTS_TAC `SND((cv:num->(A->bool)#real) n)` THEN
      MATCH_MP_TAC COVERING_SUMS_COST THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `&0:real` THEN ASM_REWRITE_TAC[COVERING_SUMS_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(covering_sums (p:(A->bool)#real->bool)
            (FST((cv:num->(A->bool)#real) n) INTER s) = {}) /\
        ~(covering_sums p (FST(cv n) DIFF s) = {})`
  (LABEL_TAC "ne2") THENL
   [X_GEN_TAC `n:num` THEN CONJ_TAC THEN
    MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
    EXISTS_TAC `FST((cv:num->(A->bool)#real) n)` THEN
    ASM_REWRITE_TAC[INTER_SUBSET; SUBSET_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. &0 <= inf(covering_sums (p:(A->bool)#real->bool)
                   (FST((cv:num->(A->bool)#real) n) INTER s)) /\
        &0 <= inf(covering_sums p (FST(cv n) DIFF s)) /\
        inf(covering_sums p (FST(cv n) INTER s)) +
        inf(covering_sums p (FST(cv n) DIFF s)) <= SND(cv n)`
  (LABEL_TAC "le") THENL
   [X_GEN_TAC `n:num` THEN
    USE_THEN "ne2" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    ASM_SIMP_TAC[COVERING_INF_POS] THEN
    USE_THEN "cp" (DISJ_CASES_TAC o SPEC `n:num`) THENL
     [USE_THEN "cost" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[INTER_EMPTY; EMPTY_DIFF] THEN
      ASM_SIMP_TAC[COVERING_INF_EMPTY] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?l1 l2. ((\n. inf(covering_sums (p:(A->bool)#real->bool)
                   (FST((cv:num->(A->bool)#real) n) INTER s))) real_sums l1)
            (from 0) /\
            ((\n. inf(covering_sums p (FST(cv n) DIFF s))) real_sums l2)
            (from 0)`
  (X_CHOOSE_THEN `l1:real` (X_CHOOSE_THEN `l2:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")))) THENL
   [REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM;
                GSYM real_summable] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. SND((cv:num->(A->bool)#real) n)` THEN
    (CONJ_TAC THENL
      [REWRITE_TAC[real_summable] THEN EXISTS_TAC `r:real` THEN
       USE_THEN "cs" ACCEPT_TAC;
       EXISTS_TAC `0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
       REWRITE_TAC[] THEN USE_THEN "le" (MP_TAC o SPEC `n:num`) THEN
       REAL_ARITH_TAC]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                 `\n. FST((cv:num->(A->bool)#real) n) INTER s`; `l1:real`]
         COVERING_INF_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "i1")) THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                 `\n. FST((cv:num->(A->bool)#real) n) DIFF s`; `l2:real`]
         COVERING_INF_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u2") (LABEL_TAC "i2")) THEN
  SUBGOAL_THEN
   `(e:A->bool) INTER s SUBSET
    UNIONS {FST((cv:num->(A->bool)#real) n) INTER s | n IN (:num)} /\
    e DIFF s SUBSET UNIONS {FST(cv n) DIFF s | n IN (:num)}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM;
                IN_UNIV] THEN
    CONJ_TAC THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    USE_THEN "cc" (MP_TAC o SPEC `y:A` o
      REWRITE_RULE[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `(e:A->bool) INTER s`;
    `UNIONS {FST((cv:num->(A->bool)#real) n) INTER s | n IN (:num)}`]
    COVERING_INF_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m1")) THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `(e:A->bool) DIFF s`;
    `UNIONS {FST((cv:num->(A->bool)#real) n) DIFF s | n IN (:num)}`]
    COVERING_INF_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m2")) THEN
  SUBGOAL_THEN `(l1:real) + l2 <= r` (LABEL_TAC "lr") THENL
   [MATCH_MP_TAC REAL_SERIES_LE THEN
    EXISTS_TAC
     `\n. inf(covering_sums (p:(A->bool)#real->bool)
                (FST((cv:num->(A->bool)#real) n) INTER s)) +
          inf(covering_sums p (FST(cv n) DIFF s))` THEN
    EXISTS_TAC `\n. SND((cv:num->(A->bool)#real) n)` THEN
    EXISTS_TAC `from 0` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "s1" (fun th1 -> USE_THEN "s2" (fun th2 ->
        MP_TAC(MATCH_MP REAL_SERIES_ADD (CONJ th1 th2)))) THEN
      REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      USE_THEN "cs" ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "le" (MP_TAC o SPEC `i:num`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l MP_TAC) ["m1"; "m2"; "i1"; "i2"; "lr"] THEN
  MATCH_ACCEPT_TAC(REAL_ARITH
   `!a b x y l1 l2 r:real. l1 + l2 <= r ==> y <= l2 ==> x <= l1 ==>
                           b <= y ==> a <= x ==> a + b <= r`));;

(* ------------------------------------------------------------------------- *)
(* Countably many balls, open and Borel sets, inner and outer regularity:    *)
(* the ball measure is Radon (LF_RADON).                                     *)
(* ------------------------------------------------------------------------- *)

let CARA_MEASURE_CARRIER = prove
 (`!u (p:(A->bool)#real->bool).
        (!z. z IN p ==> &0 <= SND z)
        ==> measure_carrier(caratheodory_measure u p) = u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_carrier] THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`] CARA_CARRIER) THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:A->bool`
      (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[]]);;

let REAL_INV_SUC_ZERO = prove
 (`!v:real. &0 <= v /\ (!j. v < inv(&(SUC j))) ==> v = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[REAL_ARCH_INV]) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `PRE n`) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(PRE n) = n`] THEN
  ASM_REAL_ARITH_TAC);;

let COVERING_INF_APPROX = prove
 (`!p (e:A->bool) d.
        (!z. z IN p ==> &0 <= SND z) /\ ~(covering_sums p e = {}) /\ &0 < d
        ==> ?r. r IN covering_sums p e /\ r < inf(covering_sums p e) + d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `covering_sums (p:(A->bool)#real->bool) e` INF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `&0:real` THEN
    ASM_MESON_TAC[COVERING_SUMS_POS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPEC `inf(covering_sums (p:(A->bool)#real->bool) e) + d` o CONJUNCT2) THEN
  REWRITE_TAC[REAL_ARITH `!a d:real. a + d <= a <=> d <= &0`] THEN
  ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Translation invariance of covering measures and the Haar property         *)
(* (LF_HAAR).                                                                *)
(* ------------------------------------------------------------------------- *)

(* A special case of COVERING_SUMS_PREIMAGE_BIJ (FLT/measurespace.ml). *)
let COVERING_SUMS_PREIMAGE_EQ = prove
 (`!p u (f:A->A) g t.
        (!z. z IN p ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({x | x IN u /\ g x IN FST z},SND z) IN p) /\
        (!x. x IN u ==> f x IN u /\ g(f x) = x) /\
        (!x. x IN u ==> g x IN u /\ f(g x) = x) /\
        t SUBSET u
        ==> covering_sums p {x | x IN u /\ f x IN t} = covering_sums p t`,
  (* FLT/measurespace.ml *)
  MATCH_ACCEPT_TAC COVERING_SUMS_PREIMAGE_BIJ);;

(* A special case of CARA_PREIMAGE_SETS_BIJ (FLT/measurespace.ml). *)
let CARA_PREIMAGE_SETS = prove
 (`!u p (f:A->A) g s.
        (!z. z IN p ==> &0 <= SND z) /\
        (!z. z IN p ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({x | x IN u /\ g x IN FST z},SND z) IN p) /\
        (!x. x IN u ==> f x IN u /\ g(f x) = x) /\
        (!x. x IN u ==> g x IN u /\ f(g x) = x) /\
        s IN measure_sets(caratheodory_measure u p)
        ==> {x | x IN u /\ f x IN s} IN
            measure_sets(caratheodory_measure u p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pos pf pg fu gu s" THEN
  REMOVE_THEN "s" MP_TAC THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN INTRO_TAC "su cara" THEN
  CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC]
    THEN
  X_GEN_TAC `e:A->bool` THEN INTRO_TAC "eu ne" THEN
  SUBGOAL_THEN
   `e INTER {x | x IN u /\ (f:A->A) x IN s} =
    {x | x IN u /\ f x IN ({x | x IN u /\ (g:A->A) x IN e} INTER s)} /\
    e DIFF {x | x IN u /\ (f:A->A) x IN s} =
    {x | x IN u /\ f x IN ({x | x IN u /\ (g:A->A) x IN e} DIFF s)}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_DIFF] THEN
    X_GEN_TAC `y:A` THEN ASM_CASES_TAC `(y:A) IN u` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(e:A->bool) SUBSET u` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN u /\ (g:A->A) x IN e} INTER s SUBSET u /\
                {x | x IN u /\ (g:A->A) x IN e} DIFF s SUBSET u /\
                {x | x IN u /\ (g:A->A) x IN e} SUBSET u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_DIFF; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `covering_sums p {x | x IN u /\ (g:A->A) x IN e} = covering_sums p e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COVERING_SUMS_PREIMAGE_EQ THEN EXISTS_TAC `f:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `u:A->bool`; `f:A->A`; `g:A->A`;
                 `{x | x IN u /\ (g:A->A) x IN e} INTER s`]
    COVERING_SUMS_PREIMAGE_EQ) THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `u:A->bool`; `f:A->A`; `g:A->A`;
                 `{x | x IN u /\ (g:A->A) x IN e} DIFF s`]
    COVERING_SUMS_PREIMAGE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  USE_THEN "cara" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A special case of CARA_PUSHFORWARD_BIJ (FLT/measurespace.ml). *)
let CARA_PUSHFORWARD_INVARIANT = prove
 (`!u p (f:A->A) g.
        (!z. z IN p ==> &0 <= SND z) /\
        (!z. z IN p ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({x | x IN u /\ g x IN FST z},SND z) IN p) /\
        (!x. x IN u ==> f x IN u /\ g(f x) = x) /\
        (!x. x IN u ==> g x IN u /\ f(g x) = x)
        ==> pushforward_measure f u (caratheodory_measure u p) =
            caratheodory_measure u p`,
  REPEAT GEN_TAC THEN INTRO_TAC "pos pf pg fu gu" THEN
  SUBGOAL_THEN
   `!t. t IN measure_sets(caratheodory_measure u p) ==> (t:A->bool) SUBSET u`
  (LABEL_TAC "su") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[CARA_MEASURE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET u
        ==> ({x | x IN u /\ (f:A->A) x IN t} IN
             measure_sets(caratheodory_measure u p) <=>
             t IN measure_sets(caratheodory_measure u p))`
  (LABEL_TAC "seq") THENL
   [X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `t = {x | x IN u /\ (g:A->A) x IN {x | x IN u /\ (f:A->A) x IN t}}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `y:A` THEN ASM_CASES_TAC `(y:A) IN u` THEN
        ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(t:A->bool) SUBSET u` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CARA_PREIMAGE_SETS THEN EXISTS_TAC `f:A->A` THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CARA_PREIMAGE_SETS THEN EXISTS_TAC `g:A->A` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET u
        ==> covering_sums p {x | x IN u /\ (f:A->A) x IN t} =
            covering_sums p t`
  (LABEL_TAC "ceq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COVERING_SUMS_PREIMAGE_EQ THEN
    EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A`; `u:A->bool`;
                 `caratheodory_measure u (p:(A->bool)#real->bool)`]
    PUSHFORWARD_MEASURE) THEN
  ASM_SIMP_TAC[CARA_MEASURE_CARRIER] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "val"))) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:A->bool` THEN ASM_CASES_TAC `(t:A->bool) SUBSET u` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "su" (MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[];
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:A->bool` THEN ASM_CASES_TAC `(t:A->bool) SUBSET u` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "su" (MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
    ASM_CASES_TAC `(t:A->bool) SUBSET u` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `{x | x IN u /\ (f:A->A) x IN t} IN
        measure_finite(caratheodory_measure u p) <=>
        t IN measure_finite(caratheodory_measure u p)`
      ASSUME_TAC THENL
       [USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `(t:A->bool) IN measure_finite(caratheodory_measure u p)`
      THENL
       [REMOVE_THEN "val" (fun th ->
          MP_TAC(SPEC `{x | x IN u /\ (f:A->A) x IN t}` th) THEN
          MP_TAC(SPEC `t:A->bool` th)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MEASURE_VALUE_NOT_FINITE THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
      REMOVE_THEN "su" (MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC TAUT]]);;

let PUSHFORWARD_INVARIANT_FINITE = prove
 (`!(m:A measure_space) f s.
        (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
        pushforward_measure f (measure_carrier m) m = m /\
        s IN measure_finite m
        ==> {x | x IN measure_carrier m /\ f x IN s} IN measure_finite m /\
            measure_value m {x | x IN measure_carrier m /\ f x IN s} =
            measure_value m s`,
  REPEAT GEN_TAC THEN INTRO_TAC "fm eq s" THEN
  USE_THEN "s" (ASSUME_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
  USE_THEN "fm" (MP_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
  USE_THEN "eq" SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2
     (MP_TAC o SPEC `s:A->bool` o REWRITE_RULE[EXTENSION])
     (MP_TAC o SPEC `s:A->bool` o REWRITE_RULE[FUN_EQ_THM])))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let PROD_PUSHFORWARD_INVARIANT = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f1:A->A) g1 (f2:B->B) g2.
      (!x. x IN measure_carrier m1 ==> f1 x IN measure_carrier m1 /\ g1(f1 x) =
        x) /\
      (!x. x IN measure_carrier m1 ==> g1 x IN measure_carrier m1 /\ f1(g1 x) =
        x) /\
      (!y. y IN measure_carrier m2 ==> f2 y IN measure_carrier m2 /\ g2(f2 y) =
        y) /\
      (!y. y IN measure_carrier m2 ==> g2 y IN measure_carrier m2 /\ f2(g2 y) =
        y) /\
      pushforward_measure f1 (measure_carrier m1) m1 = m1 /\
      pushforward_measure g1 (measure_carrier m1) m1 = m1 /\
      pushforward_measure f2 (measure_carrier m2) m2 = m2 /\
      pushforward_measure g2 (measure_carrier m2) m2 = m2
      ==> pushforward_measure (\z. (f1(FST z),f2(SND z)))
            (measure_carrier m1 CROSS measure_carrier m2) (prod_measure m1 m2) =
          prod_measure m1 m2`,
  REPEAT GEN_TAC THEN INTRO_TAC "f1 g1 f2 g2 pf1 pg1 pf2 pg2" THEN
  REWRITE_TAC[prod_measure] THEN MATCH_MP_TAC CARA_PUSHFORWARD_INVARIANT THEN
  EXISTS_TAC `\z:A#B. ((g1:A->A)(FST z),(g2:B->B)(SND z))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC PROD_COSTS_POS;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A#B->bool)#real` THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (X_CHOOSE_THEN `t:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
        THEN
    REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `f1:A->A`; `s:A->bool`]
      PUSHFORWARD_INVARIANT_FINITE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `f2:B->B`; `t:B->bool`]
      PUSHFORWARD_INVARIANT_FINITE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`{x | x IN measure_carrier m1 /\ (f1:A->A) x IN s}`;
      `{y | y IN measure_carrier m2 /\ (f2:B->B) y IN t}`] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND]
      THEN
    MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A#B->bool)#real` THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (X_CHOOSE_THEN `t:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
        THEN
    REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `g1:A->A`; `s:A->bool`]
      PUSHFORWARD_INVARIANT_FINITE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `g2:B->B`; `t:B->bool`]
      PUSHFORWARD_INVARIANT_FINITE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`{x | x IN measure_carrier m1 /\ (g1:A->A) x IN s}`;
      `{y | y IN measure_carrier m2 /\ (g2:B->B) y IN t}`] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND]
      THEN
    MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
    ASM_SIMP_TAC[]]);;

let LEBESGUE_MEASURE_TRANSLATION = prove
 (`!a:real^N. pushforward_measure (\x. a + x) (:real^N) lebesgue_measure =
             lebesgue_measure`,
  GEN_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  MP_TAC(ISPECL [`\x:real^N. a + x`; `(:real^N)`;
                 `lebesgue_measure:(real^N)measure_space`]
    PUSHFORWARD_MEASURE) THEN
  REWRITE_TAC[IN_UNIV; SUBSET_UNIV; LEBESGUE_MEASURE_COMPONENTS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `!t. {x | a + x IN t} = IMAGE (\x:real^N. --a + x) t`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    MESON_TAC[VECTOR_ARITH `--a + (a + x):real^N = x`;
              VECTOR_ARITH `a + (--a + x):real^N = x`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; LEBESGUE_MEASURABLE_TRANSLATION];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; MEASURABLE_TRANSLATION_EQ];
    REWRITE_TAC[FUN_EQ_THM; MEASURABLE_TRANSLATION_EQ] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[MEASURE_TRANSLATION]]);;
