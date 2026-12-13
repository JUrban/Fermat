(* ========================================================================= *)
(* Compact operators on inner-product spaces of complex-valued functions     *)
(* (spectral core), over the vocabulary of FLT/cfunspectral.ml and the       *)
(* operator facts of FLT/cfunspecop.ml: for a symmetric compact operator t   *)
(* the orthogonal complement of the span of the eigenspaces with nonzero     *)
(* eigenvalue is the kernel of t; a subspace on which a compact operator     *)
(* acts as the identity is finite-dimensional; a subspace compatible with    *)
(* all high parts of t lies in the kernel of t or is finite-dimensional.     *)
(*                                                                           *)
(* Explicit constants only: no new definitions, no overloads, no infix       *)
(* or priority changes.                                                      *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   ORTHOGONAL_ISUP_EIGENSPACE_NE_ZERO_EQ_KER                               *)
(*   FINITE_DIMENSIONAL_OF_IS_COMPACT_OPERATOR_OF_FORALL_APPLY_EQ            *)
(*   LE_KER_OR_FINITE_DIMENSIONAL_OF_FORALL_INF_HIGH_PART_ORTHOGONAL         *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "FLT/cfunspecop.ml";;

(* ------------------------------------------------------------------------- *)
(* Norms of differences.                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The norm of a difference is symmetric.                                    *)
(* ------------------------------------------------------------------------- *)

let IPS_NORM_SUB_SYM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex) (y:A->complex).
        ips_space s ip /\ x IN s /\ y IN s
        ==> ips_norm ip (\a. x a - y a) = ips_norm ip (\a. y a - x a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `--Cx(&1)`;
                 `\a:A. (x:A->complex) a - y a`] IPS_NORM_MUL)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_1; REAL_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The triangle inequality for norms of differences.                         *)
(* ------------------------------------------------------------------------- *)

let IPS_NORM_SUB_TRIANGLE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex) (y:A->complex) (z:A->complex).
        ips_space s ip /\ x IN s /\ y IN s /\ z IN s
        ==> ips_norm ip (\a. x a - z a) <=
            ips_norm ip (\a. x a - y a) + ips_norm ip (\a. y a - z a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s /\
                (\a:A. (y:A->complex) a - z a) IN s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (x:A->complex) a - y a`;
                 `\a:A. (y:A->complex) a - z a`] IPS_NORM_TRIANGLE)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a symmetric compact operator and its eigenspaces.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* For a symmetric compact operator t the orthogonal complement of the span  *)
(* of the eigenspaces of t with nonzero eigenvalue is the kernel of t.       *)
(* Setting: ips_space s ip (functions A->complex, pre-Hilbert, no            *)
(* completeness), ips_linear on s (no boundedness), subspaces with explicit  *)
(* closure, ips_orthogonal s ip. The span of the eigenspaces is ips_span of  *)
(* their UNIONS.                                                             *)
(* ------------------------------------------------------------------------- *)

let ORTHOGONAL_ISUP_EIGENSPACE_NE_ZERO_EQ_KER =
  let EST_TT = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (w:(A->complex)->bool) (m:real)
    (x:A->complex).
        ips_space s ip /\ ips_symmetric s ip t /\ w SUBSET s /\
        (!z. z IN w ==> t z IN w) /\
        (!z. z IN w ==> ips_norm ip (t z) <= m * ips_norm ip z) /\ x IN w
        ==> ips_norm ip (\a. t (t x) a - Cx(m pow 2) * x a) pow 2 <=
            m pow 2 * (m pow 2 * ips_norm ip x pow 2 -
                       ips_norm ip (t x) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:(A->complex)->(A->complex)) x IN w /\ t (t x) IN w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A->complex) IN s /\ (t:(A->complex)->(A->complex)) x IN s /\
                t (t x) IN s` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a. Cx(m pow 2) * (x:A->complex) a) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `(t:(A->complex)->(A->complex)) (t x)`;
                 `\a. Cx(m pow 2) * (x:A->complex) a`] IPS_NORM_SUB_POW2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(ip:(A->complex)->(A->complex)->complex) (t (t x))
                  (\a. Cx(m pow 2) * (x:A->complex) a) =
                Cx(m pow 2) * Cx(ips_norm ip (t x) pow 2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(ip:(A->complex)->(A->complex)->complex) (t (t x))
                    (\a. Cx(m pow 2) * (x:A->complex) a) =
                  Cx(m pow 2) * ip (t (t x)) x` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(el 5 (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `(ip:(A->complex)->(A->complex)->complex) (t (t x)) x =
                  ip (t x) (t x)` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_symmetric]) THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT2 th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IPS_INNER_SELF THEN EXISTS_TAC `s:(A->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `Cx(m pow 2)`; `x:A->complex`] IPS_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; RE_CX; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `ips_norm ip ((t:(A->complex)->(A->complex)) (t x)) pow 2 <=
                (m * ips_norm ip (t x)) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IPS_NORM_POS_LE THEN EXISTS_TAC `s:(A->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_POW; REAL_POW2_ABS] THEN
  CONV_TAC REAL_ARITH) in
  let SUP_PART = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (w:(A->complex)->bool) (x0:A->complex).
        ips_space s ip /\ ips_compact_op s ip t /\ w SUBSET s /\
        (!(c:complex) x. x IN w ==> (\a. c * x a) IN w) /\
        x0 IN w /\ ~(t x0 = (\a. Cx(&0)))
        ==> ?m. &0 < m /\
                (!z. z IN w ==> ips_norm ip (t z) <= m * ips_norm ip z) /\
                !n. ?x. x IN w /\ ips_norm ip x <= &1 /\
                        m - inv(&n + &1) < ips_norm ip (t x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ips_linear s (t:(A->complex)->(A->complex))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_compact_op]) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (t:(A->complex)->(A->complex)) x IN s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`] IPS_COMPACT_OP_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!(c:complex) x. x IN w
      ==> ips_norm ip ((t:(A->complex)->(A->complex)) (\a. c * x a)) =
          norm c * ips_norm ip (t x) /\
          ips_norm ip (\a. c * x a) = norm c * ips_norm ip x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A->complex) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:(A->complex)->(A->complex)) (\a. c * x a) =
                  (\a. c * t x a)` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC IPS_NORM_MUL THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN w /\ &0 < ips_norm ip z
        ==> (\a. Cx(inv(ips_norm ip z)) * (z:A->complex) a) IN w /\
            ips_norm ip (\a. Cx(inv(ips_norm ip z)) * z a) = &1 /\
            ips_norm ip ((t:(A->complex)->(A->complex))
                           (\a. Cx(inv(ips_norm ip z)) * z a)) =
            inv(ips_norm ip z) * ips_norm ip (t z)`
  (LABEL_TAC "nrm") THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ips_norm ip (x0:A->complex) /\
                &0 < ips_norm ip ((t:(A->complex)->(A->complex)) x0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(x0:A->complex) IN s` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(x0 = (\a:A. Cx(&0)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(t:(A->complex)->(A->complex)) (\a. Cx(&0) * x0 a) =
                    (\a. Cx(&0) * t x0 a)` MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
        DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      UNDISCH_TAC `~((t:(A->complex)->(A->complex)) x0 = (\a. Cx(&0)))` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `x0:A->complex`] IPS_NORM_EQ_0) THEN
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `x0:A->complex`] IPS_NORM_POS_LE);
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `(t:(A->complex)->(A->complex)) x0`]
                    IPS_NORM_EQ_0) THEN
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `(t:(A->complex)->(A->complex)) x0`]
                    IPS_NORM_POS_LE)] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\x. ips_norm ip ((t:(A->complex)->(A->complex)) x))
                  {x:A->complex | x IN w /\ ips_norm ip x <= &1}` SUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `\a. Cx(inv(ips_norm ip x0)) * (x0:A->complex) a` THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      EXISTS_TAC `B:real` THEN X_GEN_TAC `x:A->complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `B * ips_norm ip (x:A->complex)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ABBREV_TAC `m = sup (IMAGE (\x. ips_norm ip
                                  ((t:(A->complex)->(A->complex)) x))
                  {x:A->complex | x IN w /\ ips_norm ip x <= &1})` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "lub")) THEN
  EXISTS_TAC `m:real` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `inv(ips_norm ip x0) *
                ips_norm ip ((t:(A->complex)->(A->complex)) x0)` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV] THEN
    USE_THEN "nrm" (MP_TAC o SPEC `x0:A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let ths = CONJUNCTS th in
      REWRITE_TAC[GSYM(el 2 ths)] THEN USE_THEN "ub" MATCH_MP_TAC THEN
      REWRITE_TAC[el 0 ths; el 1 ths; REAL_LE_REFL]);
    X_GEN_TAC `z:A->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `&0 < ips_norm ip (z:A->complex)` THENL
     [USE_THEN "nrm" (MP_TAC o SPEC `z:A->complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      USE_THEN "ub" (MP_TAC o SPEC
        `\a. Cx(inv(ips_norm ip z)) * (z:A->complex) a`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ; real_div] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(z:A->complex) = (\a. Cx(&0) * z a)` SUBST1_TAC THENL
       [SUBGOAL_THEN `(z:A->complex) = (\a. Cx(&0))` MP_TAC THENL
         [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                         `ip:(A->complex)->(A->complex)->complex`;
                         `z:A->complex`] IPS_NORM_EQ_0) THEN
          MP_TAC(ISPECL [`s:(A->complex)->bool`;
                         `ip:(A->complex)->(A->complex)->complex`;
                         `z:A->complex`] IPS_NORM_POS_LE) THEN
          SUBGOAL_THEN `(z:A->complex) IN s` (fun th -> REWRITE_TAC[th]) THENL
           [ASM SET_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REAL_ARITH_TAC;
          DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
            [th] THEN REWRITE_TAC[COMPLEX_MUL_LZERO])];
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_MUL_LZERO; REAL_MUL_RZERO;
                   REAL_LE_REFL]];
    X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM; REAL_NOT_LT]) THEN
    USE_THEN "lub" (MP_TAC o SPEC `m - inv(&n + &1):real`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < e ==> (m:real) <= m - e ==> F`) THEN
    REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC]) in
  let IPS_LIM_UNIQUE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:num->A->complex) (l:A->complex) (l':A->complex).
        ips_space s ip /\ (!n. x n IN s) /\ l IN s /\ l' IN s /\
        (!e. &0 < e ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e) /\
        (!e. &0 < e ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l' a) < e)
        ==> l = l'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")))))) THEN
  SUBGOAL_THEN `(\a:A. (l:A->complex) a - l' a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (l:A->complex) a - l' a`] IPS_NORM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (l:A->complex) a - l' a`] IPS_NORM_POS_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = ips_norm ip (\a:A. (l:A->complex) a - l' a)` THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `&0 < (d:real)` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REMOVE_THEN "c1" (MP_TAC o SPEC `d / &2`) THEN
  REMOVE_THEN "c2" (MP_TAC o SPEC `d / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `l:A->complex`; `(x:num->A->complex) (N1 + N2)`;
                 `l':A->complex`] IPS_NORM_SUB_TRIANGLE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `l:A->complex`; `(x:num->A->complex) (N1 + N2)`]
                IPS_NORM_SUB_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2:num`) THEN
  REWRITE_TAC[ARITH_RULE `(N1:num) <= N1 + N2 /\ N2 <= N1 + N2`] THEN
  ASM_REAL_ARITH_TAC) in
  let IPS_LIM_OP = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (B:real) (x:num->A->complex)
    (l:A->complex).
        ips_space s ip /\ ips_linear s t /\ &0 < B /\
        (!z. z IN s ==> ips_norm ip (t z) <= B * ips_norm ip z) /\
        (!n. x n IN s) /\ l IN s /\
        (!e. &0 < e ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e)
        ==> !e. &0 < e
                ==> ?N. !n. N <= n
                            ==> ips_norm ip (\a. t (x n) a - t l a) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:real) / B`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`; `(x:num->A->complex) n`;
                 `l:A->complex`] IPS_LINEAR_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `B * ips_norm ip (\a:A. (x:num->A->complex) n a - l a)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ]]) in
  let IPS_EIGEN_OF_SQ = prove
 (`!(s:(A->complex)->bool) (t:(A->complex)->(A->complex))
    (w:(A->complex)->bool) (m:real) (l:A->complex).
        ips_linear s t /\ w SUBSET s /\
        (!x y. x IN w /\ y IN w ==> (\a. x a + y a) IN w) /\
        (!(c:complex) x. x IN w ==> (\a. c * x a) IN w) /\
        (!z. z IN w ==> t z IN w) /\ &0 < m /\ l IN w /\
        ~(l = (\a. Cx(&0))) /\ t (t l) = (\a. Cx(m pow 2) * l a)
        ==> ?mu y. ~(mu = Cx(&0)) /\ y IN w /\ ~(y = (\a. Cx(&0))) /\
                   t y = (\a. mu * y a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:(A->complex)->(A->complex)) l IN w /\
                (\a:A. Cx m * (l:A->complex) a) IN w` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(\a:A. (t:(A->complex)->(A->complex)) l a + Cx m * l a) =
                 (\a. Cx(&0))` THENL
   [MAP_EVERY EXISTS_TAC [`--Cx m`; `l:A->complex`] THEN
    ASM_REWRITE_TAC[COMPLEX_NEG_EQ_0; CX_INJ] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
    UNDISCH_TAC `(\a:A. (t:(A->complex)->(A->complex)) l a + Cx m * l a) =
                 (\a. Cx(&0))` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Cx m`; `\a:A. (t:(A->complex)->(A->complex)) l a +
                                       Cx m * l a`] THEN
  ASM_REWRITE_TAC[CX_INJ] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      length(fst(strip_forall(concl th))) = 2 &&
      is_imp(snd(strip_forall(concl th))) &&
      is_conj(lhand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:(A->complex)->(A->complex)) l IN s /\
                (\a:A. Cx m * (l:A->complex) a) IN s /\ l IN s`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MP_TAC(BETA_RULE(SPECL [`(t:(A->complex)->(A->complex)) l`;
                            `\a:A. Cx m * (l:A->complex) a`] (el 1 ths))) THEN
    MP_TAC(SPECL [`Cx m`; `l:A->complex`] (el 2 ths))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; CX_POW] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING)
  in
  let IPS_LIM_SUB0 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:num->A->complex) (y:num->A->complex) (l:A->complex).
        ips_space s ip /\ (!n. x n IN s /\ y n IN s) /\ l IN s /\
        (!e. &0 < e
             ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - y n a) < e) /\
        (!e. &0 < e ==> ?N. !n. N <= n ==> ips_norm ip (\a. y n a - l a) < e)
        ==> !e. &0 < e
                ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))))) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "c1" (MP_TAC o SPEC `e / &2`) THEN
  REMOVE_THEN "c2" (MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(N1:num) <= n /\ N2 <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `(x:num->A->complex) n`; `(y:num->A->complex) n`;
                 `l:A->complex`] IPS_NORM_SUB_TRIANGLE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC) in
  let SQ_GAP = prove
 (`!(m:real) (u:real) (d:real).
        &0 <= u /\ m - d < u /\ &0 < m /\ &0 < d
        ==> m pow 2 - u pow 2 <= &2 * m * d`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(m:real) <= u` THENL
   [MP_TAC(SPECL [`2`; `m:real`; `u:real`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`m:real`; `d:real`] REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`(m:real) - u`; `d:real`; `(m:real) + u`; `&2 * (m:real)`]
      REAL_LE_MUL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]) in
  let IPS_LIM_CMUL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (c:complex) (x:num->A->complex) (l:A->complex).
        ips_space s ip /\ (!n. x n IN s) /\ l IN s /\
        (!e. &0 < e ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e)
        ==> !e. &0 < e
                ==> ?N. !n. N <= n
                            ==> ips_norm ip (\a. c * x n a - c * l a) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm(c:complex) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `c:complex` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (norm(c:complex) + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\a. c * (x:num->A->complex) n a - c * l a) =
                (\a. c * (\a. x n a - l a) a)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_LDISTRIB]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a. (x:num->A->complex) n a - l a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `c:complex`;
                 `\a. (x:num->A->complex) n a - l a`] IPS_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a. (x:num->A->complex) n a - l a`] IPS_NORM_POS_LE) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(ISPEC `c:complex` NORM_POS_LE) THEN
  ASM_REAL_ARITH_TAC) in
  let TT_ARITH = prove
 (`!(m:real) (q:real) (u:real) (v:real) (d:real) (k:real) (e:real).
        &0 < m /\ &0 <= q /\ q <= &1 /\ &0 <= u /\ m - d < u /\ &0 < d /\
        d <= k /\ k * (&2 * m pow 3) < e pow 2 /\
        v pow 2 <= m pow 2 * (m pow 2 * q pow 2 - u pow 2)
        ==> v pow 2 < e pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:real`; `u:real`; `d:real`] SQ_GAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `q:real`] REAL_POW_1_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(m:real) pow 2`; `(q:real) pow 2`; `&1:real`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(m:real) pow 2`;
                `(m:real) pow 2 * (q:real) pow 2 - (u:real) pow 2`;
                `&2 * (m:real) * (d:real)`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`&2 * (m:real) pow 3`; `d:real`; `k:real`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  ASM_REAL_ARITH_TAC) in
  let TT_CONV = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (w:(A->complex)->bool) (m:real)
    (y:num->A->complex).
        ips_space s ip /\ ips_symmetric s ip t /\ w SUBSET s /\
        (!z. z IN w ==> t z IN w) /\ &0 < m /\
        (!z. z IN w ==> ips_norm ip (t z) <= m * ips_norm ip z) /\
        (!n. y n IN w /\ ips_norm ip (y n) <= &1 /\
             m - inv(&n + &1) < ips_norm ip (t (y n)))
        ==> !e. &0 < e
                ==> ?N. !n. N <= n
                            ==> ips_norm ip (\a. Cx(m pow 2) * y n a -
                                                 t (t (y n)) a) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * (m:real) pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (e:real) pow 2 / (&2 * (m:real) pow 3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT]; ALL_TAC] THEN
  MP_TAC(SPEC `(e:real) pow 2 / (&2 * (m:real) pow 3)` REAL_ARCH_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `!z:A->complex. z IN w ==> z IN s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(A->complex)->(A->complex)) ((y:num->A->complex) n) IN w /\
    t (t (y n)) IN w` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a. Cx((m:real) pow 2) * (y:num->A->complex) n a) IN s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a. Cx((m:real) pow 2) * (y:num->A->complex) n a`;
                 `(t:(A->complex)->(A->complex)) (t ((y:num->A->complex) n))`]
         IPS_NORM_SUB_SYM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC TT_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`m:real`;
    `ips_norm (ip:(A->complex)->(A->complex)->complex)
       ((y:num->A->complex) n)`;
    `ips_norm (ip:(A->complex)->(A->complex)->complex)
       ((t:(A->complex)->(A->complex)) ((y:num->A->complex) n))`;
    `inv(&n + &1)`; `inv(&N)`] THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IPS_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC IPS_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_SIMP_TAC[];
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    UNDISCH_TAC `inv(&N) < (e:real) pow 2 / (&2 * (m:real) pow 3)` THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ];
    MATCH_MP_TAC EST_TT THEN EXISTS_TAC `s:(A->complex)->bool` THEN
    EXISTS_TAC `w:(A->complex)->bool` THEN ASM_REWRITE_TAC[]]) in
  let IPS_EIGEN_EXISTS = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (w:(A->complex)->bool) (x0:A->complex).
        ips_space s ip /\ ips_compact_op s ip t /\ ips_symmetric s ip t /\
        w SUBSET s /\
        (!x y. x IN w /\ y IN w ==> (\a. x a + y a) IN w) /\
        (!(c:complex) x. x IN w ==> (\a. c * x a) IN w) /\
        (!z. z IN w ==> t z IN w) /\
        (!(x:num->A->complex) l.
             (!n. x n IN w) /\ l IN s /\
             (!e. &0 < e
                  ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e)
             ==> l IN w) /\
        x0 IN w /\ ~(t x0 = (\a. Cx(&0)))
        ==> ?mu y. ~(mu = Cx(&0)) /\ y IN w /\ ~(y = (\a. Cx(&0))) /\
                   t y = (\a. mu * y a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A->complex. z IN w ==> z IN s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ips_compact_op]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ips_linear]) THEN
  SUBGOAL_THEN `!(c:complex) (z:A->complex). z IN s ==> (\a. c * z a) IN s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
                GEN_REWRITE_RULE I [ips_space]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`] IPS_COMPACT_OP_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`; `w:(A->complex)->bool`;
                 `x0:A->complex`] SUP_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->A->complex` (LABEL_TAC "xs")) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:num->A->complex`; `&1:real`] o CONJUNCT2 o
              GEN_REWRITE_RULE I [ips_compact_op]) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN USE_THEN "xs" (MP_TAC o SPEC `n:num`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` (X_CHOOSE_THEN `l:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "A"))))) THEN
  SUBGOAL_THEN `!n. n <= (r:num->num) n` ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_BIGGER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (x:num->A->complex) ((r:num->num) n) IN w /\
        ips_norm ip (x (r n)) <= &1 /\
        m - inv(&n + &1) <
        ips_norm ip ((t:(A->complex)->(A->complex)) (x (r n)))`
  (LABEL_TAC "xr") THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "xs" (MP_TAC o SPEC `(r:num->num) n`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!b:real. m - b < u /\ b <= d ==> m - d < u`) THEN
    EXISTS_TAC `inv(&((r:num->num) n) + &1)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
    ASM_SIMP_TAC[LE_ADD_RCANCEL; ARITH_RULE `0 < n + 1`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (x:num->A->complex) ((r:num->num) n) IN s /\
        (t:(A->complex)->(A->complex)) (x (r n)) IN s /\
        t (t (x (r n))) IN s /\
        (\a. Cx((m:real) pow 2) * x (r n) a) IN s /\
        (\a. Cx(m pow 2) * t (x (r n)) a) IN s`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "xr" (MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->A->complex) ((r:num->num) n) IN s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(A->complex)->(A->complex)) l IN s /\ t (t l) IN s /\
    (\a. Cx((m:real) pow 2) * l a) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (t:(A->complex)->(A->complex))
          (\a. Cx((m:real) pow 2) * (x:num->A->complex) ((r:num->num) n) a) =
        (\a. Cx(m pow 2) * t (x (r n)) a)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`Cx((m:real) pow 2)`;
                               `(x:num->A->complex) ((r:num->num) n)`] o
                CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [ips_linear]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* TT: Cx(m^2) y n - t t y n -> 0 *)
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`; `w:(A->complex)->bool`;
                 `m:real`; `\n. (x:num->A->complex) ((r:num->num) n)`]
         TT_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* B: t t y n -> t l *)
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`; `B:real`;
                 `\n. (t:(A->complex)->(A->complex))
                        ((x:num->A->complex) ((r:num->num) n))`;
                 `l:A->complex`] IPS_LIM_OP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* C: Cx(m^2) y n -> t l *)
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\n a. Cx((m:real) pow 2) *
                        (x:num->A->complex) ((r:num->num) n) a`;
                 `\n. (t:(A->complex)->(A->complex))
                        (t ((x:num->A->complex) ((r:num->num) n)))`;
                 `(t:(A->complex)->(A->complex)) l`] IPS_LIM_SUB0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* D: Cx(m^2) t y n -> t t l *)
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`; `B:real`;
                 `\n a. Cx((m:real) pow 2) *
                        (x:num->A->complex) ((r:num->num) n) a`;
                 `(t:(A->complex)->(A->complex)) l`] IPS_LIM_OP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* E: Cx(m^2) t y n -> Cx(m^2) l *)
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `Cx((m:real) pow 2)`;
                 `\n. (t:(A->complex)->(A->complex))
                        ((x:num->A->complex) ((r:num->num) n))`;
                 `l:A->complex`] IPS_LIM_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\n a. Cx((m:real) pow 2) *
                        (t:(A->complex)->(A->complex))
                        ((x:num->A->complex) ((r:num->num) n)) a`;
                 `(t:(A->complex)->(A->complex)) (t l)`;
                 `\a. Cx((m:real) pow 2) * (l:A->complex) a`]
         IPS_LIM_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(l:A->complex) IN w` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    EXISTS_TAC `\n. (t:(A->complex)->(A->complex))
                      ((x:num->A->complex) ((r:num->num) n))` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    USE_THEN "xr" (MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = (\a:A. Cx(&0)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "A" (MP_TAC o REWRITE_RULE[COMPLEX_SUB_RZERO; ETA_AX] o
                  SPEC `(m:real) / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `N1:num`)] THEN
    MP_TAC(SPEC `(m:real) / &2` REAL_ARCH_INV) THEN
    REWRITE_TAC[REAL_HALF] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2:num`) THEN REWRITE_TAC[LE_ADD] THEN
    DISCH_TAC THEN USE_THEN "xr" (MP_TAC o SPEC `N1 + N2:num`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `inv(&(N1 + N2) + &1) <= inv(&N2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC IPS_EIGEN_OF_SQ THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->complex)->bool`; `m:real`; `l:A->complex`] THEN
  ASM_REWRITE_TAC[]) in
  let IPS_ORTHOGONAL_CLOSED = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) (x:num->A->complex) (l:A->complex).
        ips_space s ip /\ v SUBSET s /\
        (!n. x n IN ips_orthogonal s ip v) /\ l IN s /\
        (!e. &0 < e ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e)
        ==> l IN ips_orthogonal s ip v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A->complex) IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `c = norm((ip:(A->complex)->(A->complex)->complex) y l)` THEN
  SUBGOAL_THEN `&0 < (c:real)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < ips_norm (ip:(A->complex)->(A->complex)->complex) y + &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `y:A->complex`] IPS_NORM_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `c / (ips_norm (ip:(A->complex)->(A->complex)->complex) y + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
  ASM_SIMP_TAC[LE_REFL; REAL_LT_RDIV_EQ] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  SUBGOAL_THEN `(\a. (x:num->A->complex) N a - l a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`;
                 `(x:num->A->complex) N`; `l:A->complex`] IPS_INNER_RSUB) THEN
  ASM_SIMP_TAC[COMPLEX_SUB_LZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`;
                 `\a. (x:num->A->complex) N a - l a`] IPS_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[NORM_NEG] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a. (x:num->A->complex) N a - l a`] IPS_NORM_POS_LE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) in
  let IPS_ORTHOGONAL_INVARIANT = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (v:(A->complex)->bool) (x:A->complex).
        ips_space s ip /\ ips_symmetric s ip t /\ v SUBSET s /\
        (!y. y IN v ==> ?mu. t y = (\a. mu * y a)) /\
        x IN ips_orthogonal s ip v
        ==> t x IN ips_orthogonal s ip v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ips_orthogonal; IN_ELIM_THM; ips_symmetric] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ips_linear]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A->complex) IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:A->complex`; `x:A->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `?mu. (t:(A->complex)->(A->complex)) y = (\a. mu * y a)`
  (X_CHOOSE_TAC `mu:complex`) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `mu:complex`;
                 `y:A->complex`; `x:A->complex`] IPS_INNER_LMUL) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO]) in
  prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
   (t:(A->complex)->(A->complex)).
        ips_space s ip /\ ips_symmetric s ip t /\ ips_compact_op s ip t
        ==> ips_orthogonal s ip
              (ips_span (UNIONS {ips_eigenspace s t (mu:complex) |
                                 ~(mu = Cx(&0))})) =
            {x | x IN s /\ t x = (\a:A. Cx(&0))}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `v = {y:A->complex | ?mu. ~(mu = Cx(&0)) /\ y IN s /\
                             (t:(A->complex)->(A->complex)) y =
                             (\a. mu * y a)}` THEN
  SUBGOAL_THEN
   `UNIONS {ips_eigenspace (s:(A->complex)->bool)
              (t:(A->complex)->(A->complex)) (mu:complex) |
            ~(mu = Cx(&0))} = v`
  SUBST1_TAC THENL
   [EXPAND_TAC "v" THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_GSPEC; ips_eigenspace;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IPS_ORTHOGONAL_SPAN] THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:A->complex` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `v:(A->complex)->bool`] IPS_ORTHOGONAL_SUBSPACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `v:(A->complex)->bool`] IPS_ORTHOGONAL_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!y:A->complex. y IN v
                     ==> ?mu. (t:(A->complex)->(A->complex)) y =
                              (\a. mu * y a)`
    ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `t:(A->complex)->(A->complex)`;
                   `v:(A->complex)->bool`] IPS_ORTHOGONAL_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `t:(A->complex)->(A->complex)`;
                   `ips_orthogonal (s:(A->complex)->bool)
                      (ip:(A->complex)->(A->complex)->complex)
                      (v:(A->complex)->bool)`;
                   `x:A->complex`] IPS_EIGEN_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:complex`
      (X_CHOOSE_THEN `y:A->complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(y:A->complex) IN s /\
      !z. z IN v
          ==> (ip:(A->complex)->(A->complex)->complex) z y = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:A->complex) IN ips_orthogonal (s:(A->complex)->bool)
          (ip:(A->complex)->(A->complex)->complex) (v:(A->complex)->bool)` THEN
      REWRITE_TAC[ips_orthogonal; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A->complex) IN v` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `mu:complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:A->complex` o el 7 o CONJUNCTS o
                GEN_REWRITE_RULE I [ips_space]) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM; ips_orthogonal] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A->complex` THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `cnj mu * (ip:(A->complex)->(A->complex)->complex) y x = Cx(&0)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                     `ip:(A->complex)->(A->complex)->complex`; `mu:complex`;
                     `y:A->complex`; `x:A->complex`] IPS_INNER_LMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`y:A->complex`; `x:A->complex`] o
                  CONJUNCT2 o GEN_REWRITE_RULE I [ips_symmetric]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
                     `ip:(A->complex)->(A->complex)->complex`;
                     `y:A->complex`] IPS_INNER_ZERO) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Finite-dimensionality from compactness: orthonormal sequences.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A subspace contains every finite linear combination of elements.          *)
(* ------------------------------------------------------------------------- *)

let IPS_SUBSPACE_VSUM = prove
 (`!(w:(A->complex)->bool) (c:num->complex) (g:num->A->complex).
        (\a. Cx(&0)) IN w /\
        (!x y. x IN w /\ y IN w ==> (\a. x a + y a) IN w) /\
        (!(c:complex) x. x IN w ==> (\a. c * x a) IN w)
        ==> !p. (!i. i IN 1..p ==> g i IN w)
                ==> (\x. vsum(1..p) (\i. c i * g i x)) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `~(1 = 0)`;
                    COMPLEX_VEC_0];
    DISCH_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`\x. vsum(1..p) (\i. (c:num->complex) i * (g:num->A->complex) i x)`;
    `\a. (c:num->complex) (SUC p) * (g:num->A->complex) (SUC p) a`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero element scaled by the inverse of its norm has norm 1.           *)
(* ------------------------------------------------------------------------- *)

let IPS_UNIT_OF_NONZERO = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (z:A->complex).
        ips_space s ip /\ z IN s /\ ~(z = (\a. Cx(&0)))
        ==> ips_norm ip (\a. Cx(inv(ips_norm ip z)) * z a) = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < ips_norm (ip:(A->complex)->(A->complex)->complex) (z:A->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `z:A->complex`] IPS_NORM_EQ_0) THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `z:A->complex`] IPS_NORM_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `Cx(inv(ips_norm (ip:(A->complex)->(A->complex)->complex)
                                  (z:A->complex)))`;
                 `z:A->complex`] IPS_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`; REAL_MUL_LINV;
               REAL_LT_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The span of a subset b of a subspace v lies in v.                         *)
(* ------------------------------------------------------------------------- *)

let IPS_SPAN_SUBSET_SUBSPACE = prove
 (`!(v:(A->complex)->bool) (b:(A->complex)->bool).
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!(c:complex) x. x IN v ==> (\a. c * x a) IN v) /\
        b SUBSET v
        ==> ips_span b SUBSET v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ips_span; IN_ELIM_THM] THEN
  X_GEN_TAC `f:A->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `g:num->A->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL [`v:(A->complex)->bool`; `c:num->complex`;
                 `g:num->A->complex`] IPS_SUBSPACE_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A subspace of s that is not finite-dimensional contains an                *)
(* orthonormal sequence (Gram-Schmidt by dependent choice).                  *)
(* ------------------------------------------------------------------------- *)

let IPS_ORTHONORMAL_SEQ =
  let IPS_INNER_RVSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex) (c:num->complex) (g:num->A->complex).
        ips_space s ip /\ x IN s
        ==> !p. (!i. i IN 1..p ==> g i IN s)
                ==> ip x (\a. vsum(1..p) (\i. c i * g i a)) =
                    vsum(1..p) (\i. c i * ip x (g i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a. Cx(&0)) IN (s:(A->complex)->bool) /\
    (!x y. x IN s /\ y IN s ==> (\a:A. x a + y a) IN s) /\
    (!(c:complex) x. x IN s ==> (\a:A. c * x a) IN s)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `~(1 = 0)`; COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `x:A->complex`] IPS_INNER_ZERO) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`] THEN
  SUBGOAL_THEN `(g:num->A->complex) (SUC p) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN 1..p ==> (g:num->A->complex) i IN s` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`x:A->complex`;
    `\a. vsum(1..p) (\i. (c:num->complex) i * (g:num->A->complex) i a)`;
    `\a. (c:num->complex) (SUC p) * (g:num->A->complex) (SUC p) a`] o
   el 4 o CONJUNCTS o GEN_REWRITE_RULE I [ips_space]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:(A->complex)->bool`; `c:num->complex`;
                     `g:num->A->complex`] IPS_SUBSPACE_VSUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(c:num->complex) (SUC p)`; `x:A->complex`;
    `(g:num->A->complex) (SUC p)`] o
   el 5 o CONJUNCTS o GEN_REWRITE_RULE I [ips_space]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC) in
  let IPS_GS_STEP0 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) (x:num->A->complex) (n:num) (y:A->complex).
        ips_space s ip /\ v SUBSET s /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!(c:complex) x. x IN v ==> (\a. c * x a) IN v) /\
        (!i. i IN 1..n ==> x i IN v) /\
        (!i j. i IN 1..n /\ j IN 1..n
               ==> ip (x i) (x j) = if i = j then Cx(&1) else Cx(&0)) /\
        y IN v /\ ~(y IN ips_span (IMAGE x (1..n)))
        ==> ?z. z IN v /\ ~(z = (\a. Cx(&0))) /\
                !j. j IN 1..n ==> ip (x j) z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a. Cx(&0)) IN (v:(A->complex)->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `y:A->complex`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = (\a. vsum(1..n) (\i. (ip:(A->complex)->(A->complex)->complex)
                               ((x:num->A->complex) i) y * x i a))` THEN
  SUBGOAL_THEN `(u:A->complex) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`v:(A->complex)->bool`;
                   `\i. (ip:(A->complex)->(A->complex)->complex)
                          ((x:num->A->complex) i) y`;
                   `x:num->A->complex`] IPS_SUBSPACE_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->complex) IN ips_span (IMAGE (x:num->A->complex) (1..n))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\i. (ip:(A->complex)->(A->complex)->complex)
             ((x:num->A->complex) i) y`;
      `x:num->A->complex`] THEN
    SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A->complex. z IN v ==> z IN s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `\a:A. (y:A->complex) a - u a` THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(\a:A. (y:A->complex) a - u a) =
                  (\a. y a + --Cx(&1) * u a)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`y:A->complex`; `\a:A. --Cx(&1) * (u:A->complex) a`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN(MP_TAC o REWRITE_RULE[FUN_EQ_THM; COMPLEX_SUB_0]) THEN
    REWRITE_TAC[GSYM FUN_EQ_THM] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~((y:A->complex) IN ips_span (IMAGE (x:num->A->complex) (1..n)))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `(x:num->A->complex) j`; `y:A->complex`; `u:A->complex`]
           IPS_INNER_RSUB) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `(x:num->A->complex) j`;
                   `\i. (ip:(A->complex)->(A->complex)->complex)
                          ((x:num->A->complex) i) y`;
                   `x:num->A->complex`] IPS_INNER_RVSUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `vsum(1..n) (\i. (ip:(A->complex)->(A->complex)->complex)
                        ((x:num->A->complex) i) y * ip (x j) (x i)) =
      vsum(1..n) (\i. if i = j then ip (x j) y else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_CASES_TAC `i:num = j` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VSUM_DELTA; COMPLEX_SUB_REFL]]) in
  prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
        ips_space s ip /\ v SUBSET s /\ (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!(c:complex) x. x IN v ==> (\a. c * x a) IN v) /\
        ~ips_finite_dimensional v
        ==> ?e:num->A->complex.
                (!n. e n IN v) /\
                !i j. ip (e i) (e j) = if i = j then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(n:num) (f:num->A->complex).
       (!i. i IN 1..n ==> f i IN v) /\
       (!i. i IN 1..n ==> ip (f i) (f i) = Cx(&1)) /\
       (!i j. i IN 1..n /\ j IN 1..n /\ ~(i = j)
              ==> ip (f i) (f j) = Cx(&0))`;
    `\(n:num) (f:num->A->complex) (g:num->A->complex).
       !i. i <= n ==> g i = f i`]
   DEPENDENT_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `(\i a. Cx(&0)):num->A->complex` THEN
      REWRITE_TAC[IN_NUMSEG] THEN
      MESON_TAC[ARITH_RULE `~(1 <= (i:num) /\ i <= 0)`];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `f:num->A->complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i j. i IN 1..n /\ j IN 1..n
                  ==> ip ((f:num->A->complex) i) (f j) =
                      if i = j then Cx(&1) else Cx(&0)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (f:num->A->complex) (1..n) SUBSET v` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ips_span (IMAGE (f:num->A->complex) (1..n)) SUBSET v`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IPS_SPAN_SUBSET_SUBSPACE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?y:A->complex. y IN v /\
                     ~(y IN ips_span (IMAGE (f:num->A->complex) (1..n)))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~ips_finite_dimensional (v:(A->complex)->bool)` THEN
      REWRITE_TAC[ips_finite_dimensional; NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `IMAGE (f:num->A->complex) (1..n)`) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `v:(A->complex)->bool`;
      `f:num->A->complex`; `n:num`; `y:A->complex`] IPS_GS_STEP0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z:A->complex) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..n ==> (f:num->A->complex) i IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `u = \a:A. Cx(inv(ips_norm ip (z:A->complex))) * z a` THEN
    SUBGOAL_THEN `(u:A->complex) IN v` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->complex) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ip (u:A->complex) u = Cx(&1)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:(A->complex)->bool`;
        `ip:(A->complex)->(A->complex)->complex`; `z:A->complex`]
        IPS_UNIT_OF_NONZERO) THEN
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
        `ip:(A->complex)->(A->complex)->complex`; `u:A->complex`]
        IPS_INNER_SELF) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[REAL_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. j IN 1..n ==> ip ((f:num->A->complex) j) (u:A->complex) =
                                    Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `Cx(inv(ips_norm ip (z:A->complex))) * ip ((f:num->A->complex) j) z` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "u" THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
        STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. j IN 1..n ==> ip (u:A->complex) ((f:num->A->complex) j) =
                                    Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `cnj(ip ((f:num->A->complex) j) (u:A->complex))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
        STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
        ASM_SIMP_TAC[CNJ_CX]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..SUC n /\ ~(i = SUC n) ==> i IN 1..n`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `\i. if i = SUC n then (u:A->complex) else f i` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[ARITH_RULE `~(SUC n <= n)`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff:num->num->A->complex`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  SUBGOAL_THEN `!m n i. m <= n /\ i <= m
                        ==> (ff:num->num->A->complex) n i = ff m i`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
     [REWRITE_TAC[LE] THEN MESON_TAC[];
      REWRITE_TAC[LE] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_SMT_TAC[LE_TRANS]]];
    ALL_TAC] THEN
  EXISTS_TAC `\n. (ff:num->num->A->complex) (SUC n) (SUC n)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  SUBGOAL_THEN
   `(ff:num->num->A->complex) (SUC i) (SUC i) = ff (SUC i + SUC j) (SUC i) /\
    ff (SUC j) (SUC j) = ff (SUC i + SUC j) (SUC j)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC);;
