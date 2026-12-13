(* ========================================================================= *)
(* Operators on inner-product spaces of complex-valued functions (spectral   *)
(* core), over the vocabulary of FLT/cfunspectral.ml: an operator u that     *)
(* commutes with a symmetric operator t and has an adjoint on s maps every   *)
(* eigenspace of t, its orthogonal complement and the orthogonal complement  *)
(* of the high part of t into themselves. Then basic facts used by the later *)
(* compact-operator file: differences, the norm of a multiple, the squared   *)
(* norm of a difference and the boundedness of compact operators.            *)
(*                                                                           *)
(* Explicit constants only: no new definitions, no overloads, no infix       *)
(* or priority changes.                                                      *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   MAP_EIGENSPACE_ORTHOGONAL_LE_OF_COMMUTE                                 *)
(*   MAP_HIGH_PART_ORTHOGONAL_LE_OF_COMMUTE                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 11 theorems of this file are kept.   *)

needs "FLT/cfunspectral.ml";;

(* ------------------------------------------------------------------------- *)
(* Invariance of eigenspaces and orthogonal complements under operators      *)
(* that commute with a symmetric operator.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The orthogonal complement of a finite span equals the orthogonal          *)
(* complement of the spanning set.                                           *)
(* ------------------------------------------------------------------------- *)

let IPS_ORTHOGONAL_SPAN = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
        ips_space s ip /\ v SUBSET s
        ==> ips_orthogonal s ip (ips_span v) = ips_orthogonal s ip v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ips_orthogonal; IN_ELIM_THM] THEN
    MESON_TAC[IPS_SPAN_INC];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ips_orthogonal; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ov")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:A->complex` THEN REWRITE_TAC[ips_span] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `g:num->A->complex`
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
  SPEC_TAC(`p:num`,`p:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
      IPS_INNER_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`] THEN
  DISCH_THEN(LABEL_TAC "gv") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `(g:num->A->complex)(SUC p) IN v` ASSUME_TAC THENL
   [USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->A->complex)(SUC p) IN s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:A. vsum(1..p) (\i. c i * (g:num->A->complex) i a)) IN s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `v:(A->complex)->bool`]
      IPS_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `c:num->complex`; `g:num->A->complex`] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN
    DISCH_TAC THEN USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\a:A. c(SUC p) * (g:num->A->complex)(SUC p) a) IN s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `\a:A. vsum(1..p) (\i. c i * (g:num->A->complex) i a)`;
    `\a:A. c(SUC p) * (g:num->A->complex)(SUC p) a`; `x:A->complex`]
    IPS_INNER_LADD) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `c(SUC p):complex`;
    `(g:num->A->complex)(SUC p)`; `x:A->complex`] IPS_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Differences, norms of multiples and bounded compact operators.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The space is closed under pointwise differences.                          *)
(* ------------------------------------------------------------------------- *)

let IPS_SPACE_SUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex) (y:A->complex).
        ips_space s ip /\ x IN s /\ y IN s ==> (\a. x a - y a) IN s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [ips_space] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let q1 = MP (SPECL [`Cx(--(&1))`; `y:A->complex`] (el 2 ths))
                (ASSUME `(y:A->complex) IN s`) in
    MP_TAC(BETA_RULE(MP (SPECL [`x:A->complex`;
      `\a:A. Cx(--(&1)) * (y:A->complex) a`] (el 1 ths))
      (CONJ (ASSUME `(x:A->complex) IN s`) q1)))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The form is additive for differences in its second argument.              *)
(* ------------------------------------------------------------------------- *)

let IPS_INNER_RSUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex) (y:A->complex) (z:A->complex).
        ips_space s ip /\ x IN s /\ y IN s /\ z IN s
        ==> ip x (\a. y a - z a) = ip x y - ip x z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [ips_space] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let q1 = MP (SPECL [`Cx(--(&1))`; `z:A->complex`] (el 2 ths))
                (ASSUME `(z:A->complex) IN s`) in
    MP_TAC(BETA_RULE(MP (SPECL [`x:A->complex`; `y:A->complex`;
      `\a:A. Cx(--(&1)) * (z:A->complex) a`] (el 4 ths))
      (CONJ (ASSUME `(x:A->complex) IN s`)
            (CONJ (ASSUME `(y:A->complex) IN s`) q1)))) THEN
    MP_TAC(MP (SPECL [`Cx(--(&1))`; `x:A->complex`; `z:A->complex`]
      (el 5 ths)) (CONJ (ASSUME `(x:A->complex) IN s`)
                        (ASSUME `(z:A->complex) IN s`)))) THEN
  SUBGOAL_THEN `(\a:A. (y:A->complex) a - z a) = (\a. y a + Cx(--(&1)) * z a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Linear operators preserve pointwise differences.                          *)
(* ------------------------------------------------------------------------- *)

let IPS_LINEAR_SUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (x:A->complex) (y:A->complex).
        ips_space s ip /\ ips_linear s t /\ x IN s /\ y IN s
        ==> t (\a. x a - y a) = (\a. t x a - t y a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [ips_linear] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MP_TAC(SPECL [`x:A->complex`; `\a:A. Cx(--(&1)) * (y:A->complex) a`]
      (el 1 ths)) THEN
    MP_TAC(SPECL [`Cx(--(&1))`; `y:A->complex`] (el 2 ths))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\a:A. Cx(--(&1)) * (y:A->complex) a) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) = (\a. x a + Cx(--(&1)) * y a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The norm of a scalar multiple.                                            *)
(* ------------------------------------------------------------------------- *)

let IPS_NORM_MUL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (c:complex) (x:A->complex).
        ips_space s ip /\ x IN s
        ==> ips_norm ip (\a. c * x a) = norm c * ips_norm ip x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. c * (x:A->complex) a) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Re((ip:(A->complex)->(A->complex)->complex) x x)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `x:A->complex` (el 6 (CONJUNCTS th)))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ips_norm] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`c:complex`; `\a:A. c * (x:A->complex) a`;
    `x:A->complex`] (el 5 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `c:complex`; `x:A->complex`;
    `x:A->complex`] IPS_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW; RE_MUL_CX] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_LE_POW_2; POW_2_SQRT; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The form on the diagonal is the squared norm.                             *)
(* ------------------------------------------------------------------------- *)

let IPS_INNER_SELF = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex).
        ips_space s ip /\ x IN s ==> ip x x = Cx(ips_norm ip x pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `x:A->complex` (el 6 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[REAL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ips_norm; SQRT_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The squared norm of a difference.                                         *)
(* ------------------------------------------------------------------------- *)

let IPS_NORM_SUB_POW2 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (x:A->complex) (y:A->complex).
        ips_space s ip /\ x IN s /\ y IN s
        ==> ips_norm ip (\a. x a - y a) pow 2 =
            ips_norm ip x pow 2 - &2 * Re(ip x y) + ips_norm ip y pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th -> let c3 = el 3 (CONJUNCTS th) in
    MP_TAC(SPECL [`x:A->complex`; `y:A->complex`] c3) THEN
    MP_TAC(SPECL [`y:A->complex`; `\a:A. (x:A->complex) a - y a`] c3) THEN
    MP_TAC(SPECL [`x:A->complex`; `\a:A. (x:A->complex) a - y a`] c3)) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`;
    `x:A->complex`; `y:A->complex`] IPS_INNER_RSUB) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`;
    `x:A->complex`; `y:A->complex`] IPS_INNER_RSUB) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `\a:A. (x:A->complex) a - y a`;
    `x:A->complex`; `y:A->complex`] IPS_INNER_RSUB) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`]
    IPS_INNER_SELF) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_INNER_SELF) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `\a:A. (x:A->complex) a - y a`]
    IPS_INNER_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[RE_SUB; RE_CNJ; RE_CX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A compact operator is bounded.                                            *)
(* ------------------------------------------------------------------------- *)

let IPS_COMPACT_OP_BOUNDED = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)).
        ips_space s ip /\ ips_compact_op s ip t
        ==> ?B. &0 < B /\
                !x. x IN s ==> ips_norm ip (t x) <= B * ips_norm ip x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ips_compact_op] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "cpt")) THEN
  GEN_REWRITE_TAC LAND_CONV [ips_linear] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tmul"))) THEN
  SUBGOAL_THEN `(\a:A. Cx(&0)) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:(A->complex)->(A->complex)) (\a. Cx(&0)) = (\a. Cx(&0))`
  ASSUME_TAC THENL
   [USE_THEN "tmul" (MP_TAC o BETA_RULE o SPECL [`Cx(&0)`; `\a:A. Cx(&0)`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; ASSUME `(\a:A. Cx(&0)) IN s`];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "nb" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!n:num. ?x:A->complex. x IN s /\
       (&n + &1) * ips_norm ip x <
       ips_norm ip ((t:(A->complex)->(A->complex)) x)`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "nb" (MP_TAC o SPEC `(&n + &1):real`) THEN
    REWRITE_TAC[REAL_ARITH `&0 < (&n + &1):real`; NOT_FORALL_THM; NOT_IMP;
                REAL_NOT_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->A->complex` (LABEL_TAC "xn")) THEN
  SUBGOAL_THEN `!n. &0 < ips_norm ip ((x:num->A->complex) n)`
  (LABEL_TAC "pos") THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "xn" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `(x:num->A->complex) n`]
      IPS_NORM_POS_LE) THEN
    ASM_REWRITE_TAC[REAL_LE_LT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC) THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `(x:num->A->complex) n`]
      IPS_NORM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(&n + &1) * ips_norm ip ((x:num->A->complex) n) <
                 ips_norm ip ((t:(A->complex)->(A->complex)) (x n))` THEN
    REWRITE_TAC[REAL_MUL_RZERO;
      ASSUME `(x:num->A->complex) n = (\a. Cx(&0))`;
      ASSUME `(t:(A->complex)->(A->complex)) (\a. Cx(&0)) = (\a. Cx(&0))`] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `\a:A. Cx(&0)`]
      IPS_NORM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `y = \n a:A. Cx(inv(ips_norm ip ((x:num->A->complex) n))) * x n a` THEN
  SUBGOAL_THEN
   `!n. (y:num->A->complex) n IN s /\ ips_norm ip (y n) <= &1 /\
        &n + &1 < ips_norm ip ((t:(A->complex)->(A->complex)) (y n))`
  (LABEL_TAC "yn") THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "y" THEN
    USE_THEN "xn" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    USE_THEN "pos" (ASSUME_TAC o SPEC `n:num`) THEN
    USE_THEN "tin" (ASSUME_TAC o SPEC `(x:num->A->complex) n`) THEN
    REMOVE_THEN "tmul" (fun th -> MP_TAC(MP (SPECL
      [`Cx(inv(ips_norm ip ((x:num->A->complex) n)))`;
       `(x:num->A->complex) n`] th)
      (ASSUME `(x:num->A->complex) n IN s`))) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`;
      `Cx(inv(ips_norm ip ((x:num->A->complex) n)))`; `(x:num->A->complex) n`]
      IPS_NORM_MUL) THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`;
      `Cx(inv(ips_norm ip ((x:num->A->complex) n)))`;
      `(t:(A->complex)->(A->complex)) ((x:num->A->complex) n)`]
      IPS_NORM_MUL) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_INV; REAL_LT_IMP_LE;
                 REAL_ARITH `&0 < (x:real) ==> abs x = x`; REAL_MUL_LINV;
                 REAL_LT_IMP_NZ; REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  USE_THEN "cpt" (MP_TAC o SPECL [`y:num->A->complex`; `&1:real`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` (X_CHOOSE_THEN `l:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `&1:real`))))) THEN
  REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC `ips_norm ip (l:A->complex)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + m:num`) THEN REWRITE_TAC[LE_ADD] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `r:num->num` MONOTONE_BIGGER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N + m:num`) THEN DISCH_TAC THEN
  USE_THEN "yn" (STRIP_ASSUME_TAC o SPEC `(r:num->num)(N + m)`) THEN
  SUBGOAL_THEN
   `(t:(A->complex)->(A->complex)) ((y:num->A->complex) ((r:num->num)(N + m)))
    IN s` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:A. (t:(A->complex)->(A->complex))
       ((y:num->A->complex) ((r:num->num)(N + m))) a - l a) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `l:A->complex`;
    `\a:A. (t:(A->complex)->(A->complex))
       ((y:num->A->complex) ((r:num->num)(N + m))) a - l a`]
    IPS_NORM_TRIANGLE) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_RING `l + (x - l):complex = x`; ETA_AX] THEN
  DISCH_TAC THEN
  (let is_ineq tm = is_comb tm &&
     (let c,_ = strip_comb tm in is_const c &&
        mem (fst(dest_const c)) ["real_le"; "real_lt"; "<="]) in
   REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_ineq o concl)))) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;
