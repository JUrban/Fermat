(* ========================================================================= *)
(* Inner-product spaces of complex-valued functions: a small vocabulary      *)
(* for the spectral core.                                                    *)
(*                                                                           *)
(* A space is a set s of functions A->complex containing zero and closed     *)
(* under pointwise sums and scalar multiples, with a form ip on s that is    *)
(* linear in its second argument, conjugate-symmetric, positive              *)
(* semidefinite and zero only at the zero function (ips_space). On top of    *)
(* it: the norm, linear, symmetric and compact operators, orthogonal         *)
(* complements, eigenspaces, finite spans (sums over 1..p), finite           *)
(* dimension and the span of the eigenspaces with |mu| >= r.                 *)
(*                                                                           *)
(* Explicit constants only: no overloads, no infix or priority changes.      *)
(* ========================================================================= *)

needs "Multivariate/complexes.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let ips_space = new_definition
 `ips_space (s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) <=>
   (\a. Cx(&0)) IN s /\
   (!x y. x IN s /\ y IN s ==> (\a. x a + y a) IN s) /\
   (!c x. x IN s ==> (\a. c * x a) IN s) /\
   (!x y. x IN s /\ y IN s ==> ip y x = cnj(ip x y)) /\
   (!x y z. x IN s /\ y IN s /\ z IN s
            ==> ip x (\a. y a + z a) = ip x y + ip x z) /\
   (!c x y. x IN s /\ y IN s ==> ip x (\a. c * y a) = c * ip x y) /\
   (!x. x IN s ==> real(ip x x) /\ &0 <= Re(ip x x)) /\
   (!x. x IN s /\ ip x x = Cx(&0) ==> x = (\a. Cx(&0)))`;;

let ips_norm = new_definition
 `ips_norm (ip:(A->complex)->(A->complex)->complex) x = sqrt(Re(ip x x))`;;

let ips_linear = new_definition
 `ips_linear (s:(A->complex)->bool) (t:(A->complex)->(A->complex)) <=>
   (!x. x IN s ==> t x IN s) /\
   (!x y. x IN s /\ y IN s ==> t (\a. x a + y a) = (\a. t x a + t y a)) /\
   (!c x. x IN s ==> t (\a. c * x a) = (\a. c * t x a))`;;

let ips_symmetric = new_definition
 `ips_symmetric (s:(A->complex)->bool)
    (ip:(A->complex)->(A->complex)->complex) (t:(A->complex)->(A->complex)) <=>
   ips_linear s t /\ !x y. x IN s /\ y IN s ==> ip (t x) y = ip x (t y)`;;

let ips_compact_op = new_definition
 `ips_compact_op (s:(A->complex)->bool)
    (ip:(A->complex)->(A->complex)->complex) (t:(A->complex)->(A->complex)) <=>
   ips_linear s t /\
   !(x:num->A->complex) (b:real).
       (!n. x n IN s /\ ips_norm ip (x n) <= b)
       ==> ?(r:num->num) l. (!m n. m < n ==> r m < r n) /\ l IN s /\
               !e. &0 < e
                   ==> ?N. !n. N <= n
                               ==> ips_norm ip (\a. t (x (r n)) a - l a) < e`;;

let ips_orthogonal = new_definition
 `ips_orthogonal (s:(A->complex)->bool)
    (ip:(A->complex)->(A->complex)->complex) (v:(A->complex)->bool) =
   {x | x IN s /\ !y. y IN v ==> ip y x = Cx(&0)}`;;

let ips_eigenspace = new_definition
 `ips_eigenspace (s:(A->complex)->bool) (t:(A->complex)->(A->complex))
    (mu:complex) =
   {x | x IN s /\ t x = (\a. mu * x a)}`;;

let ips_span = new_definition
 `ips_span (v:(A->complex)->bool) =
   {f | ?p c g. (!i. i IN 1..p ==> g i IN v) /\
               f = (\x. vsum (1..p) (\i. c i * g i x))}`;;

let ips_finite_dimensional = new_definition
 `ips_finite_dimensional (v:(A->complex)->bool) <=>
   ?b. FINITE b /\ b SUBSET v /\ ips_span b = v`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts: spans, linearity of the form in each argument, the norm,     *)
(* Cauchy-Schwarz and the triangle inequality, subspaces, and eigenvalues    *)
(* and eigenspaces of symmetric operators.                                   *)
(* ------------------------------------------------------------------------- *)

let IPS_SPAN_INC = prove
 (`!(v:(A->complex)->bool) x. x IN v ==> x IN ips_span v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`1`; `(\i:num. Cx(&1))`; `(\i:num. (x:A->complex))`] THEN
  ASM_SIMP_TAC[NUMSEG_SING; VSUM_SING; IN_SING; COMPLEX_MUL_LID; ETA_AX]);;

let IPS_SPAN_SUBSET = prove
 (`!(s:(A->complex)->bool) ip v.
        ips_space s ip /\ v SUBSET s ==> ips_span v SUBSET s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y:A->complex. x IN s /\ y IN s ==> (\a. x a + y a) IN s`
  (LABEL_TAC "add") THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  SUBGOAL_THEN `!c (x:A->complex). x IN s ==> (\a. c * x a) IN s`
  (LABEL_TAC "mul") THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a:A. Cx(&0)) IN s` (LABEL_TAC "zero") THENL
   [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ips_span; IN_ELIM_THM] THEN
  X_GEN_TAC `f:A->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `g:num->A->complex`
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
  SPEC_TAC(`p:num`,`p:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`] THEN
  DISCH_THEN(LABEL_TAC "gv") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `(\a:A. c(SUC p) * (g:num->A->complex)(SUC p) a) IN s`
  ASSUME_TAC THENL
   [USE_THEN "mul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC(SET_RULE
     `!v s (x:A->complex). v SUBSET s /\ x IN v ==> x IN s`) THEN
    EXISTS_TAC `v:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`\x:A. vsum(1..p) (\i. c i * (g:num->A->complex) i x)`;
    `\a:A. c(SUC p) * (g:num->A->complex)(SUC p) a`]) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_INNER_ZERO = prove
 (`!(s:(A->complex)->bool) ip x.
        ips_space s ip /\ x IN s
        ==> ip x (\a. Cx(&0)) = Cx(&0) /\ ip (\a. Cx(&0)) x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ips_space] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(SPECL [`x:A->complex`; `\a:A. Cx(&0)`] (el 3 ths)) THEN
    MP_TAC(SPECL [`Cx(&0)`; `x:A->complex`; `x:A->complex`] (el 5 ths)) THEN
    ASSUME_TAC(el 0 ths)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[CNJ_CX]);;

let IPS_INNER_LADD = prove
 (`!(s:(A->complex)->bool) ip x y z.
        ips_space s ip /\ x IN s /\ y IN s /\ z IN s
        ==> ip (\a. x a + y a) z = ip x z + ip y z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a + y a) IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(SPECL [`z:A->complex`; `y:A->complex`] (el 3 ths)) THEN
    MP_TAC(SPECL [`z:A->complex`; `x:A->complex`] (el 3 ths)) THEN
    MP_TAC(SPECL [`z:A->complex`; `x:A->complex`; `y:A->complex`]
      (el 4 ths)) THEN
    MP_TAC(SPECL [`z:A->complex`; `\a:A. (x:A->complex) a + y a`]
      (el 3 ths))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[CNJ_ADD]);;

let IPS_INNER_LMUL = prove
 (`!(s:(A->complex)->bool) ip c x y.
        ips_space s ip /\ x IN s /\ y IN s
        ==> ip (\a. c * x a) y = cnj c * ip x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\a:A. c * (x:A->complex) a) IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[ips_space]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(SPECL [`y:A->complex`; `x:A->complex`] (el 3 ths)) THEN
    MP_TAC(SPECL [`c:complex`; `y:A->complex`; `x:A->complex`] (el 5 ths)) THEN
    MP_TAC(SPECL [`y:A->complex`; `\a:A. c * (x:A->complex) a`]
      (el 3 ths))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[CNJ_MUL]);;

let IPS_NORM_POS_LE = prove
 (`!(s:(A->complex)->bool) ip x.
        ips_space s ip /\ x IN s ==> &0 <= ips_norm ip x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_norm] THEN
  MATCH_MP_TAC SQRT_POS_LE THEN ASM_SMT_TAC[ips_space]);;

let IPS_NORM_EQ_0 = prove
 (`!(s:(A->complex)->bool) ip x.
        ips_space s ip /\ x IN s
        ==> (ips_norm ip x = &0 <=> x = (\a. Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_norm; SQRT_EQ_0] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      MP_TAC(SPEC `x:A->complex` (el 7 ths)) THEN
      MP_TAC(SPEC `x:A->complex` (el 6 ths))) THEN
    ASM_REWRITE_TAC[REAL] THEN STRIP_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `\a:A. Cx(&0)`] IPS_INNER_ZERO) THEN
    ASM_SIMP_TAC[RE_CX]]);;

let IPS_CAUCHY_SCHWARZ = prove
 (`!(s:(A->complex)->bool) ip x y.
        ips_space s ip /\ x IN s /\ y IN s
        ==> norm(ip x y) <= ips_norm ip x * ips_norm ip y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "add" (el 1 ths) THEN LABEL_TAC "mul" (el 2 ths) THEN
    LABEL_TAC "add2" (el 4 ths) THEN LABEL_TAC "mul2" (el 5 ths) THEN
    LABEL_TAC "pos" (el 6 ths) THEN
    MP_TAC(SPECL [`x:A->complex`; `y:A->complex`] (el 3 ths))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `y = (\a:A. Cx(&0))` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `x:A->complex`] IPS_INNER_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC IPS_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?A B. ip (x:A->complex) x = Cx A /\
                      ip (y:A->complex) y = Cx B /\
                      &0 <= A /\ &0 < B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `y:A->complex`] IPS_NORM_EQ_0) THEN
    ASM_REWRITE_TAC[ips_norm; SQRT_EQ_0] THEN DISCH_TAC THEN
    USE_THEN "pos" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:A->complex) IN s`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(y:A->complex) IN s`))) THEN
    REWRITE_TAC[REAL] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`Re(ip (x:A->complex) x)`; `Re(ip (y:A->complex) y)`] THEN
    ASM_REWRITE_TAC[REAL_LT_LE] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`] IPS_INNER_LADD) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`] IPS_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= Re(ip (\a:A. Cx B * (x:A->complex) a + --(ip y x) * y a)
                (\a. Cx B * x a + --(ip y x) * y a))`
  MP_TAC THENL
   [REMOVE_THEN "pos" (MP_TAC o SPEC
      `\a:A. Cx B * (x:A->complex) a + --(ip y x) * y a`) THEN
    ANTS_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ip (\a:A. Cx B * (x:A->complex) a + --(ip y x) * y a)
       (\a. Cx B * x a + --(ip y x) * y a) =
    Cx(B * (B * A - norm(ip x y) pow 2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CNJ_CX; CNJ_NEG; CNJ_CNJ; CX_MUL; CX_SUB; CX_POW;
                 COMPLEX_NORM_POW_2] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RE_CX; REAL_LE_MUL_EQ] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ips_norm; RE_CX] THEN
  ASM_SIMP_TAC[GSYM SQRT_MUL; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC);;

let IPS_NORM_TRIANGLE = prove
 (`!(s:(A->complex)->bool) ip x y.
        ips_space s ip /\ x IN s /\ y IN s
        ==> ips_norm ip (\a. x a + y a) <= ips_norm ip x + ips_norm ip y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "add2" (el 4 ths) THEN
    MP_TAC(SPECL [`x:A->complex`; `y:A->complex`] (el 1 ths)) THEN
    MP_TAC(SPECL [`x:A->complex`; `y:A->complex`] (el 3 ths))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`] IPS_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?A B. ip (x:A->complex) x = Cx A /\
                      ip (y:A->complex) y = Cx B /\
                      &0 <= A /\ &0 <= B`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    DISCH_THEN(fun th ->
      let p = el 6 (CONJUNCTS th) in
      MP_TAC(SPEC `x:A->complex` p) THEN MP_TAC(SPEC `y:A->complex` p)) THEN
    ASM_REWRITE_TAC[REAL] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`Re(ip (x:A->complex) x)`; `Re(ip (y:A->complex) y)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ips_norm] THEN
  SUBGOAL_THEN
   `ip (\a:A. (x:A->complex) a + y a) (\a. x a + y a) =
    Cx(A + B + &2 * Re(ip x y))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `x:A->complex`; `y:A->complex`;
                   `\a:A. (x:A->complex) a + y a`] IPS_INNER_LADD) THEN
    ASM_SIMP_TAC[CX_ADD; GSYM COMPLEX_ADD_CNJ] THEN
    DISCH_THEN(K ALL_TAC) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ips_norm; RE_CX] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_LSQRT THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_LE_ADD] THEN
  MP_TAC(SPEC
   `(ip:(A->complex)->(A->complex)->complex) x y` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `A:real` SQRT_POW_2) THEN MP_TAC(SPEC `B:real` SQRT_POW_2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `((a:real) + b) pow 2 = a pow 2 + b pow 2 + &2 * (a * b)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let IPS_ORTHOGONAL_SUBSPACE = prove
 (`!(s:(A->complex)->bool) ip v.
        ips_space s ip /\ v SUBSET s
        ==> ips_orthogonal s ip v SUBSET s /\
            (\a. Cx(&0)) IN ips_orthogonal s ip v /\
            (!x y. x IN ips_orthogonal s ip v /\ y IN ips_orthogonal s ip v
                   ==> (\a. x a + y a) IN ips_orthogonal s ip v) /\
            (!c x. x IN ips_orthogonal s ip v
                   ==> (\a. c * x a) IN ips_orthogonal s ip v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ips_orthogonal; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [    CONJ_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
    ASM_MESON_TAC[IPS_INNER_ZERO; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A->complex`; `y:A->complex`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
    X_GEN_TAC `w:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:A->complex) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(ip:(A->complex)->(A->complex)->complex) w (\a. x a + y a) =
                  ip w x + ip w y`
    SUBST1_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ADD_LID];
    MAP_EVERY X_GEN_TAC [`c:complex`; `x:A->complex`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ips_space]; ALL_TAC] THEN
    X_GEN_TAC `w:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:A->complex) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(ip:(A->complex)->(A->complex)->complex) w (\a. c * x a) =
                  c * ip w x`
    SUBST1_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let IPS_EIGENSPACE_SUBSPACE = prove
 (`!(s:(A->complex)->bool) ip t mu.
        ips_space s ip /\ ips_linear s t
        ==> ips_eigenspace s t mu SUBSET s /\
            (\a. Cx(&0)) IN ips_eigenspace s t mu /\
            (!x y. x IN ips_eigenspace s t mu /\ y IN ips_eigenspace s t mu
                   ==> (\a. x a + y a) IN ips_eigenspace s t mu) /\
            (!c x. x IN ips_eigenspace s t mu
                   ==> (\a. c * x a) IN ips_eigenspace s t mu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. Cx(&0)) IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A->complex. x IN s /\ y IN s ==> (\a. x a + y a) IN s`
  ASSUME_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  SUBGOAL_THEN `!c x:A->complex. x IN s ==> (\a. c * x a) IN s`
  ASSUME_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  REWRITE_TAC[ips_eigenspace; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `\a:A. Cx(&0)`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; ETA_AX; BETA_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A->complex`; `y:A->complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB];
    MAP_EVERY X_GEN_TAC [`c:complex`; `x:A->complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_AC]]);;

let IPS_SYMMETRIC_EIGENVALUE_REAL = prove
 (`!(s:(A->complex)->bool) ip t mu x.
        ips_space s ip /\ ips_symmetric s ip t /\
        x IN ips_eigenspace s t mu /\ ~(x = (\a. Cx(&0)))
        ==> real mu`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ips_eigenspace; ips_symmetric; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ip (x:A->complex) x = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A->complex`; `x:A->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `mu:complex`; `x:A->complex`; `x:A->complex`]
    IPS_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ip (x:A->complex) (\a. mu * x a) = mu * ip x x`
  SUBST1_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL; REAL_CNJ]);;

let IPS_SYMMETRIC_EIGENSPACES_ORTHOGONAL = prove
 (`!(s:(A->complex)->bool) ip t mu nu x y.
        ips_space s ip /\ ips_symmetric s ip t /\
        x IN ips_eigenspace s t mu /\ y IN ips_eigenspace s t nu /\
        ~(mu = nu)
        ==> ip x y = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->(A->complex)`; `mu:complex`; `x:A->complex`]
    IPS_SYMMETRIC_EIGENVALUE_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ips_eigenspace; ips_symmetric; IN_ELIM_THM]) THEN
  ASM_CASES_TAC `x = (\a:A. Cx(&0))` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[IPS_INNER_ZERO]; ALL_TAC] THEN
  REWRITE_TAC[REAL_CNJ] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A->complex`; `y:A->complex`] o
                CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `mu:complex`; `x:A->complex`; `y:A->complex`]
    IPS_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(ip:(A->complex)->(A->complex)->complex) x
                  (\a. nu * (y:A->complex) a) =
                nu * ip x y`
  SUBST1_TAC THENL [ASM_SMT_TAC[ips_space]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL]);;
