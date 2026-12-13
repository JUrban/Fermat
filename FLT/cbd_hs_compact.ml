(* ========================================================================= *)
(* Compact operators on semi-definite inner product spaces of functions.     *)
(*                                                                           *)
(* The setting is that of FLT/cfunspectral.ml and of                         *)
(* FLT/cbd_hs_defs.ml: a space is a set s of functions A->complex with       *)
(* the pointwise operations and a positive semi-definite form ip on it that  *)
(* is linear in its second argument (ips_semi_space s ip), with ips_norm ip  *)
(* x = sqrt(Re(ip x x)). An operator t is compact on s (ips_compact_op s ip  *)
(* t) if it is linear on s and every sequence of s with bounded norms has a  *)
(* subsequence whose images converge in norm to a member of s. Limits are    *)
(* unique only up to vectors of norm 0, so the statements speak of norms     *)
(* wherever an equation of functions would be false in general. Sums over    *)
(* orthonormal bases are the unordered sums of Multivariate/family_sums.ml.  *)
(*                                                                           *)
(* The main theorems. First what integral operators with square-integrable   *)
(* kernels need:                                                             *)
(*                                                                           *)
(*   IPS_SEMI_COMPACT_OP_BOUNDED: a compact operator is bounded              *)
(*   IPS_COMPACT_OP_ZERO, _ADD, _CMUL, _VSUM: the compact operators form a   *)
(*     linear space                                                          *)
(*   IPS_COMPACT_OP_RANK_ONE, IPS_COMPACT_OP_FINITE_RANK: the operators      *)
(*     x |-> vsum (1..n) (\i. ip (u i) x * w i a) are compact                *)
(*   IPS_COMPACT_OP_COMPOSE: t o u and u o t are compact for t compact and   *)
(*     u bounded and linear; IPS_COMPACT_OP_COMPOSE_RESTRICT: u o t is       *)
(*     compact on every subset v of s into which u maps s                    *)
(*   IPS_COMPACT_OP_LIMIT, IPS_COMPACT_OP_APPROXIMABLE: on a complete space  *)
(*     a limit in operator norm of compact operators is compact              *)
(*   IPS_COMPACT_OP_HILBERT_SCHMIDT: on a complete space a bounded linear t  *)
(*     for which the family ips_norm ip (t e) pow 2 is summable over ONE     *)
(*     orthonormal basis is compact                                          *)
(*   IPS_COMPACT_OP_EIGENSPACE_FINITE_DIMENSIONAL: the eigenspaces of a      *)
(*     compact operator for eigenvalues other than 0 are finite dimensional  *)
(*     (for an operator that maps the vectors of norm 0 to 0)                *)
(*                                                                           *)
(* Then what rounds out the theory:                                          *)
(*                                                                           *)
(*   IPS_HILBERT_SCHMIDT_ADJOINT: the sum of ips_norm ip (t e) pow 2 over an *)
(*     orthonormal basis is the same for an adjoint of t and any other basis *)
(*   IPS_TRACE_PRODUCT_HILBERT_SCHMIDT: for two such operators the families  *)
(*     ip e (t1 (t2 e)) and ip e (t2 (t1 e)) are summable over any two       *)
(*     orthonormal bases, with the same sum                                  *)
(*   IPS_COMPACT_SYMMETRIC_ORTHOGONAL_EIGENVECTORS: the spectral theorem     *)
(*     ORTHOGONAL_ISUP_EIGENSPACE_NE_ZERO_EQ_KER of FLT/cfuncompactop        *)
(*     .ml on a semi-definite space                                          *)
(*   IPS_COMPACT_SYMMETRIC_EIGENVECTOR_EXISTS,                               *)
(*   IPS_COMMUTING_COMPACT_NORMAL_EIGENVECTOR: eigenvectors of a compact     *)
(*     symmetric operator, and joint eigenvectors of a commuting family of   *)
(*     compact operators closed under adjoints, on a definite space          *)
(*   IPS_COMPACT_FAMILY_EIGENSPACE_FINITE_DIMENSIONAL,                       *)
(*   IPS_COMPACT_FAMILY_ORTHOGONAL_EIGENVECTORS: for such a family on a      *)
(*     semi-definite space the joint eigenspaces for characters other than   *)
(*     0 are finite dimensional, and a vector orthogonal to the joint        *)
(*     eigenvectors with such characters is mapped to vectors of norm 0      *)
(*                                                                           *)
(* Further general lemmas: IPS_LINEAR_ZERO, IPS_LINEAR_ADD, _CMUL,           *)
(* _COMPOSITION, _VSUM (linear operators),                                   *)
(* IPS_ADJOINT_SYM, IPS_SEMI_NORM_VSUM_LE, IPS_SEMI_EIGENSPACE_SUBSPACE,     *)
(* IPS_HILBERT_SCHMIDT_APPROXIMATION (the estimate by which Hilbert-Schmidt  *)
(* operators are compact), IPS_COMPACT_OP_NO_ORTHONORMAL_EIGENVECTORS,       *)
(* IPS_COMPACT_OP_SCALAR_FINITE_DIMENSIONAL (a definite subspace on which a  *)
(* compact operator is a scalar other than 0 is finite dimensional) and      *)
(* IPS_COMPACT_OP_RESTRICT (restriction to a closed invariant subspace).     *)
(*                                                                           *)
(* The proofs are the textbook ones, each sketched in the comment of its     *)
(* section. From the tree they take the lemmas on definite spaces of         *)
(* FLT/cfunspectral.ml, cfunspecop.ml and cfuncompactop.ml (the              *)
(* spectral theorem for compact symmetric operators, IPS_ORTHONORMAL_SEQ),   *)
(* ips_complete of FLT/cfunhaarint.ml, the unordered sums over products      *)
(* of index sets, and SUBSEQUENCE_DIAGONALIZATION_LEMMA, DEPENDENT_CHOICE    *)
(* and the compactness of balls for the choices of subsequences. From        *)
(* FLT/cbd_hs_inner.ml they take the lemma layer for semi-definite           *)
(* spaces (Cauchy-Schwarz, triangle inequality), Bessel and Parseval, and    *)
(* the definite model of a semi-definite space.                              *)
(*                                                                           *)
(* Lemmas named CBDHSC_... are local to this file. Explicit constants only:  *)
(* no definitions, no overloads, no infix or priority changes; the file pins *)
(* the numeral priorities after its needs lines and restores the interface   *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 56 theorems of this file are kept.  *)

let cbd_hs_compact_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
type_invention_error := false;;
needs "FLT/cfuncompactop.ml";;
type_invention_error := true;;

let cbd_hs_compact_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: the subspace clauses and the linearity clauses of a      *)
(* semi-definite space as two conjunctions, in the form in which the proofs  *)
(* below take them as assumptions (CBDHSC_SUBSPACE: IPS_SEMI_ZERO,           *)
(* IPS_SEMI_ADD, IPS_SEMI_CMUL of FLT/cbd_hs_inner.ml together;              *)
(* CBDHSC_INNER_LINEAR: IPS_SEMI_INNER_RADD, IPS_SEMI_INNER_RMUL); real      *)
(* arithmetic of estimates; norms of sums and of chains of differences.      *)
(* ------------------------------------------------------------------------- *)

let CBDHSC_SUBSPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
        ips_semi_space s ip
        ==> (\a. Cx(&0)) IN s /\
            (!x y. x IN s /\ y IN s ==> (\a. x a + y a) IN s) /\
            (!c x. x IN s ==> (\a. c * x a) IN s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CBDHSC_INNER_LINEAR = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
        ips_semi_space s ip
        ==> (!x y z. x IN s /\ y IN s /\ z IN s
                     ==> ip x (\a. y a + z a) = ip x y + ip x z) /\
            (!c x y. x IN s /\ y IN s ==> ip x (\a. c * y a) = c * ip x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CBDHSC_LINEAR_IN = prove
 (`!(s:(A->complex)->bool) (t:(A->complex)->(A->complex)) x.
        ips_linear s t /\ x IN s ==> t x IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDHSC_COMPACT_LINEAR = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)).
        ips_compact_op s ip t ==> ips_linear s t`,
  SIMP_TAC[ips_compact_op]);;

let CBDHSC_SCALE_LT = prove
 (`!(c:real) (d:real) (e:real).
        &0 <= c /\ &0 <= d /\ &0 < e /\ d < e / (c + &1) ==> c * d < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `d < e / (c + &1)` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let CBDHSC_BOUND_LE = prove
 (`!(c:real) (w:real) (b:real) (z:real).
        &0 <= w /\ w <= b /\ z <= c * w ==> z <= abs c * abs b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * w:real` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs c * w` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC]);;

let CBDHSC_BOUND_LT = prove
 (`!(c:real) (d:real) (e:real) (z:real).
        &0 <= d /\ &0 < e /\ d < e / (abs c + &1) /\ z <= c * d ==> z < e`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `abs c * d` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * d:real` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_LE];
    MATCH_MP_TAC CBDHSC_SCALE_LT THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let CBDHSC_THIRD = prove
 (`!(c:real) (w:real) (b:real) (e:real) (z:real).
        &0 <= w /\ w <= b /\ &0 < e /\
        abs c < e / (&3 * (abs b + &1)) /\ z <= c * w
        ==> z < e / &3`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `abs c * abs b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDHSC_BOUND_LE THEN EXISTS_TAC `w:real` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `abs c < e / (&3 * (abs b + &1))` THEN
    SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < &3 * (abs b + &1)`] THEN
    REAL_ARITH_TAC]);;

let CBDHSC_LE_EPSILON = prove
 (`!(z:real) (y:real). (!e. &0 < e ==> z <= y + e) ==> z <= y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < z - y) ==> z <= y`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(z - y) / &2`) THEN ASM_REAL_ARITH_TAC);;

let CBDHSC_NORM_ADD_SUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (u:A->complex) (v:A->complex) (l:A->complex) (m:A->complex).
        ips_semi_space s ip /\ u IN s /\ v IN s /\ l IN s /\ m IN s
        ==> ips_norm ip (\a. (u a + v a) - (l a + m a)) <=
            ips_norm ip (\a. u a - l a) + ips_norm ip (\a. v a - m a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `(\a. u a - l a):A->complex`;
                 `(\a. v a - m a):A->complex`] IPS_SEMI_NORM_TRIANGLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CBDHSC_NORM_SUB_CHAIN = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (p:A->complex) (p':A->complex) (q:A->complex) (q':A->complex)
    (l:A->complex).
        ips_semi_space s ip /\ p IN s /\ p' IN s /\ q IN s /\ q' IN s /\
        l IN s
        ==> ips_norm ip (\a. p a - q a) <=
            ips_norm ip (\a. p a - p' a) + ips_norm ip (\a. p' a - l a) +
            ips_norm ip (\a. q' a - l a) + ips_norm ip (\a. q a - q' a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `p:A->complex`; `p':A->complex`; `q:A->complex`]
        IPS_SEMI_NORM_SUB_TRIANGLE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `p':A->complex`; `l:A->complex`; `q:A->complex`]
        IPS_SEMI_NORM_SUB_TRIANGLE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `l:A->complex`; `q':A->complex`; `q:A->complex`]
        IPS_SEMI_NORM_SUB_TRIANGLE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `l:A->complex`; `q':A->complex`] IPS_SEMI_NORM_SUB_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `q':A->complex`; `q:A->complex`] IPS_SEMI_NORM_SUB_SYM) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linear operators: zero, sums, multiples, composites; the adjoint          *)
(* relation read from the other side.                                        *)
(* ------------------------------------------------------------------------- *)

let IPS_LINEAR_ZERO = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)).
        ips_semi_space s ip /\ ips_linear s t
        ==> t (\a. Cx(&0)) = (\a. Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `(\a. Cx(&0)):A->complex`] o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [ips_linear]) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]);;

let IPS_LINEAR_ADD = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (t':(A->complex)->(A->complex)).
        ips_semi_space s ip /\ ips_linear s t /\ ips_linear s t'
        ==> ips_linear s (\x a. t x a + t' x a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  ASM_SIMP_TAC[ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let IPS_LINEAR_COMPOSITION = prove
 (`!(s:(A->complex)->bool) (t:(A->complex)->(A->complex))
    (u:(A->complex)->(A->complex)).
        ips_linear s t /\ ips_linear s u ==> ips_linear s (\x. t (u x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The compact operators form a linear space: zero, sums, multiples and      *)
(* finite sums (subsequences of subsequences).                               *)
(* ------------------------------------------------------------------------- *)

let IPS_COMPACT_OP_ZERO = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
        ips_semi_space s ip ==> ips_compact_op s ip (\x a. Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SEMI_NORM_ZERO) THEN
  REWRITE_TAC[ips_compact_op; ips_linear] THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\n:num. n`; `(\a. Cx(&0)):A->complex`] THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN MESON_TAC[]);;

let IPS_COMPACT_OP_ADD = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) t t'.
   ips_semi_space s ip /\ ips_compact_op s ip t /\ ips_compact_op s ip t'
   ==> ips_compact_op s ip (\x a. t x a + t' x a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_compact_op] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IPS_LINEAR_ADD THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A->complex`; `b:real`] THEN
  DISCH_THEN(LABEL_TAC "xb") THEN
  USE_THEN "c1" (MP_TAC o SPECL [`x:num->A->complex`; `b:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:num->num` (X_CHOOSE_THEN `l1:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "k1"))))) THEN
  USE_THEN "c2" (MP_TAC o BETA_RULE o SPECL
   [`(\n. x ((r1:num->num) n)):num->A->complex`; `b:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:num->num` (X_CHOOSE_THEN `l2:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "k2"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`(\n. r1 ((r2:num->num) n)):num->num`; `(\a. l1 a + l2 a):A->complex`] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "k1" (MP_TAC o SPEC `e / &2`) THEN
  REMOVE_THEN "k2" (MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` (LABEL_TAC "m2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (LABEL_TAC "m1")) THEN
  EXISTS_TAC `n1 + n2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `r2:num->num` MONOTONE_BIGGER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  REMOVE_THEN "m1" (MP_TAC o SPEC `(r2:num->num) n`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "m2" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(t:(A->complex)->(A->complex))
       ((x:num->A->complex) ((r1:num->num) ((r2:num->num) n)))`;
    `(t':(A->complex)->(A->complex))
       ((x:num->A->complex) ((r1:num->num) ((r2:num->num) n)))`;
    `l1:A->complex`; `l2:A->complex`] CBDHSC_NORM_ADD_SUB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CBDHSC_LINEAR_IN]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let IPS_COMPACT_OP_VSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (k:K->bool) (t:K->(A->complex)->(A->complex)).
        ips_semi_space s ip /\ FINITE k /\
        (!i. i IN k ==> ips_compact_op s ip (t i))
        ==> ips_compact_op s ip (\x a. vsum k (\i. t i x a))`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `ips_semi_space (s:(A->complex)->bool) ip` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IPS_COMPACT_OP_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `t:K->(A->complex)->(A->complex)` THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(t:K->(A->complex)->(A->complex)) j`;
    `(\x a. vsum k (\i. (t:K->(A->complex)->(A->complex)) i x a))
     :(A->complex)->(A->complex)`] IPS_COMPACT_OP_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Operators of finite rank are compact: for rank one the coefficients       *)
(* ip u (x n) lie in a ball of complex, which is compact.                    *)
(* ------------------------------------------------------------------------- *)

let IPS_COMPACT_OP_RANK_ONE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (u:A->complex) (w:A->complex).
        ips_semi_space s ip /\ u IN s /\ w IN s
        ==> ips_compact_op s ip (\x a. ip u x * w a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_INNER_LINEAR) THEN
  REWRITE_TAC[ips_compact_op; ips_linear] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A->complex`; `b:real`] THEN
  DISCH_THEN(LABEL_TAC "xb") THEN
  SUBGOAL_THEN `&0 <= ips_norm ip (w:A->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `cball(Cx(&0),ips_norm ip (u:A->complex) * abs b)` compact) THEN
  REWRITE_TAC[COMPACT_CBALL] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(\n. ip (u:A->complex) ((x:num->A->complex) n)):num->complex`) THEN
  REWRITE_TAC[IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "xb" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `ips_norm ip (u:A->complex) *
                ips_norm ip ((x:num->A->complex) n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IPS_SEMI_CAUCHY_SCHWARZ THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
        EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (X_CHOOSE_THEN `r:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "lim"))))) THEN
  MAP_EVERY EXISTS_TAC [`r:num->num`; `(\a. z * w a):A->complex`] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `e / (ips_norm ip (w:A->complex) + &1)` o
    GEN_REWRITE_RULE I [LIM_SEQUENTIALLY]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[o_THM; dist] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(ip:(A->complex)->(A->complex)->complex) u
       ((x:num->A->complex) ((r:num->num) n)) - z`;
    `w:A->complex`] IPS_SEMI_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  MATCH_MP_TAC CBDHSC_SCALE_LT THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Composition of a compact operator t with a bounded linear one u: t o u    *)
(* and u o t are compact, and u o t is compact on every subset v into        *)
(* which u maps (v need not be a subspace).                                  *)
(* ------------------------------------------------------------------------- *)

let IPS_COMPACT_OP_COMPOSE_RESTRICT = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) t u c.
   ips_semi_space s ip /\ v SUBSET s /\ ips_compact_op s ip t /\
   ips_linear s u /\ (!x. x IN s ==> ips_norm ip (u x) <= c * ips_norm ip x) /\
   (!x. x IN s ==> u x IN v)
   ==> ips_compact_op v ip (\x. u (t x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_compact_op] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bd")
       (LABEL_TAC "uv")))))) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "vs") THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `u:(A->complex)->(A->complex)`; `t:(A->complex)->(A->complex)`]
      IPS_LINEAR_COMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CBDHSC_LINEAR_IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A->complex`; `b:real`] THEN
  DISCH_THEN(LABEL_TAC "xb") THEN
  USE_THEN "c1" (MP_TAC o SPECL [`x:num->A->complex`; `b:real`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` (X_CHOOSE_THEN `l:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "k1"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`r:num->num`; `(u:(A->complex)->(A->complex)) l`] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "k1" (MP_TAC o SPEC `e / (abs c + &1)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:(A->complex)->(A->complex)) ((x:num->A->complex) ((r:num->num) n))
    IN s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CBDHSC_LINEAR_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. (t:(A->complex)->(A->complex))
           ((x:num->A->complex) ((r:num->num) n)) a - l a) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `u:(A->complex)->(A->complex)`;
    `(t:(A->complex)->(A->complex)) ((x:num->A->complex) ((r:num->num) n))`;
    `l:A->complex`] IPS_SEMI_LINEAR_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDHSC_BOUND_LT THEN
  MAP_EVERY EXISTS_TAC
   [`c:real`;
    `ips_norm ip (\a. (t:(A->complex)->(A->complex))
                        ((x:num->A->complex) ((r:num->num) n)) a - l a)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A limit in operator norm of compact operators on a complete space is      *)
(* compact: a diagonal subsequence along which every tn i (x n) converges    *)
(* (SUBSEQUENCE_DIAGONALIZATION_LEMMA for sequences of indices), then the    *)
(* images under t form a Cauchy sequence. The second form: for every e > 0   *)
(* a compact operator within e of t.                                         *)
(* ------------------------------------------------------------------------- *)

let IPS_COMPACT_OP_LIMIT = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) t
    (tn:num->(A->complex)->(A->complex)) (c:num->real).
   ips_semi_space s ip /\ ips_complete s ip /\ ips_linear s t /\
   (!n. ips_compact_op s ip (tn n)) /\
   (!n x. x IN s
          ==> ips_norm ip (\a. t x a - tn n x a) <= c n * ips_norm ip x) /\
   (c ---> &0) sequentially
   ==> ips_compact_op s ip t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cmp")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tn")
      (CONJUNCTS_THEN2 (LABEL_TAC "app") (LABEL_TAC "c0")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  SUBGOAL_THEN
   `!n (y:A->complex).
        y IN s ==> (tn:num->(A->complex)->(A->complex)) n y IN s`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "tn" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[ips_compact_op] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ips_linear] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ips_compact_op] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A->complex`; `b:real`] THEN
  DISCH_THEN(LABEL_TAC "xb") THEN
  (* a subsequence along which every tn i (x n) converges *)
  MP_TAC(ISPEC
   `\(i:num) (k:num->num).
        ?l:A->complex.
            l IN s /\
            !e. &0 < e
                ==> ?m. !n. m <= n
                            ==> ips_norm ip
                                  (\a. (tn:num->(A->complex)->(A->complex)) i
                                         ((x:num->A->complex) (k n)) a - l a)
                                < e`
   SUBSEQUENCE_DIAGONALIZATION_LEMMA) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `q:num->num`] THEN
      USE_THEN "tn" (MP_TAC o SPEC `i:num`) THEN
      REWRITE_TAC[ips_compact_op] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(\n. (x:num->A->complex) ((q:num->num) n)):num->A->complex`;
        `b:real`] o CONJUNCT2) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num->num` (X_CHOOSE_THEN `l:A->complex`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `r:num->num` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `l:A->complex` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`i:num`; `q:num->num`; `k1:num->num`; `k2:num->num`; `m0:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `l:A->complex` STRIP_ASSUME_TAC) (LABEL_TAC "k12")) THEN
      EXISTS_TAC `l:A->complex` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
      EXISTS_TAC `MAX m0 n0` THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[ARITH_RULE `MAX a b <= c <=> a <= c /\ b <= c`] THEN
      STRIP_TAC THEN
      REMOVE_THEN "k12" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n':num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `\n:num. n`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dg"))) THEN
  EXISTS_TAC `k:num->num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. (x:num->A->complex) ((k:num->num) n) IN s /\
        ips_norm ip (x (k n)) <= b`
  (LABEL_TAC "xk") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the images under t form a Cauchy sequence *)
  REMOVE_THEN "cmp" (MP_TAC o SPEC
   `(\n. (t:(A->complex)->(A->complex))
           ((x:num->A->complex) ((k:num->num) n))):num->A->complex` o
   GEN_REWRITE_RULE I [ips_complete]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[CBDHSC_LINEAR_IN]; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  USE_THEN "c0" (MP_TAC o SPEC `e / (&3 * (abs b + &1))` o
    GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
  REWRITE_TAC[LE_REFL; REAL_SUB_RZERO] THEN DISCH_TAC THEN
  USE_THEN "dg" (MP_TAC o SPEC `n0:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e / &6`))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n1:num` THEN
  DISCH_THEN(LABEL_TAC "m1") THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
  REMOVE_THEN "m1" (fun th ->
    MP_TAC(SPEC `m:num` th) THEN MP_TAC(SPEC `n:num` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  USE_THEN "xk" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  USE_THEN "xk" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(t:(A->complex)->(A->complex)) ((x:num->A->complex) ((k:num->num) m))`;
    `(tn:num->(A->complex)->(A->complex)) n0
       ((x:num->A->complex) ((k:num->num) m))`;
    `(t:(A->complex)->(A->complex)) ((x:num->A->complex) ((k:num->num) n))`;
    `(tn:num->(A->complex)->(A->complex)) n0
       ((x:num->A->complex) ((k:num->num) n))`;
    `l0:A->complex`] CBDHSC_NORM_SUB_CHAIN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CBDHSC_LINEAR_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(c:num->real) n0`;
    `ips_norm ip ((x:num->A->complex) ((k:num->num) m))`; `b:real`; `e:real`;
    `ips_norm ip
      (\a. (t:(A->complex)->(A->complex))
             ((x:num->A->complex) ((k:num->num) m)) a -
           (tn:num->(A->complex)->(A->complex)) n0 (x (k m)) a)`]
    CBDHSC_THIRD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(c:num->real) n0`;
    `ips_norm ip ((x:num->A->complex) ((k:num->num) n))`; `b:real`; `e:real`;
    `ips_norm ip
      (\a. (t:(A->complex)->(A->complex))
             ((x:num->A->complex) ((k:num->num) n)) a -
           (tn:num->(A->complex)->(A->complex)) n0 (x (k n)) a)`]
    CBDHSC_THIRD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let IPS_COMPACT_OP_APPROXIMABLE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)).
        ips_semi_space s ip /\ ips_complete s ip /\ ips_linear s t /\
        (!e. &0 < e
             ==> ?t'. ips_compact_op s ip t' /\
                      !x. x IN s
                          ==> ips_norm ip (\a. t x a - t' x a) <=
                              e * ips_norm ip x)
        ==> ips_compact_op s ip t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ?t'. ips_compact_op (s:(A->complex)->bool) ip t' /\
             !x. x IN s
                 ==> ips_norm ip (\a. (t:(A->complex)->(A->complex)) x a -
                                      t' x a) <=
                     inv(&n + &1) * ips_norm ip x`
  MP_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `tn:num->(A->complex)->(A->complex)`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC IPS_COMPACT_OP_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`tn:num->(A->complex)->(A->complex)`; `(\n. inv(&n + &1)):num->real`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `&1` REALLIM_1_OVER_N_OFFSET) THEN
  REWRITE_TAC[REAL_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Finite linear combinations: the Cauchy-Schwarz inequality for finite      *)
(* sums of reals, linearity of operators and the triangle inequality.        *)
(* ------------------------------------------------------------------------- *)

let CBDHSC_SUM_CAUCHY_SCHWARZ = prove
 (`!(k:K->bool) (f:K->real) (h:K->real).
        FINITE k
        ==> sum k (\i. f i * h i) pow 2 <=
            sum k (\i. f i pow 2) * sum k (\i. h i pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= sum k (\i:K. sum k (\j. ((f:K->real) i * h j - f j * h i) pow 2))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_RING
   `(a * b - c * d:real) pow 2 =
    a pow 2 * b pow 2 - &2 * (a * d) * (c * b) + c pow 2 * d pow 2`] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_LMUL; SUM_RMUL] THEN
  ABBREV_TAC `sa = sum k (\i. (f:K->real) i pow 2)` THEN
  ABBREV_TAC `sb = sum k (\i. (h:K->real) i pow 2)` THEN
  ABBREV_TAC `sc = sum k (\i. (f:K->real) i * h i)` THEN
  REAL_ARITH_TAC);;

let CBDHSC_CS_COMBINE = prove
 (`!(v:real) (sq:real) (sp:real) (sr:real) (x:real) (d:real).
        &0 <= v /\ v <= sq /\ sq pow 2 <= sp * sr /\
        &0 <= sp /\ sp <= x pow 2 /\ &0 <= sr /\ sr <= d pow 2 /\
        &0 <= x /\ &0 <= d
        ==> v <= d * x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(sq:real) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sp * sr:real` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

let IPS_LINEAR_VSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (k:K->bool) (c:K->complex)
    (y:K->A->complex).
        ips_semi_space s ip /\ ips_linear s t /\ FINITE k /\
        (!i. i IN k ==> y i IN s)
        ==> (\a. vsum k (\i. c i * y i a)) IN s /\
            t (\a. vsum k (\i. c i * y i a)) =
            (\a. vsum k (\i. c i * t (y i) a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`] IPS_LINEAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\a. vsum (j INSERT k) (\i. (c:K->complex) i * (y:K->A->complex) i a)) =
    (\a. c j * y j a + vsum k (\i. c i * y i a)) /\
    (\a. vsum (j INSERT k)
           (\i. (c:K->complex) i *
                (t:(A->complex)->(A->complex)) ((y:K->A->complex) i) a)) =
    (\a. c j * t (y j) a + vsum k (\i. c i * t (y i) a))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a. (c:K->complex) j * (y:K->A->complex) j a) IN s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ETA_AX]);;

let IPS_SEMI_NORM_VSUM_LE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (k:K->bool) (c:K->complex) (y:K->A->complex).
        ips_semi_space s ip /\ FINITE k /\ (!i. i IN k ==> y i IN s)
        ==> (\a. vsum k (\i. c i * y i a)) IN s /\
            ips_norm ip (\a. vsum k (\i. c i * y i a)) <=
            sum k (\i. norm(c i) * ips_norm ip (y i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SEMI_NORM_ZERO) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\a. vsum (j INSERT k) (\i. (c:K->complex) i * (y:K->A->complex) i a)) =
    (\a. c j * y j a + vsum k (\i. c i * y i a))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[VSUM_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  SUBGOAL_THEN `(\a. (c:K->complex) j * (y:K->A->complex) j a) IN s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. (c:K->complex) j * (y:K->A->complex) j a +
         vsum k (\i. c i * y i a)) IN s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(\a. (c:K->complex) j * (y:K->A->complex) j a):A->complex`;
    `(\a. vsum k (\i. (c:K->complex) i * (y:K->A->complex) i a))
     :A->complex`] IPS_SEMI_NORM_TRIANGLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(c:K->complex) j`; `(y:K->A->complex) j`] IPS_SEMI_NORM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hilbert-Schmidt operators are compact. If the squares of the norms of     *)
(* the images of ONE orthonormal basis are summable, a bounded linear t is   *)
(* within d of the finite rank operator of a finite part f of the basis      *)
(* outside which these squares sum to at most d pow 2: x is close to its     *)
(* expansion over a finite u that contains f (Parseval), and the part of     *)
(* the expansion over u DIFF f is small by Cauchy-Schwarz and Bessel.        *)
(* ------------------------------------------------------------------------- *)

let CBDHSC_BASIS_SUBSET = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (v:(A->complex)->bool).
        ips_orthonormal_basis s ip b /\ v SUBSET b
        ==> v SUBSET s /\ ips_orthonormal ip v /\ !e. e IN v ==> e IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthonormal_basis] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) ASSUME_TAC) THEN
  SUBGOAL_THEN `(v:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `b:(A->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM SUBSET] THEN
  UNDISCH_TAC `(v:(A->complex)->bool) SUBSET b` THEN
  REWRITE_TAC[ips_orthonormal; SUBSET] THEN
  DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let IPS_HILBERT_SCHMIDT_APPROXIMATION = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (b:(A->complex)->bool)
    (f:(A->complex)->bool) (c:real) (d:real) (x:A->complex).
        ips_semi_space s ip /\ ips_linear s t /\
        (!x. x IN s ==> ips_norm ip (t x) <= c * ips_norm ip x) /\
        ips_orthonormal_basis s ip b /\ FINITE f /\ f SUBSET b /\ &0 <= d /\
        (!h. FINITE h /\ h SUBSET b /\ DISJOINT f h
             ==> sum h (\e. ips_norm ip (t e) pow 2) <= d pow 2) /\
        x IN s
        ==> ips_norm ip (\a. t x a - vsum f (\e. ip e x * t e a)) <=
            d * ips_norm ip x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bd") (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tail")
       ASSUME_TAC)))))))) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  (* subsets of the basis are orthonormal subsets of s *)
  SUBGOAL_THEN
   `!v:(A->complex)->bool. v SUBSET b ==> v SUBSET s /\ ips_orthonormal ip v`
  (LABEL_TAC "sub") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `b:(A->complex)->bool`;
      `v:(A->complex)->bool`] CBDHSC_BASIS_SUBSET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ips_norm ip (x:A->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDHSC_LE_EPSILON THEN X_GEN_TAC `e0:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < e0 / (abs c + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* a finite u with f SUBSET u SUBSET b and x close to its expansion p *)
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `b:(A->complex)->bool`;
    `x:A->complex`] IPS_ORTHONORMAL_BASIS_PARSEVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[family_sums] THEN
  DISCH_THEN(MP_TAC o SPEC `(e0 / (abs c + &1)) pow 2`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:(A->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "pv")))) THEN
  SUBGOAL_THEN
   `FINITE ((u0:(A->complex)->bool) UNION f) /\ u0 SUBSET (u0 UNION f) /\
    f SUBSET (u0 UNION f) /\ (u0 UNION f) SUBSET b`
  MP_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; UNION_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `u = (u0:(A->complex)->bool) UNION f` THEN STRIP_TAC THEN
  REMOVE_THEN "pv" (MP_TAC o SPEC `u:(A->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[o_DEF] LIFT_SUM); DIST_LIFT] THEN
  DISCH_TAC THEN
  USE_THEN "sub" (MP_TAC o SPEC `u:(A->complex)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `p = (\a. vsum u (\e. (ip:(A->complex)->(A->complex)->complex) e x * e a))
        :A->complex` THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`; `u:(A->complex)->bool`;
    `(\e. (ip:(A->complex)->(A->complex)->complex) e x)
     :(A->complex)->complex`;
    `(\e. e):(A->complex)->(A->complex)`] IPS_LINEAR_VSUM) THEN
  ASM_REWRITE_TAC[GSYM SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tp")) THEN
  SUBGOAL_THEN `(\a. (x:A->complex) a - p a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_norm ip (\a. (x:A->complex) a - p a) < e0 / (abs c + &1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `u:(A->complex)->bool`;
      `x:A->complex`] IPS_ORTHONORMAL_PARTIAL_SUM_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_norm ip (\a. (t:(A->complex)->(A->complex)) x a -
                     t (p:A->complex) a) < e0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`;
      `t:(A->complex)->(A->complex)`; `x:A->complex`; `p:A->complex`]
      IPS_SEMI_LINEAR_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC CBDHSC_BOUND_LT THEN
    MAP_EVERY EXISTS_TAC
     [`c:real`; `ips_norm ip (\a. (x:A->complex) a - p a)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the part of the expansion outside f *)
  SUBGOAL_THEN
   `FINITE ((u:(A->complex)->bool) DIFF f) /\ (u DIFF f) SUBSET b /\
    DISJOINT f (u DIFF f) /\
    (\a. (t:(A->complex)->(A->complex)) (p:A->complex) a -
         vsum f (\e. (ip:(A->complex)->(A->complex)->complex) e x * t e a)) =
    (\a. vsum (u DIFF f) (\e. ip e x * t e a))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIFF];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `u:(A->complex)->bool` THEN
      ASM_REWRITE_TAC[SUBSET_DIFF];
      SET_TAC[];
      USE_THEN "tp" SUBST1_TAC THEN ASM_SIMP_TAC[VSUM_DIFF]];
    ALL_TAC] THEN
  REMOVE_THEN "tp" (K ALL_TAC) THEN
  ABBREV_TAC `h = (u:(A->complex)->bool) DIFF f` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:(A->complex)->bool.
        v SUBSET b
        ==> !e. e IN v ==> (t:(A->complex)->(A->complex)) e IN s`
  (LABEL_TAC "ts") THENL
   [GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDHSC_LINEAR_IN THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MP_TAC o SPEC `v:(A->complex)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sub" (MP_TAC o SPEC `h:(A->complex)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `f:(A->complex)->bool`;
    `(\e. (ip:(A->complex)->(A->complex)->complex) e x)
     :(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`] IPS_SEMI_NORM_VSUM_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ts" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `h:(A->complex)->bool`;
    `(\e. (ip:(A->complex)->(A->complex)->complex) e x)
     :(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`] IPS_SEMI_NORM_VSUM_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ts" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ips_norm ip
      (\a. vsum h (\e. (ip:(A->complex)->(A->complex)->complex) e x *
                       (t:(A->complex)->(A->complex)) e a)) <=
    d * ips_norm ip (x:A->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDHSC_CS_COMBINE THEN
    MAP_EVERY EXISTS_TAC
     [`sum h (\e. norm((ip:(A->complex)->(A->complex)->complex) e x) *
                 ips_norm ip ((t:(A->complex)->(A->complex)) e))`;
      `sum h (\e. norm((ip:(A->complex)->(A->complex)->complex) e x) pow 2)`;
      `sum h (\e. ips_norm ip ((t:(A->complex)->(A->complex)) e) pow 2)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`h:(A->complex)->bool`;
        `(\e. norm((ip:(A->complex)->(A->complex)->complex) e x))
         :(A->complex)->real`;
        `(\e. ips_norm ip ((t:(A->complex)->(A->complex)) e))
         :(A->complex)->real`] CBDHSC_SUM_CAUCHY_SCHWARZ) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC IPS_BESSEL_INEQUALITY_FINITE THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2];
      USE_THEN "tail" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(t:(A->complex)->(A->complex)) x`;
    `(t:(A->complex)->(A->complex)) (p:A->complex)`;
    `(\a. vsum f (\e. (ip:(A->complex)->(A->complex)->complex) e x *
                      (t:(A->complex)->(A->complex)) e a)):A->complex`]
    IPS_SEMI_NORM_SUB_TRIANGLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CBDHSC_LINEAR_IN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let IPS_COMPACT_OP_HILBERT_SCHMIDT = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) t
    (b:(A->complex)->bool) c.
   ips_semi_space s ip /\ ips_complete s ip /\ ips_linear s t /\
   (!x. x IN s ==> ips_norm ip (t x) <= c * ips_norm ip x) /\
   ips_orthonormal_basis s ip b /\
   family_summable b (\e. lift(ips_norm ip (t e) pow 2))
   ==> ips_compact_op s ip t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bd")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hs")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ips_orthonormal_basis]) THEN
  MATCH_MP_TAC IPS_COMPACT_OP_APPROXIMABLE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  USE_THEN "hs" (MP_TAC o SPEC `(d:real) pow 2` o
    GEN_REWRITE_RULE I [FAMILY_SUMMABLE_CAUCHY]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(A->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "tl")))) THEN
  EXISTS_TAC
   `(\x a. vsum f (\e. (ip:(A->complex)->(A->complex)->complex) e x *
                       (t:(A->complex)->(A->complex)) e a))
    :(A->complex)->(A->complex)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `f:(A->complex)->bool`;
      `(\e x a. (ip:(A->complex)->(A->complex)->complex) e x *
                (t:(A->complex)->(A->complex)) e a)
       :(A->complex)->(A->complex)->(A->complex)`] IPS_COMPACT_OP_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
     [UNDISCH_TAC `(b:(A->complex)->bool) SUBSET s` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(f:(A->complex)->bool) SUBSET b` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `e:A->complex`;
      `(t:(A->complex)->(A->complex)) e`] IPS_COMPACT_OP_RANK_ONE) THEN
    ASM_SIMP_TAC[CBDHSC_LINEAR_IN];
    ALL_TAC] THEN
  X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`; `b:(A->complex)->bool`;
    `f:(A->complex)->bool`; `c:real`; `d:real`; `x:A->complex`]
    IPS_HILBERT_SCHMIDT_APPROXIMATION) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  X_GEN_TAC `h:(A->complex)->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "tl" (MP_TAC o SPEC `h:(A->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[o_DEF] LIFT_SUM); NORM_LIFT] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Eigenspaces of a compact operator for eigenvalues other than 0 are        *)
(* finite dimensional: a definite subspace on which the operator acts as a   *)
(* scalar c, not 0, would otherwise contain an orthonormal sequence          *)
(* (IPS_ORTHONORMAL_SEQ), whose images have mutual distance sqrt 2 * |c|.    *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_EIGENSPACE_SUBSPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (c:complex).
        ips_semi_space s ip /\ ips_linear s t
        ==> ips_eigenspace s t c SUBSET s /\
            (\a. Cx(&0)) IN ips_eigenspace s t c /\
            (!x y. x IN ips_eigenspace s t c /\ y IN ips_eigenspace s t c
                   ==> (\a. x a + y a) IN ips_eigenspace s t c) /\
            (!k x. x IN ips_eigenspace s t c
                   ==> (\a. k * x a) IN ips_eigenspace s t c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`] IPS_LINEAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  REWRITE_TAC[ips_eigenspace; IN_ELIM_THM; SUBSET] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_AC]]);;

let IPS_COMPACT_OP_NO_ORTHONORMAL_EIGENVECTORS = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (c:complex) (e:num->A->complex).
        ips_semi_space s ip /\ ips_compact_op s ip t /\ ~(c = Cx(&0)) /\
        (!n. e n IN s /\ t (e n) = (\a. c * e n a)) /\
        (!i j. ip (e i) (e j) = if i = j then Cx(&1) else Cx(&0))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "en")
      (LABEL_TAC "on"))))) THEN
  SUBGOAL_THEN `!n. ips_norm ip ((e:num->A->complex) n) = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ips_norm; RE_CX; SQRT_1]; ALL_TAC] THEN
  REWRITE_TAC[ips_compact_op] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:num->A->complex`; `&1:real`] o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` (X_CHOOSE_THEN `l:A->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `norm(c:complex) / &2`))))) THEN
  ASM_REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (fun th ->
    MP_TAC(SPEC `n0:num` th) THEN MP_TAC(SPEC `SUC n0` th))) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `n0 <= SUC n0`] THEN
  ABBREV_TAC `i = (r:num->num) n0` THEN
  ABBREV_TAC `j = (r:num->num) (SUC n0)` THEN
  SUBGOAL_THEN `~(i:num = j)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i"; "j"] THEN MATCH_MP_TAC LT_IMP_NE THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  SUBGOAL_THEN `(e:num->A->complex) i IN s /\ e j IN s` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. c * (e:num->A->complex) i a) IN s /\ (\a. c * e j a) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a. (e:num->A->complex) i a - e j a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ips_norm ip (\a. (e:num->A->complex) i a - e j a)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`;
      `(e:num->A->complex) i`; `(e:num->A->complex) j`]
      IPS_SEMI_NORM_SUB_POW2) THEN
    ASM_REWRITE_TAC[RE_CX; REAL_POW_ONE] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`;
      `(\a. (e:num->A->complex) i a - e j a):A->complex`]
      IPS_SEMI_NORM_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`2`; `ips_norm ip (\a. (e:num->A->complex) i a - e j a)`;
      `&1:real`] REAL_POW_LT2) THEN
    REWRITE_TAC[ARITH_EQ; REAL_POW_ONE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(c:complex) <=
    ips_norm ip (\a. c * (e:num->A->complex) i a - c * e j a)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`; `c:complex`;
      `(\a. (e:num->A->complex) i a - e j a):A->complex`]
      IPS_SEMI_NORM_MUL) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(\a. c * (e:num->A->complex) i a):A->complex`; `l:A->complex`;
    `(\a. c * (e:num->A->complex) j a):A->complex`]
    IPS_SEMI_NORM_SUB_TRIANGLE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `(\a. c * (e:num->A->complex) j a):A->complex`; `l:A->complex`]
    IPS_SEMI_NORM_SUB_SYM) THEN
  USE_THEN "en" (fun th ->
    MP_TAC(CONJUNCT2(SPEC `i:num` th)) THEN
    MP_TAC(CONJUNCT2(SPEC `j:num` th))) THEN
  REPEAT(DISCH_THEN(SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let IPS_COMPACT_OP_SCALAR_FINITE_DIMENSIONAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (c:complex) (w:(A->complex)->bool).
        ips_semi_space s ip /\ ips_compact_op s ip t /\ ~(c = Cx(&0)) /\
        w SUBSET s /\ (\a. Cx(&0)) IN w /\
        (!x y. x IN w /\ y IN w ==> (\a. x a + y a) IN w) /\
        (!k x. x IN w ==> (\a. k * x a) IN w) /\
        (!x. x IN w /\ ip x x = Cx(&0) ==> x = (\a. Cx(&0))) /\
        (!x. x IN w ==> t x = (\a. c * x a))
        ==> ips_finite_dimensional w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wadd")
     (CONJUNCTS_THEN2 (LABEL_TAC "wmul") (CONJUNCTS_THEN2 (LABEL_TAC "wdef")
      (LABEL_TAC "weig"))))))))) THEN
  SUBGOAL_THEN `ips_space (w:(A->complex)->bool) ip` ASSUME_TAC THENL
   [REWRITE_TAC[IPS_SPACE_EQ_SEMI_SPACE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IPS_SEMI_SPACE_SUBSPACE THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`w:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`; `w:(A->complex)->bool`]
    IPS_ORTHONORMAL_SEQ) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC IPS_COMPACT_OP_NO_ORTHONORMAL_EIGENVECTORS THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`; `c:complex`; `e:num->A->complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN CONJ_TAC THENL
   [UNDISCH_TAC `(w:(A->complex)->bool) SUBSET s` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "weig" (MP_TAC o SPEC `(e:num->A->complex) n`) THEN
    ASM_REWRITE_TAC[]]);;

let IPS_COMPACT_OP_EIGENSPACE_FINITE_DIMENSIONAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) t mu.
   ips_semi_space s ip /\ ips_compact_op s ip t /\
   (!x. x IN s /\ ip x x = Cx(&0) ==> t x = (\a. Cx(&0))) /\
   ~(mu = Cx(&0))
   ==> ips_finite_dimensional (ips_eigenspace s t mu)`,
  MAP_EVERY X_GEN_TAC
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`; `c:complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "kill") ASSUME_TAC))) THEN
  SUBGOAL_THEN `ips_linear s (t:(A->complex)->(A->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDHSC_COMPACT_LINEAR THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
    `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`; `c:complex`]
    IPS_SEMI_EIGENSPACE_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC IPS_COMPACT_OP_SCALAR_FINITE_DIMENSIONAL THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `t:(A->complex)->(A->complex)`; `c:complex`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `x:A->complex` THEN STRIP_TAC THEN
  REMOVE_THEN "kill" (MP_TAC o SPEC `x:A->complex`) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; COMPLEX_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* Commuting families of compact operators closed under adjoints, each       *)
(* mapping the vectors of norm 0 to the zero function: the joint             *)
(* eigenspaces for characters other than 0 are finite dimensional, and a     *)
(* vector x orthogonal to the joint eigenvectors with such characters is     *)
(* mapped to vectors of norm 0. For the latter let m be the space of the     *)
(* vectors orthogonal to these joint eigenvectors and ta = t0' o t0 for t0   *)
(* in the family with adjoint t0'; an eigenspace of ta in m for c, not 0,    *)
(* is definite, has no orthonormal sequence and is invariant, so it would    *)
(* contain a joint eigenvector with a character other than 0 unless it is    *)
(* 0; hence ta x has norm 0 by the spectral theorem for ta on m. (The        *)
(* hypothesis ips_complete s ip of the second theorem is not used.)          *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_hs_compact_saved_interface;;
type_invention_error := cbd_hs_compact_saved_tie;;
