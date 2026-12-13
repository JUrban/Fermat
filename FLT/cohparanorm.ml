(* ========================================================================= *)
(* The parabolic normal form: an element of SL2(Z) of trace squared 4 is e d *)
(* T^h d^-1 with e = +-1 and d in SL2(Z), and the matrix algebra and number  *)
(* theory of the two boundary congruence theorems (FLT/cohparaeis.ml):       *)
(* the unipotent matrices cohcarrier_unip_mat of the column (p,q), their     *)
(* powers, conjugates and cohcarrier_conj_upper images, and the conjugations *)
(* of columns. The file needs FLT/cohparabolic.ml and                        *)
(* FLT/cohcarrier_base.ml.                                                   *)
(*                                                                           *)
(*   SL2_T_ZPOW, INT_PRIMITIVE_KERNEL_2 and                                  *)
(*   SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR: the normal form.         *)
(*                                                                           *)
(*   cohcarrier_unip_mat, COHCARRIER_CONJ_T_ZPOW_UNIP_MAT,                   *)
(*   COHCARRIER_SIGN_UNIP_MAT_POW_CONJ_UPPER and                             *)
(*   COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_LEFT/EXP: unipotent matrices.       *)
(*                                                                           *)
(*   COHCARRIER_EXISTS_GAMMA1_COL_DIVIDES,                                   *)
(*   COHCARRIER_GAMMA_H_COL_CONJ_OF_CONG and                                 *)
(*   COHCARRIER_GAMMA0_COL_CONJ_OF_SQ_CONG: moving columns.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 29 theorems of this file are kept.  *)

needs "FLT/cohparabolic.ml";;
needs "FLT/cohcarrier_base.ml";;

(* ------------------------------------------------------------------------- *)
(* The normal form. The powers of T = [1, 1; 0, 1] are [1, h; 0, 1]          *)
(* (SL2_T_POW, SL2_T_ZPOW). INT_PRIMITIVE_KERNEL_2: a 2 x 2 integer matrix   *)
(* [a, b; c, -a] of determinant 0 has a primitive kernel vector (p, q),      *)
(* coprime(p,q) (divide (b, -a) by gcd(a,b)). For g = [a, b; c, d] of        *)
(* determinant 1 and trace 2, (a - 1)^2 + b c = 0, so g - 1 kills a          *)
(* primitive (p, q); completing it by Bezout to [p, r; q, s] in SL2(Z) gives *)
(* g = [p, r; q, s] [1, h; 0, 1] [p, r; q, s]^-1 (SL2_TRACE_TWO_CONJ_T). A   *)
(* trace of square 4 is 2 or -2, and for -2 the same applies to -g, with e = *)
(* -1 (SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR).                       *)
(* ------------------------------------------------------------------------- *)

let SL2_T_POW = prove
 (`!n. group_pow (special_linear_group integer_ring) sl2_t n =
       ring_mat2 (&1) (&n) (&0) (&1)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; SPECIAL_LINEAR_GROUP_INTEGER_MAT2; sl2_t;
                  RING_MAT2_EQ; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

let SL2_T_ZPOW = prove
 (`!h. group_zpow (special_linear_group integer_ring) sl2_t h =
       ring_mat2 (&1) h (&0) (&1)`,
  GEN_TAC THEN REWRITE_TAC[group_zpow; SL2_T_POW] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= --h:int` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  SUBGOAL_THEN `&1 * &1 - --h * &0:int = &1` ASSUME_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let INT_PRIMITIVE_KERNEL_2 = prove
 (`!a b c:int.
        a * a + b * c = &0
        ==> ?p q. coprime(p,q) /\ a * p + b * q = &0 /\ c * p - a * q = &0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:int = &0 /\ b:int = &0` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `&1:int`] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`] INT_GCD_COPRIME_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `b':int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(gcd(a:int,b) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_GCD_EQ_0]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b':int`; `--a':int`] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `coprime(a':int,b')` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`a * a + b * c:int = &0`; `a:int = a' * gcd(a,b)`;
    `b:int = b' * gcd(a,b)`; `~(gcd(a:int,b) = &0)`] THEN
  SPEC_TAC(`gcd(a:int,b)`,`g:int`) THEN CONV_TAC INT_RING);;

let SL2_TRACE_TWO_CONJ_T = prove
 (`!a b c d:int.
        a * d - b * c = &1 /\ a + d = &2
        ==> ?p q r s h.
              p * s - r * q = &1 /\
              ring_mat2 a b c d =
              group_mul (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring)
                 (ring_mat2 p r q s) (ring_mat2 (&1) h (&0) (&1)))
               (group_inv (special_linear_group integer_ring)
                 (ring_mat2 p r q s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a - &1:int`; `b:int`; `c:int`] INT_PRIMITIVE_KERNEL_2) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `a + d:int = &2` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?r s:int. p * s - r * q = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p:int,q)` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`;
    `s * (a * r + b * s) - r * (c * r + d * s):int`] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`a * d - b * c:int = &1`; `a + d:int = &2`;
    `(a - &1) * p + b * q:int = &0`; `c * p - (a - &1) * q:int = &0`;
    `p * s - r * q:int = &1`] THEN
  CONV_TAC INT_RING);;

let SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR = prove
 (`!g:int^2^2.
        g IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_trace integer_ring g pow 2 = &4
        ==> ?e d h.
              (e = group_id(special_linear_group integer_ring) \/
               e = ring_mat2 (-- &1) (&0) (&0) (-- &1)) /\
              d IN group_carrier(special_linear_group integer_ring) /\
              g = group_mul (special_linear_group integer_ring) e
                   (group_mul (special_linear_group integer_ring)
                     (group_mul (special_linear_group integer_ring) d
                       (group_zpow (special_linear_group integer_ring)
                          sl2_t h))
                     (group_inv (special_linear_group integer_ring) d))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MATRIX_TRACE_INTEGER_MAT2; SL2_T_ZPOW] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a + d:int = &2 \/ a + d = -- &2` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_RING
     `!x:int. x pow 2 = &4 ==> x = &2 \/ x = -- &2`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`]
      SL2_TRACE_TWO_CONJ_T) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
      (X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int` (X_CHOOSE_THEN `h:int`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(special_linear_group integer_ring):int^2^2`;
      `ring_mat2 p r q s:int^2^2`; `h:int`] THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN
      REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC GROUP_INV THEN
      REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
      FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(SPECL [`--a:int`; `--b:int`; `--c:int`; `--d:int`]
      SL2_TRACE_TWO_CONJ_T) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
      (X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int` (X_CHOOSE_THEN `h:int`
        (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`;
      `ring_mat2 p r q s:int^2^2`; `h:int`] THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Unipotent matrices. cohcarrier_unip_mat p q m is [1 - m p q, m p^2; -m    *)
(* q^2, 1 + m p q], the identity plus m v (J v)^T for v = (p, q); it lies in *)
(* SL2(Z), d T^m d^-1 is cohcarrier_unip_mat (d$1$1) (d$2$1) m               *)
(* (COHCARRIER_CONJ_T_ZPOW_UNIP_MAT), the exponents add                      *)
(* (COHCARRIER_UNIP_MAT_MUL, COHCARRIER_UNIP_MAT_POW), and conjugation by g  *)
(* moves the column to g v (COHCARRIER_UNIP_MAT_CONJ).                       *)
(* With the scalar sign s = +-1 in front (ring_mat2 s 0 0 s) the same hold   *)
(* with s^n (COHCARRIER_SIGN_UNIP_MAT_POW, COHCARRIER_SIGN_UNIP_MAT_CONJ,    *)
(* COHCARRIER_SIGN_UNIP_MAT_INV_CONJ_GEN); such a matrix is in Gamma^0(l)    *)
(* exactly when l divides m p^2 (COHCARRIER_SIGN_UNIP_MAT_GAMMA0_UPPER), and *)
(* cohcarrier_conj_upper l divides p by l and multiplies m by l when l       *)
(* divides p, or multiplies q by l and divides m by l when l divides m       *)
(* (COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_LEFT/EXP).                           *)
(* COHCARRIER_SIGN_UNIP_MAT_POW_CONJ_UPPER: for coprime p, q with l dividing *)
(* p and y in SL2(Z) with l not dividing y$1$2, y^-1 u^n y is the signed     *)
(* unipotent matrix of the column y^-1 (p, q), whose first entry l does not  *)
(* divide, and it lies in Gamma^0(l) exactly when l divides h n.             *)
(* SL2_NEG_ONE_CONJ: -1 is central.                                          *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_unip_mat = new_definition
 `cohcarrier_unip_mat (p:int) (q:int) (m:int) =
        ring_mat2 (&1 - m * p * q) (m * p * p) (--(m * q * q))
                  (&1 + m * p * q)`;;

let COHCARRIER_CONJ_T_ZPOW_UNIP_MAT = prove
 (`!d:int^2^2 m.
        d IN group_carrier(special_linear_group integer_ring)
        ==> group_mul (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) d
               (group_zpow (special_linear_group integer_ring) sl2_t m))
             (group_inv (special_linear_group integer_ring) d) =
            cohcarrier_unip_mat (d$1$1) (d$2$1) m`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_COMPONENT; SL2_T_ZPOW; cohcarrier_unip_mat] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING);;

let SL2_INTEGER_DET = prove
 (`!g:int^2^2.
        g IN group_carrier(special_linear_group integer_ring) <=>
        g$1$1 * g$2$2 - g$1$2 * g$2$1 = &1`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let COHCARRIER_SIGN_UNIP_MAT = prove
 (`!s p q m.
        group_mul (special_linear_group integer_ring)
         (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m) =
        ring_mat2 (s * (&1 - m * p * q)) (s * (m * p * p))
                  (s * --(m * q * q)) (s * (&1 + m * p * q))`,
  REWRITE_TAC[cohcarrier_unip_mat; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

let COHCARRIER_SIGN_UNIP_MAT_POW = prove
 (`!s p q m n.
        group_pow (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring)
           (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m)) n =
        group_mul (special_linear_group integer_ring)
         (ring_mat2 (s pow n) (&0) (&0) (s pow n))
         (cohcarrier_unip_mat p q (m * &n))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; COHCARRIER_SIGN_UNIP_MAT] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ; INT_POW;
              GSYM INT_OF_NUM_SUC] THEN
  CONV_TAC INT_RING);;

let COHCARRIER_SIGN_UNIP_MAT_CONJ = prove
 (`!g:int^2^2 s p q m.
        g IN group_carrier(special_linear_group integer_ring)
        ==> group_mul (special_linear_group integer_ring) g
             (group_mul (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring)
                 (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m))
               (group_inv (special_linear_group integer_ring) g)) =
            group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s)
             (cohcarrier_unip_mat (g$1$1 * p + g$1$2 * q)
                                  (g$2$1 * p + g$2$2 * q) m)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_COMPONENT; COHCARRIER_SIGN_UNIP_MAT] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING);;

let COHCARRIER_SIGN_UNIP_MAT_INV_CONJ = prove
 (`!a b c d s p q m.
        a * d - b * c = &1
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring)
                (ring_mat2 a b c d))
             (group_mul (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring)
                 (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m))
               (ring_mat2 a b c d)) =
            group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s)
             (cohcarrier_unip_mat (d * p - b * q) (a * q - c * p) m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
               RING_MAT2_EQ] THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING);;

let COHCARRIER_SIGN_UNIP_MAT_INV_CONJ_GEN = prove
 (`!g:int^2^2 s p q m.
        g IN group_carrier(special_linear_group integer_ring)
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring) g)
             (group_mul (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring)
                 (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m))
               g) =
            group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s)
             (cohcarrier_unip_mat (g$2$2 * p - g$1$2 * q)
                                  (g$1$1 * q - g$2$1 * p) m)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT_INV_CONJ]);;

let COHCARRIER_SIGN_UNIP_MAT_GAMMA0_UPPER = prove
 (`!l s p q m.
        (s = &1 \/ s = -- &1)
        ==> (group_mul (special_linear_group integer_ring)
              (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m) IN
             cohcarrier_gamma0_upper l <=>
             &l divides (m * p * p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[COHCARRIER_SIGN_UNIP_MAT; IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_MUL_LID; INT_MUL_LNEG; INT_DIVIDES_RNEG] THEN
  REWRITE_TAC[TAUT `(p /\ q <=> q) <=> q ==> p`] THEN
  DISCH_TAC THEN CONV_TAC INT_RING);;

let COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_LEFT = prove
 (`!l s p q m.
        ~(l = 0) /\ &l divides p
        ==> cohcarrier_conj_upper l
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m)) =
            group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s)
             (cohcarrier_unip_mat (p div &l) q (m * &l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p':int`
    SUBST1_TAC)) THEN
  SUBGOAL_THEN `~(&l:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN
  REWRITE_TAC[COHCARRIER_SIGN_UNIP_MAT; COHCARRIER_CONJ_UPPER_MAT2;
              RING_MAT2_EQ] THEN
  SUBGOAL_THEN
   `s * m * (&l * p') * (&l * p') = (s * m * p' * &l * p') * &l:int`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN CONV_TAC INT_RING);;

let COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_EXP = prove
 (`!l s p q m.
        ~(l = 0) /\ &l divides m
        ==> cohcarrier_conj_upper l
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q m)) =
            group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s)
             (cohcarrier_unip_mat p (&l * q) (m div &l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m':int`
    SUBST1_TAC)) THEN
  SUBGOAL_THEN `~(&l:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN
  REWRITE_TAC[COHCARRIER_SIGN_UNIP_MAT; COHCARRIER_CONJ_UPPER_MAT2;
              RING_MAT2_EQ] THEN
  SUBGOAL_THEN
   `s * (&l * m') * p * p = (s * m' * p * p) * &l:int`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN CONV_TAC INT_RING);;

let COHCARRIER_SIGN_UNIP_MAT_POW_CONJ_UPPER = prove
 (`!l s p q h y n.
        prime l /\ (s = &1 \/ s = -- &1) /\ coprime(p,q) /\ &l divides p /\
        y IN group_carrier(special_linear_group integer_ring) /\
        ~(&l divides y$1$2)
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring) y)
             (group_mul (special_linear_group integer_ring)
               (group_pow (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring)
                   (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) n)
               y) =
            group_mul (special_linear_group integer_ring)
             (ring_mat2 (s pow n) (&0) (&0) (s pow n))
             (cohcarrier_unip_mat (y$2$2 * p - y$1$2 * q)
                                  (y$1$1 * q - y$2$1 * p) (h * &n)) /\
            ~(&l divides (y$2$2 * p - y$1$2 * q)) /\
            coprime(y$2$2 * p - y$1$2 * q,y$1$1 * q - y$2$1 * p) /\
            (group_mul (special_linear_group integer_ring)
              (group_inv (special_linear_group integer_ring) y)
              (group_mul (special_linear_group integer_ring)
                (group_pow (special_linear_group integer_ring)
                  (group_mul (special_linear_group integer_ring)
                    (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) n)
                y) IN cohcarrier_gamma0_upper l <=>
             &l divides (h * &n))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `n:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT_POW;
               COHCARRIER_SIGN_UNIP_MAT_INV_CONJ] THEN
  SUBGOAL_THEN `(s:int) pow n = &1 \/ s pow n = -- &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
      is_disj(concl th))) THEN
    REWRITE_TAC[INT_POW_ONE; INT_POW_NEG] THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT_GAMMA0_UPPER] THEN
  SUBGOAL_THEN `int_prime(&l)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&l:int) divides (d * p - b * q))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&l:int) divides (b * q)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(&l:int) divides (d * p - b * q)`; `(&l:int) divides p`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(&l:int) divides &1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(p:int,q)`; `(&l:int) divides p`; `(&l:int) divides q`] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(p:int,q)`; `a * d - b * c:int = &1`] THEN
    CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ]]);;

let SL2_NEG_ONE_CONJ = prove
 (`!y:int^2^2.
        y IN group_carrier(special_linear_group integer_ring)
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring) y)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (-- &1) (&0) (&0) (-- &1)) y) =
            ring_mat2 (-- &1) (&0) (&0) (-- &1)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Moving columns. The conjugating matrices are written down directly. For   *)
(* coprime l P and Q, a matrix [l - t Q, t P; e k Q, 1 - e k P] sends (P, Q) *)
(* to (l P, Q), and it has determinant 1 when l e k P + t Q = l - 1, which   *)
(* is solvable when gcd(e, Q) divides l - 1 (INT_COL_CONJ_LEFT_EXISTS);      *)
(* likewise [1 - t Q, t P; e k Q, l - e k P] sends (P, Q) to (P, l Q)        *)
(* (INT_COL_CONJ_RIGHT_EXISTS). For l = 1 mod N take e = N: the matrices     *)
(* have lower left entry divisible by N and lower right entry 1 mod N, so    *)
(* they lie in Gamma_H(N) for every H (COHCARRIER_GAMMA_H_OF_CONG_ONE,       *)
(* COHCARRIER_GAMMA_H_COL_CONJ_OF_CONG). For l = 1 mod t whenever t^2        *)
(* divides N take e = N / gcd(Q, N): then N divides e Q, and gcd(e, Q)^2     *)
(* divides N, so the matrices lie in Gamma_0(N)                              *)
(* (COHCARRIER_GAMMA0_COL_CONJ_OF_SQ_CONG).                                  *)
(* COHCARRIER_EXISTS_GAMMA1_COL_DIVIDES: for l prime not dividing N and      *)
(* coprime p, q there is [a, b; c, d] of determinant 1 with N | c, d = 1 mod *)
(* N and l | a p + b q ([1, k; 0, 1] when l does not divide q, [1 + k N, k;  *)
(* N, 1] when it does).                                                      *)
(* ------------------------------------------------------------------------- *)

let INT_COL_CONJ_LEFT_EXISTS = prove
 (`!e l P Q:int.
        coprime(l * P,Q) /\ gcd(e,Q) divides (l - &1)
        ==> ?k t. (l - t * Q) * (&1 - e * k * P) - (t * P) * (e * k * Q) =
                  &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a b:int. a * (l * P) + b * Q = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(l * P:int,Q)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y:int. x * e + y * Q = l - &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `gcd(e:int,Q) divides (l - &1)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x * a:int`; `x * e * b + y:int`] THEN
  MAP_EVERY UNDISCH_TAC
   [`a * (l * P) + b * Q:int = &1`; `x * e + y * Q:int = l - &1`] THEN
  CONV_TAC INT_RING);;

let INT_COL_CONJ_RIGHT_EXISTS = prove
 (`!e l P Q:int.
        coprime(P,l * Q) /\ gcd(e,l * Q) divides (l - &1)
        ==> ?k t. (&1 - t * Q) * (l - e * k * P) - (t * P) * (e * k * Q) =
                  &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a b:int. a * P + b * (l * Q) = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(P:int,l * Q)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y:int. x * e + y * (l * Q) = l - &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `gcd(e:int,l * Q) divides (l - &1)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x * a:int`; `x * e * b + y:int`] THEN
  MAP_EVERY UNDISCH_TAC
   [`a * P + b * (l * Q):int = &1`; `x * e + y * (l * Q):int = l - &1`] THEN
  CONV_TAC INT_RING);;

let COHCARRIER_GAMMA_H_OF_CONG_ONE = prove
 (`!N (H:int->bool) a b c d.
        H subgroup_of unit_group(integer_mod_ring N) /\
        a * d - b * c = &1 /\ &N divides c /\ (d == &1) (mod &N)
        ==> ring_mat2 a b c d IN cohcarrier_gamma_h N H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d rem &N = &1 rem &N` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[INT_REM_EQ];
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_ONE_REM_IN]]);;

let COHCARRIER_EXISTS_GAMMA1_COL_DIVIDES = prove
 (`!N l p q.
        prime l /\ ~(l divides N) /\ coprime(p,q)
        ==> ?a b c d. a * d - b * c = &1 /\ &N divides c /\
                      (d == &1) (mod &N) /\ &l divides (a * p + b * q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&l)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&l:int) divides &N)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
  ASM_CASES_TAC `(&l:int) divides q` THENL
   [SUBGOAL_THEN `coprime(&l:int,&N * p + q)` MP_TAC THENL
     [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ] THEN
      SUBGOAL_THEN `~((&l:int) divides p)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(&l:int) divides &1` MP_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`coprime(p:int,q)`; `(&l:int) divides p`;
            `(&l:int) divides q`] THEN
          CONV_TAC INTEGER_RULE;
          REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(&l:int) divides (&N * p)` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(&l:int) divides (&N * p + q)`; `(&l:int) divides q`] THEN
        CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ]];
      DISCH_THEN(MP_TAC o SPEC `p:int` o MATCH_MP (INTEGER_RULE
       `!l x:int. coprime(l,x) ==> !p. ?k. l divides (p + k * x)`)) THEN
      DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
      MAP_EVERY EXISTS_TAC
       [`&1 + k * &N:int`; `k:int`; `&N:int`; `&1:int`] THEN
      REPEAT CONJ_TAC THENL
       [INT_ARITH_TAC;
        CONV_TAC INTEGER_RULE;
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `(&l:int) divides (p + k * (&N * p + q))` THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN INT_ARITH_TAC]];
    SUBGOAL_THEN `coprime(&l:int,q)` MP_TAC THENL
     [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `p:int` o MATCH_MP (INTEGER_RULE
     `!l x:int. coprime(l,x) ==> !p. ?k. l divides (p + k * x)`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `k:int`; `&0:int`; `&1:int`] THEN
    REPEAT CONJ_TAC THENL
     [INT_ARITH_TAC;
      CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(&l:int) divides (p + k * q)` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN INT_ARITH_TAC]]);;

let COHCARRIER_GAMMA_H_COL_CONJ_OF_CONG = prove
 (`!N (H:int->bool) l.
        H subgroup_of unit_group(integer_mod_ring N) /\ (l == 1) (mod N)
        ==> (!P Q. coprime(&l * P,Q)
                   ==> ?g. g IN cohcarrier_gamma_h N H /\
                           g$1$1 * P + g$1$2 * Q = &l * P /\
                           g$2$1 * P + g$2$2 * Q = Q) /\
            (!P Q. coprime(P,&l * Q)
                   ==> ?g. g IN cohcarrier_gamma_h N H /\
                           g$1$1 * P + g$1$2 * Q = P /\
                           g$2$1 * P + g$2$2 * Q = &l * Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&N:int) divides (&l - &1)` ASSUME_TAC THENL
   [UNDISCH_TAC `(l == 1) (mod N)` THEN
    REWRITE_TAC[num_congruent] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`P:int`; `Q:int`] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`&N:int`; `&l:int`; `P:int`; `Q:int`]
      INT_COL_CONJ_LEFT_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(&N:int) divides (&l - &1)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_TAC `t:int`)) THEN
    EXISTS_TAC `ring_mat2 (&l - t * Q) (t * P) (&N * k * Q)
                          (&1 - &N * k * P):int^2^2` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_GAMMA_H_OF_CONG_ONE THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INT_RING;
      CONV_TAC INT_RING];
    MP_TAC(SPECL [`&N:int`; `&l:int`; `P:int`; `Q:int`]
      INT_COL_CONJ_RIGHT_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(&N:int) divides (&l - &1)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_TAC `t:int`)) THEN
    EXISTS_TAC `ring_mat2 (&1 - t * Q) (t * P) (&N * k * Q)
                          (&l - &N * k * P):int^2^2` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_GAMMA_H_OF_CONG_ONE THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(&N:int) divides (&l - &1)` THEN
      CONV_TAC INTEGER_RULE;
      CONV_TAC INT_RING;
      CONV_TAC INT_RING]]);;

let COHCARRIER_GAMMA0_COL_CONJ_OF_SQ_CONG = prove
 (`!N l.
        prime l /\ ~(l divides N) /\
        (!t. (t * t) divides N ==> (l == 1) (mod t))
        ==> (!P Q. coprime(&l * P,Q)
                   ==> ?g. g IN congruence_subgroup_0 N /\
                           g$1$1 * P + g$1$2 * Q = &l * P /\
                           g$2$1 * P + g$2$2 * Q = Q) /\
            (!P Q. coprime(P,&l * Q)
                   ==> ?g. g IN congruence_subgroup_0 N /\
                           g$1$1 * P + g$1$2 * Q = P /\
                           g$2$1 * P + g$2$2 * Q = &l * Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(&l:int,&N)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:int. ?e. (&N:int) divides (e * Q) /\ gcd(e,Q) divides (&l - &1) /\
                coprime(e,&l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:int` THEN
    EXISTS_TAC `&N div gcd(Q,&N):int` THEN
    SUBGOAL_THEN `gcd(Q,&N) * &N div gcd(Q,&N) = &N:int` MP_TAC THENL
     [REWRITE_TAC[INT_MUL_DIV_EQ] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    SPEC_TAC(`&N div gcd(Q,&N):int`,`e:int`) THEN
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `gcd(Q,&N) * e:int = &N` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC;
      MAP_EVERY UNDISCH_TAC
       [`gcd(Q,&N) * e:int = &N`; `coprime(&l:int,&N)`] THEN
      CONV_TAC INTEGER_RULE] THEN
    SUBGOAL_THEN `(gcd(e,Q) * gcd(e,Q)) divides (&N:int)` MP_TAC THENL
     [UNDISCH_TAC `gcd(Q,&N) * e:int = &N` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`e:int`; `Q:int`] INT_GCD_POS) THEN
    SPEC_TAC(`gcd(e:int,Q)`,`g:int`) THEN
    REWRITE_TAC[GSYM INT_FORALL_POS] THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_divides] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN
    ASM_REWRITE_TAC[num_congruent] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`P:int`; `Q:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC o SPEC `Q:int`) THENL
   [MP_TAC(SPECL [`e:int`; `&l:int`; `P:int`; `Q:int`]
      INT_COL_CONJ_LEFT_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_TAC `t:int`)) THEN
    EXISTS_TAC `ring_mat2 (&l - t * Q) (t * P) (e * k * Q)
                          (&1 - e * k * P):int^2^2` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(&N:int) divides (e * Q)` THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INT_RING;
      CONV_TAC INT_RING];
    MP_TAC(SPECL [`e:int`; `&l:int`; `P:int`; `Q:int`]
      INT_COL_CONJ_RIGHT_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`coprime(e:int,&l)`; `gcd(e:int,Q) divides (&l - &1)`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_TAC `t:int`)) THEN
    EXISTS_TAC `ring_mat2 (&1 - t * Q) (t * P) (e * k * Q)
                          (&l - e * k * P):int^2^2` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(&N:int) divides (e * Q)` THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INT_RING;
      CONV_TAC INT_RING]]);;
