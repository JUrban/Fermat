(* ========================================================================= *)
(* p-adic cyclotomic facts for the Kummer converse. Let p be a prime, c an   *)
(* algebraically closed field that is algebraic over Q_p through h, and g a  *)
(* nonarchimedean absolute value on c whose unit ball is the integral        *)
(* closure of Z_p and which is normalized on Q_p as in                       *)
(* PADIC_LEVEL_NORMALIZED_VALUES; by the uniqueness clause of                *)
(* PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE it is unique. Write Q_p(X) for   *)
(* subfield_generated c (IMAGE h (ring_carrier Q_p) UNION X) and mu_n for    *)
(* the n-th roots of unity in c. Intermediate fields are subfields of c that *)
(* contain h(Q_p), and t^p is group_pow in the Galois group.                 *)
(*                                                                           *)
(* PADIC_UNRAMIFIED_ROOTS_OF_UNITY_LEVEL (for n nonzero, L =                 *)
(* Q_p(mu_(p^n - 1)) is finite and Galois over Q_p of degree n, g(L - {0})   *)
(* is in p^Z, and every x in L with g(x) = 1 has a (p^n - 1)-th root of      *)
(* unity z with g(x - z) < 1).                                               *)
(*                                                                           *)
(* PADIC_INERTIA_UNIT_SQUARE_ROOT_FIXED (p odd, s^2 = h d with g(h d) = 1, t *)
(* in the inertia group: t s = s).                                           *)
(*                                                                           *)
(* PADIC_CYCLOTOMIC_TOWER_DEGREE ([Q_p(mu_(p^n)):Q_p] = (p - 1) p^(n-1) for  *)
(* n nonzero) and GALOIS_GROUP_ROOTS_OF_UNITY_POW_LEVEL (if t fixes          *)
(* mu_(p^(m+2)) but not mu_(p^(m+3)), then t^p fixes mu_(p^(m+3)) but not    *)
(* mu_(p^(m+4)); for any base field, c algebraically closed of               *)
(* characteristic 0).                                                        *)
(*                                                                           *)
(* PADIC_CYCLOTOMIC_COMPOSITUM_DEGREE (for a subfield s of c, finite over    *)
(* Q_p, with g(s - {0}) in p^Z: [Q_p(s UNION mu_(p^n)):Q_p] = [Q_p(s):Q_p]   *)
(* (p - 1) p^(n-1)).                                                         *)
(*                                                                           *)
(* PADIC_UNRAMIFIED_PRIME_CYCLOTOMIC_VALUES (for nonzero w in Q_p of the     *)
(* roots of unity of order prime to p and of mu_p, g(w)^(p-1) is in p^Z).    *)
(*                                                                           *)
(* The file adds no constants and no hypotheses.                             *)
(*                                                                           *)
(* Routes. G1 (NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_SUB_1):              *)
(* g(1 - z)^phi(p^n) = g(p) for z of order p^n, the proof of the n = 1 case  *)
(* NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1 with                             *)
(* RING_ASSOCIATES_PRIME_POWER_ORDER. G2                                     *)
(* (EXTENSION_DEGREE_ROOT_OF_UNITY_LE_PHI): [s(z):s] <= phi m for z of order *)
(* m, by the cyclotomic polynomial. G3                                       *)
(* (NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_DEGREE): if g(s - {0}) is in    *)
(* p^Z and g(p) = 1/p, then [s(z):s] = phi(p^n) for z of order p^n:          *)
(* NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_POW puts some g(1 - z)^e   *)
(* with 1 <= e <= [s(z):s] in p^Z, and by G1 phi(p^n) divides e.             *)
(* PADIC_CYCLOTOMIC_COMPOSITUM_DEGREE is G3 with the tower law               *)
(* (EXTENSION_DEGREE_TOWER_LAW), where z of order p^n comes from             *)
(* ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY and Q_p(s UNION        *)
(* mu_(p^n)) = s(z) from ROOTS_OF_UNITY_SUBFIELD_GENERATED and               *)
(* SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC; PADIC_CYCLOTOMIC_TOWER_DEGREE is     *)
(* PADIC_CYCLOTOMIC_COMPOSITUM_DEGREE at s = h(Q_p).                         *)
(*                                                                           *)
(* GALOIS_GROUP_ROOTS_OF_UNITY_POW_LEVEL: t acts on mu_(p^(m+4)) as x |->    *)
(* x^a (CYCLOTOMIC_CHARACTER), so t fixes mu_(p^k) exactly when a == 1 mod   *)
(* p^k, and t^p acts as x |-> x^(a^p); CONG_1_PRIME_POWER_POW_STEP (if a ==  *)
(* 1 mod p^k but not mod p^(k+1), with k >= 2, then the same holds for a^p   *)
(* one level up;                                                             *)
(* COPRIME_1_PLUS_POWER_STEP for p odd, p = 2 directly) gives the step.      *)
(* PADIC_INERTIA_UNIT_SQUARE_ROOT_FIXED: w = t(s)/s has w^2 = 1 and g(w - 1) *)
(* = g(t s - s) < 1, so w = 1 by the residue injectivity of the roots of     *)
(* unity of order prime to p (PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE  *)
(* in the maximal ideal g < 1 of NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL).    *)
(*                                                                           *)
(* PADIC_UNRAMIFIED_PRIME_CYCLOTOMIC_VALUES: w lies in a finite level L =    *)
(* K0(z), with K0 = Q_p(mu_N) for some N prime to p                          *)
(* (IN_SUBFIELD_GENERATED_FINITARY and an induction over the finitely many   *)
(* generators) and z of order p. Then g(K0 - {0}) is in p^Z                  *)
(* (PADIC_LEVEL_NORMALIZED_VALUES) and [L:K0] <= p - 1                       *)
(* (EXTENSION_DEGREE_PRIME_ROOT_OF_UNITY_LE). Among the p nonzero elements   *)
(* (1 - z)^i, i < p - 1, and w of L, two have values in the same coset of    *)
(* g(K0 - {0}) (NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_VALUES, a     *)
(* multi-element form of FINITE_EXTENSION_POW). As g(1 - z)^(p-1) = 1/p      *)
(* (NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1), the values of the (1 - z)^i   *)
(* lie in distinct cosets, so g(w) = g(1 - z)^i p^k and g(w)^(p-1) =         *)
(* p^(k(p-1) - i).                                                           *)
(*                                                                           *)
(* PADIC_UNRAMIFIED_ROOTS_OF_UNITY_LEVEL: L is finite and Galois by          *)
(* ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0, of degree n by                     *)
(* PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_MUL with the residue field of size  *)
(* p of PADIC_NUMBER_FIELD_RESIDUE_FIELD, and g(L - {0}) is in p^Z by        *)
(* PADIC_LEVEL_NORMALIZED_VALUES. For x in L with g(x) = 1,                  *)
(* PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY gives a root of unity z of  *)
(* order m prime to p with g(x - z) < 1. The residue field of L has p^n      *)
(* elements (PADIC_ROOTS_OF_UNITY_UNRAMIFIED, with the unique maximal ideal  *)
(* of the DVR of Q_p), so the Frobenius f over L of                          *)
(* PADIC_ROOTS_OF_UNITY_FROBENIUS_AUTOMORPHISM, an automorphism of L(mu_m),  *)
(* fixes x and maps z to z^(p^n). As g is f-invariant on that finite level   *)
(* (PADIC_FINITE_EXTENSION_AUTOMORPHISM_ABSOLUTE_VALUE, by the uniqueness    *)
(* clause of PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE), g(z^(p^n) - z) < 1,  *)
(* and z^(p^n) = z by the residue injectivity.                               *)
(*                                                                           *)
(* Needs: FLT/localfield_twistkummer.ml and FLT/localfield_brauerinv.ml.     *)
(* The file cites PADIC_LEVEL_NORMALIZED_VALUES,                             *)
(* NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1 and                              *)
(* PADIC_NUMBER_FIELD_RESIDUE_FIELD of FLT/localfield_twistkummer.ml,        *)
(* PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_MUL of                              *)
(* FLT/localfield_brauerinv.ml, and work-file theorems in their closures     *)
(* (localfield_kummer, localfield_cyclo, localfield_qbarp, localfield_l2g,   *)
(* localfield_absval, localfield.ml, cyclochar).                             *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 11 theorems of this file are kept.   *)

needs "FLT/localfield_twistkummer.ml";;
needs "FLT/localfield_brauerinv.ml";;

(* ------------------------------------------------------------------------- *)
(* Absolute values at roots of unity of prime-power order, and degrees. G1:  *)
(* g(1 - z)^phi(p^n) = g(p) for z of order p^n                               *)
(* (NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_SUB_1). G2: [s(z):s] <= phi m   *)
(* for z of order m (EXTENSION_DEGREE_ROOT_OF_UNITY_LE_PHI). G3: equality    *)
(* [s(z):s] = phi(p^n) when g(s - {0}) is in p^Z and g(p) = 1/p              *)
(* (NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_DEGREE).                        *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_SUB_1 = prove
 (`!(c:C ring) g p n z.
        field c /\ nonarchimedean_absolute_value c g /\ prime p /\
        ~(n = 0) /\ z IN ring_carrier c /\ ring_order c z = p EXP n
        ==> g(ring_sub c (ring_1 c) z) pow phi(p EXP n) = g(ring_of_num c p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC
   `r = subring_generated c
         {x | x IN ring_carrier c /\ (g:C->real) x <= &1}` THEN
  SUBGOAL_THEN
   `ring_carrier r = {x | x IN ring_carrier c /\ (g:C->real) x <= &1}`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_SMT_TAC[NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING;
                  valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r = ring_mul (c:C ring) /\ ring_1 r = ring_1 c /\
    ring_sub r = ring_sub c /\ ring_pow r = ring_pow c /\
    ring_of_num r = ring_of_num c /\ integral_domain r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (z:C) (p EXP n) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:C->real) z pow (p EXP n) = &1` MP_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z:C`; `p EXP n`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_EQ_1] THEN ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    SUBGOAL_THEN `&0 <= (g:C->real) z` MP_TAC THENL
     [ASM_SMT_TAC[absolute_value]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `z:C`; `p:num`; `n:num`]
    RING_ASSOCIATES_PRIME_POWER_ORDER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL] THEN
    MP_TAC(ISPECL [`c:C ring`;
                   `{x | x IN ring_carrier c /\ (g:C->real) x <= &1}`;
                   `z:C`] RING_ORDER_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_associates; ring_divides; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier c /\ y IN ring_carrier c
           ==> (g:C->real)(ring_mul c x y) = g x * g y) /\
    (!x. x IN ring_carrier c ==> &0 <= (g:C->real) x)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_sub (c:C ring) (ring_1 c) z`;
                 `phi(p EXP n)`] ABSOLUTE_VALUE_POW) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `A = ring_pow c (ring_sub c (ring_1 c) z) (phi(p EXP n)):C` THEN
  ABBREV_TAC `P = ring_of_num (c:C ring) p` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b /\ b <= a ==> a = b:real`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `A:C`));
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `P:C`))] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && (lhs(concl th) = `A:C` || lhs(concl th) = `P:C`)))) THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;


let EXTENSION_DEGREE_ROOT_OF_UNITY_LE_PHI = prove
 (`!(c:C ring) s z m.
        field c /\ s subfield_of c /\ ~(m = 0) /\
        z IN ring_carrier c /\ ring_order c z = m
        ==> finite_extension
             (subfield_generated c s,subring_generated c (z INSERT s)) I /\
            extension_degree
             (subfield_generated c s,subring_generated c (z INSERT s)) I
            <= phi m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated c s,c) (I:C->C) /\
    ring_homomorphism(subfield_generated c s,c) (I:C->C) /\
    field(subfield_generated c (s:C->bool)) /\
    IMAGE (I:C->C) (ring_carrier(subfield_generated c s)) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over(subfield_generated c s,c) (I:C->C) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (s:C->bool)`; `c:C ring`;
                 `z:C`] FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (s:C->bool)`; `c:C ring`;
                 `z:C`] EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subfield_generated c (s:C->bool)`; `m:num`]
    CYCLOTOMIC_POLY_DEG) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN
  ASM_REWRITE_TAC[CYCLOTOMIC_POLY_IN_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; CYCLOTOMIC_POLY_IN_CARRIER;
                 CYCLOTOMIC_POLY_MONIC; FIELD_IMP_NONTRIVIAL_RING];
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval] THEN
    MP_TAC(ISPECL [`subfield_generated c (s:C->bool)`; `c:C ring`; `I:C->C`;
                   `m:num`] CYCLOTOMIC_POLY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_POLY_ROOT THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]]);;


let NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_DEGREE = prove
 (`!(c:C ring) g s p n z.
        field c /\ nonarchimedean_absolute_value c g /\ s subfield_of c /\
        prime p /\ ~(n = 0) /\ z IN ring_carrier c /\
        ring_order c z = p EXP n /\
        g(ring_of_num c p) = inv(&p) /\
        (!x. x IN s /\ ~(x = ring_0 c) ==> ?v. g x = &p zpow v)
        ==> finite_extension
             (subfield_generated c s,subring_generated c (z INSERT s)) I /\
            extension_degree
             (subfield_generated c s,subring_generated c (z INSERT s)) I =
            phi(p EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `s:C->bool`; `z:C`; `p EXP n`]
    EXTENSION_DEGREE_ROOT_OF_UNITY_LE_PHI) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `d = extension_degree
         (subfield_generated c s,subring_generated c (z INSERT s))
         (I:C->C)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `p:num`; `n:num`; `z:C`]
    NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "g1") THEN
  SUBGOAL_THEN
   `nonarchimedean_absolute_value (subring_generated c (z INSERT s))
                                  (g:C->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED THEN
    EXISTS_TAC `ring_carrier(c:C ring)` THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER;
                    RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c (ring_1 c) (z:C) IN
    ring_carrier(subring_generated c (z INSERT s)) /\
    ~(ring_sub c (ring_1 c) z = ring_0(subring_generated c (z INSERT s)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated c ((z:C) INSERT s)`;
                     `ring_1(subring_generated c ((z:C) INSERT s))`; `z:C`]
        RING_SUB) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_1] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT];
        REWRITE_TAC[RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED]];
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_order c (z:C) = p EXP n` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_ORDER_1] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[EXP_EQ_1] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated c (s:C->bool)`;
    `subring_generated c ((z:C) INSERT s)`; `I:C->C`; `g:C->real`; `d:num`;
    `ring_sub c (ring_1 c) (z:C)`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_POW) THEN
  ASM_SIMP_TAC[LE_REFL; I_THM; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               CONJUNCT2 SUBFIELD_GENERATED] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `a:C`; `b:C`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `a:C` th) THEN MP_TAC(SPEC `b:C` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `vb:int`) THEN DISCH_THEN(X_CHOOSE_TAC `va:int`) THEN
  SUBGOAL_THEN `&1 < (&p:real) /\ &0 < (&p:real)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c (ring_1 c) z) pow e = (&p:real) zpow (va - vb)`
  (LABEL_TAC "b6") THENL
   [ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ] THEN
    UNDISCH_TAC
     `(g:C->real)(ring_sub c (ring_1 c) z) pow e * g b = g a` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~((y:real) = &0) ==> (x:real) * y = w ==> x = w / y`) THEN
    ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&p:real) zpow ((va - vb) * &(phi(p EXP n))) = &p zpow (-- &e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_ZPOW_ZPOW; REAL_ZPOW_POW] THEN
    USE_THEN "b6" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN USE_THEN "g1" SUBST1_TAC THEN
    REWRITE_TAC[REAL_POW_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(va - vb) * &(phi(p EXP n)) = -- &e:int` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(va - vb) * &(phi(p EXP n)):int`; `-- &e:int`]
      INT_LT_TOTAL) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ZPOW_MONO_LT o
                CONJ (ASSUME `&1 < (&p:real)`)) THEN
    ASM_REWRITE_TAC[REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `phi(p EXP n) divides e` MP_TAC THENL
   [REWRITE_TAC[num_divides; int_divides] THEN EXISTS_TAC `vb - va:int` THEN
    UNDISCH_TAC `(va - vb) * &(phi(p EXP n)) = -- &e:int` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `(e:num) <= d` THEN UNDISCH_TAC `1 <= (e:num)` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cyclotomic degrees over Q_p. The degree of the compositum of a            *)
(* subfield s, finite over Q_p with values in p^Z, with mu_(p^n)             *)
(* (PADIC_CYCLOTOMIC_COMPOSITUM_DEGREE), and its case s = h(Q_p)             *)
(* (PADIC_CYCLOTOMIC_TOWER_DEGREE).                                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_CYCLOTOMIC_COMPOSITUM_DEGREE = prove
 (`!p (c:C ring) h g s n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                          (padic_integer_ring p,padic_number_field p)
                          (padic_integer_inclusion p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        s subfield_of c /\
        finite_extension(padic_number_field p,subfield_generated c s) h /\
        (!x. x IN s /\ ~(x = ring_0 c) ==> ?v. g x = &p zpow v) /\
        ~(n = 0)
        ==> finite_extension
             (padic_number_field p,
              subfield_generated c
               (s UNION {x | x IN ring_carrier c /\
                             ring_pow c x (p EXP n) = ring_1 c})) h /\
            extension_degree
             (padic_number_field p,
              subfield_generated c
               (s UNION {x | x IN ring_carrier c /\
                             ring_pow c x (p EXP n) = ring_1 c})) h =
            extension_degree(padic_number_field p,subfield_generated c s) h *
            ((p - 1) * p EXP (n - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    ring_homomorphism(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_char(c:C ring) = 0 /\ ~(p = 0) /\ ~(p EXP n = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; EXP_EQ_0;
                 PRIME_IMP_NZ] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p EXP n`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `(g:C->real)(ring_of_num c p) = inv(&p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_num c p =
      (h:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_of_num (padic_number_field p) p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `s:C->bool`; `p:num`; `n:num`;
                 `z:C`] NONARCHIMEDEAN_PRIME_POWER_ROOT_OF_UNITY_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated c s,c) (I:C->C) /\
    IMAGE (I:C->C) (ring_carrier(subfield_generated c s)) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (z:C) (p EXP n) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over(subfield_generated c s,c) (I:C->C) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN
    EXISTS_TAC `p EXP n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (s:C->bool)`; `c:C ring`;
                 `z:C`] SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (s:C->bool)`; `c:C ring`;
                 `p EXP n`; `z:C`] ROOTS_OF_UNITY_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `z:C`; `p EXP n`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) = `subfield_generated c ((z:C) INSERT s)`)) THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `I:C->C`; `padic_number_field p`;
                 `subfield_generated c (s:C->bool)`;
                 `subring_generated c ((z:C) INSERT s)`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `I:C->C`; `padic_number_field p`;
                 `subfield_generated c (s:C->bool)`;
                 `subring_generated c ((z:C) INSERT s)`]
    FINITE_EXTENSION_TRANS) THEN
  ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[PHI_PRIMEPOW_ALT] THEN REWRITE_TAC[MULT_AC]);;


let PADIC_CYCLOTOMIC_TOWER_DEGREE = prove
 (`!p (c:C ring) h n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\ ~(n = 0)
        ==> finite_extension
             (padic_number_field p,
              subfield_generated c
               (IMAGE h (ring_carrier(padic_number_field p)) UNION
                {x | x IN ring_carrier c /\
                     ring_pow c x (p EXP n) = ring_1 c})) h /\
            extension_degree
             (padic_number_field p,
              subfield_generated c
               (IMAGE h (ring_carrier(padic_number_field p)) UNION
                {x | x IN ring_carrier c /\
                     ring_pow c x (p EXP n) = ring_1 c})) h =
            (p - 1) * p EXP (n - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    ring_homomorphism(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`;
                 `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                        (ring_carrier(padic_number_field p))`; `n:num`]
    PADIC_CYCLOTOMIC_COMPOSITUM_DEGREE) THEN
  ASM_SIMP_TAC[FINITE_EXTENSION_ISOMORPHISM; EXTENSION_DEGREE_ISOMORPHISM;
               MULT_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:(num->int->bool)#(num->int->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(h:((num->int->bool)#(num->int->bool)->bool)->C)
      (ring_0(padic_number_field p)) = ring_0 c`
  (SUBST1_TAC o SYM) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(y = ring_0(padic_number_field p))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;
