(* ========================================================================= *)
(* The integrality of the modular polynomial: for n /= 0 every coefficient   *)
(* of Phi_n, the polynomial with prod_(M in hnf_prim n) (x - j(M z)) =       *)
(* Phi_n(x, j(z)), is an integer (MODULAR_POLYNOMIAL_INTEGER).               *)
(*                                                                           *)
(*   hnf_twist, hnf_galois, HNF_TWIST_HNF, HNF_TWIST_1, HNF_GALOIS_HNF,      *)
(*   HNF_GALOIS_IN_HNF_PRIM, HNF_GALOIS_INJ, HNF_GALOIS_PERMUTES,            *)
(*   JINV_ADD_NUM, JINV_TWIST_GALOIS and CPRODUCT_HNF_TWIST_GALOIS.          *)
(*                                                                           *)
(*   ZQEXP_QN_PERIODIC, MODULAR_POLYNOMIAL_COEFF_ZQEXP and                   *)
(*   MODULAR_POLYNOMIAL_INTEGER.                                             *)
(*                                                                           *)
(* Proofs. The twists [a, t b; 0, d] of the M in hnf_prim n give the members *)
(* T^(n^2) j(M_t z) of zetaqseries n. For v prime to n the Galois action b   *)
(* -> (v b) mod d permutes hnf_prim n and takes the t-th twists to the (v    *)
(* t)-th ones up to integer translations, so the coefficients of prod_M (x - *)
(* T^(n^2) j(M_t z)) are invariant under                                     *)
(* t -> v t and have integral T-expansions at t = 1. There they are          *)
(* T^(n^2 (psi(n) - k)) times the coefficients of Phi_n(x, j(z)), so         *)
(* q^(n psi(n)) times each coefficient, a function of period 1, has an       *)
(* integral q-expansion (ZQEXP_QN_PERIODIC), and                             *)
(* LEVEL_ONE_MODULAR_FUNCTION_POLY_J_INTEGRAL makes the coefficient an       *)
(* integer polynomial in j.                                                  *)
(* ========================================================================= *)

needs "FLT/mf_zetaqseries.ml";;
let mf_modpolyint_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The t-th twist hnf_twist t M = [a, t b; 0, d] and the Galois action       *)
(* hnf_galois v M = [a, (v b) rem d; 0, d] on the Hermite normal forms; for  *)
(* v prime to n, hnf_galois v permutes hnf_prim n.                           *)
(* ------------------------------------------------------------------------- *)

let hnf_twist = new_definition
 `hnf_twist t (M:mat2) =
    ring_mat2 (M$1$1) (&t * M$1$2) (M$2$1) (M$2$2)`;;

let hnf_galois = new_definition
 `hnf_galois v (M:mat2) =
    ring_mat2 (M$1$1) ((&v * M$1$2) rem M$2$2) (M$2$1) (M$2$2)`;;

let HNF_TWIST_HNF = prove
 (`!t a b d. hnf_twist t (ring_mat2 (&a) (&b) (&0) (&d)) =
             ring_mat2 (&a) (&(t * b)) (&0) (&d)`,
  REWRITE_TAC[hnf_twist; RING_MAT2_COMPONENT; INT_OF_NUM_MUL]);;

let HNF_TWIST_1 = prove
 (`!M. hnf_twist 1 M = M`,
  REWRITE_TAC[FORALL_MAT2; hnf_twist; RING_MAT2_COMPONENT;
              INT_MUL_LID]);;

let HNF_GALOIS_HNF = prove
 (`!v a b d. hnf_galois v (ring_mat2 (&a) (&b) (&0) (&d)) =
             ring_mat2 (&a) (&((v * b) MOD d)) (&0) (&d)`,
  REWRITE_TAC[hnf_galois; RING_MAT2_COMPONENT; INT_OF_NUM_MUL;
              INT_OF_NUM_REM]);;

let HNF_GALOIS_IN_HNF_PRIM = prove
 (`!n v M. coprime(v,n) /\ M IN hnf_prim n ==> hnf_galois v M IN hnf_prim n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC))) MP_TAC)) THEN
  ASM_REWRITE_TAC[HNF_GALOIS_HNF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:num`; `(v * b) MOD d`; `d:num`] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC `mat2_primitive (ring_mat2 (&a) (&b) (&0) (&d):mat2)` THEN
  REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:int` THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p ==> r) ==> (q ==> r)`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`v * b:num`; `d:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num` o CONJUNCT1) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!e v b q d r a n:int.
        coprime(v,n) /\ n = a * d /\ v * b = q * d + r /\
        e divides r /\ e divides d ==> e divides b`) THEN
  MAP_EVERY EXISTS_TAC
   [`&v:int`; `&((v * b) DIV d):int`; `&d:int`; `&((v * b) MOD d):int`;
    `&a:int`; `&n:int`] THEN
  ASM_REWRITE_TAC[GSYM num_coprime; INT_OF_NUM_MUL; INT_OF_NUM_EQ]);;

let HNF_GALOIS_INJ = prove
 (`!n v M M'. coprime(v,n) /\ M IN hnf_prim n /\ M' IN hnf_prim n /\
              hnf_galois v M = hnf_galois v M' ==> M = M'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) (K ALL_TAC))
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':num`
      (X_CHOOSE_THEN `b':num` (X_CHOOSE_THEN `d':num` STRIP_ASSUME_TAC)))
      (K ALL_TAC)) MP_TAC))) THEN
  ASM_REWRITE_TAC[HNF_GALOIS_HNF; MAT2_EQ; INT_OF_NUM_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_THEN `a:num = a'` SUBST_ALL_TAC THEN
  UNDISCH_THEN `d:num = d'` SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `d':num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!v b c d. coprime(v,d) /\ (v * b == v * c) (mod d)
              ==> (b == c:num) (mod d)`) THEN
  EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[CONG] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!v n a d. coprime(v,n) /\ a * d = n ==> coprime(v,d:num)`) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `a':num`] THEN ASM_REWRITE_TAC[]);;

let HNF_GALOIS_PERMUTES = prove
 (`!n v. ~(n = 0) /\ coprime(v,n)
         ==> IMAGE (hnf_galois v) (hnf_prim n) = hnf_prim n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`hnf_prim n`; `hnf_galois v`] SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_SIMP_TAC[FINITE_HNF_PRIM; SUBSET; FORALL_IN_IMAGE;
               HNF_GALOIS_IN_HNF_PRIM] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HNF_GALOIS_INJ];
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    ASM_MESON_TAC[HNF_GALOIS_IN_HNF_PRIM]]);;

(* ------------------------------------------------------------------------- *)
(* By the periodicity of j,                                                  *)
(* j((a z + t ((v b) mod d)) / d) = j((a z + v t b) / d), so the product     *)
(* over hnf_prim n of x - T^(n^2) j(hnf_twist t M z) is unchanged by         *)
(* t -> v t.                                                                 *)
(* ------------------------------------------------------------------------- *)

let JINV_ADD_NUM = prove
 (`!w k. w IN upper_halfplane ==> klein_j(w + Cx(&k)) = klein_j w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(ring_mat2 (&1) (&k) (&0) (&1):mat2)`; `w:complex`]
         KLEIN_J_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; FRACTIONAL_LINEAR_TRANSLATION;
                  int_of_num_th]);;

let JINV_TWIST_GALOIS = prove
 (`!n v t M z.
        ~(n = 0) /\ coprime(v,n) /\ M IN hnf_prim n /\ z IN upper_halfplane
        ==> klein_j(fractional_linear (hnf_twist t (hnf_galois v M)) z) =
            klein_j(fractional_linear (hnf_twist (v * t) M) z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) (K ALL_TAC))
    ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[HNF_GALOIS_HNF; HNF_TWIST_HNF; MOEBIUS_HNF] THEN
  SUBGOAL_THEN `~(a * d = 0)` MP_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`v * b:num`; `d:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ABBREV_TAC `q = (v * b) DIV d` THEN ABBREV_TAC `r = (v * b) MOD d` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(v * t) * b = (t * q) * d + t * r:num` SUBST1_TAC THENL
   [UNDISCH_TAC `v * b = q * d + r:num` THEN
    DISCH_THEN(MP_TAC o AP_TERM `(*) (t:num)`) THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&a) * z + Cx(&((t * q) * d + t * r))) / Cx(&d) =
    (Cx(&a) * z + Cx(&(t * r))) / Cx(&d) + Cx(&(t * q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
                CX_ADD; CX_MUL] THEN
    UNDISCH_TAC `~(d = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC JINV_ADD_NUM THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_HNF_MOEBIUS] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE];
      ASM_ARITH_TAC]]);;

let CPRODUCT_HNF_TWIST_GALOIS = prove
 (`!n v t (x:complex) z.
        ~(n = 0) /\ coprime(v,n) /\ z IN upper_halfplane
        ==> cproduct (hnf_prim n)
             (\M. x - nome (&n) z pow (n * n) *
                      klein_j(fractional_linear (hnf_twist (v * t) M) z)) =
            cproduct (hnf_prim n)
             (\M. x - nome (&n) z pow (n * n) *
                      klein_j(fractional_linear (hnf_twist t M) z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `v:num`] HNF_GALOIS_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV)
    [GSYM th]) THEN
  W(MP_TAC o PART_MATCH (lhs o rand) CPRODUCT_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HNF_GALOIS_INJ]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC JINV_TWIST_GALOIS THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function of period 1 with an integral expansion in T = q^(1/n) has an   *)
(* integral q-expansion: the coefficients off the multiples of n vanish      *)
(* (QEXPANSION_UNIQUE, zeta^r /= 1), then SUMS_DILATE.                       *)
(* ------------------------------------------------------------------------- *)

let ZQEXP_QN_PERIODIC = prove
 (`!n (c:num->real) g.
        ~(n = 0) /\ (!r. integer(c r)) /\
        (!z. z IN upper_halfplane
             ==> ((\r. Cx(c r) * nome (&n) z pow r) sums g z) (from 0)) /\
        (!z. z IN upper_halfplane ==> g(z + Cx(&1)) = g z)
        ==> zqexp g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ser") (LABEL_TAC "per")))) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\r. (Cx((c:num->real) r) *
                   cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow r) *
                  nome (&n) z pow r) sums g z) (from 0)`
  (LABEL_TAC "ser1") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z + Cx(&1) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    USE_THEN "per" (fun th ->
      SUBST1_TAC(SYM(MP (SPEC `z:complex` th)
                     (ASSUME `z IN upper_halfplane`)))) THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC `\r. Cx((c:num->real) r) * nome (&n) (z + Cx(&1)) pow r` THEN
    CONJ_TAC THENL
     [ALL_TAC; USE_THEN "ser" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[nome; GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_MUL] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. ~(n divides r) ==> (c:num->real) r = &0` ASSUME_TAC THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&n:real`; `g:complex->complex`;
                   `\r. Cx((c:num->real) r) *
                        cexp(Cx(&2) * Cx pi * ii / Cx(&n)) pow r`;
                   `\r. Cx((c:num->real) r)`] QEXPANSION_UNIQUE) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    DISCH_THEN(MP_TAC o C AP_THM `r:num`) THEN REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[COMPLEX_RING
     `a * z = a <=> a * (z - Cx(&1)) = Cx(&0)`] THEN
    REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0; CX_INJ] THEN
    ASM_SIMP_TAC[ROOT_UNITY_ZETA_POW; CEXP_2PI_RATIONAL_EQ_1];
    ALL_TAC] THEN
  REWRITE_TAC[zqexp] THEN EXISTS_TAC `\s. (c:num->real)(n * s)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\s. Cx((c:num->real)(n * s)) * nome (&1) z pow s`;
                 `(g:complex->complex) z`; `n:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\r. Cx((c:num->real) r) * nome (&n) z pow r` THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "ser" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `s:num` SUBST1_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT; SPEC `n:num` QNOME_1_POW; COMPLEX_POW_POW];
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* The integrality of Phi_n: the coefficients G_k of                         *)
(* prod_M (x - T^(n^2) j(hnf_twist t M z)) are members, invariant under      *)
(* t -> v t, so T^(n^2 k) G_k 1 has an integral T-expansion; it is           *)
(* q^(n psi(n)) times the coefficient of x^k in Phi_n(x, j(z)), whose        *)
(* q-expansion is therefore integral, and                                    *)
(* LEVEL_ONE_MODULAR_FUNCTION_POLY_J_INTEGRAL with JINV_POLY_UNIQUE gives    *)
(* integer coefficients.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_COEFF_ZQEXP = prove
 (`!n k. ~(n = 0) /\ k <= CARD(hnf_prim n)
         ==> zqexp (\z. nome (&1) z pow (n * CARD(hnf_prim n)) *
                        vsum (0..n * CARD(hnf_prim n))
                         (\i. modular_polynomial n k i * klein_j z pow i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
  DISCH_THEN(LABEL_TAC "phi" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `FINITE(hnf_prim n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_HNF_PRIM]; ALL_TAC] THEN
  ABBREV_TAC `K = CARD(hnf_prim n)` THEN
  SUBGOAL_THEN
   `!M. M IN hnf_prim n
        ==> zetaqseries n (\t z. nome (&n) z pow (n * n) *
                                 klein_j(fractional_linear (hnf_twist t M) z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
    X_GEN_TAC `M:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[HNF_TWIST_HNF; MOEBIUS_HNF] THEN
    MATCH_MP_TAC ZETAQSERIES_JINV_HNF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`;
    `\M t z. nome (&n) z pow (n * n) *
        klein_j(fractional_linear (hnf_twist t M) z)`;
    `hnf_prim n`] ZETAQSERIES_CPRODUCT_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:num->num->complex->complex`
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "id"))))) THEN
  SUBGOAL_THEN
   `!v t z. coprime(v,n) /\ z IN upper_halfplane
            ==> (G:num->num->complex->complex) k (v * t) z = G k t z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. vsum (0..K) (\k. (G:num->num->complex->complex) k (v * t) z *
                           x pow k) =
          vsum (0..K) (\k. G k t z * x pow k)`
    MP_TAC THENL
     [GEN_TAC THEN USE_THEN "id" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC CPRODUCT_HNF_TWIST_GALOIS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG; GSYM COMPLEX_SUB_RDISTRIB] THEN
    REWRITE_TAC[COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`;
    `\t z. nome (&n) z pow (n * n * k) *
           (G:num->num->complex->complex) k t z`]
    ZETAQSERIES_INVARIANT_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ZETAQSERIES_MUL THEN
      ASM_REWRITE_TAC[ZETAQSERIES_QPOW; ETA_AX];
      ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ser")))] THEN
  MATCH_MP_TAC ZQEXP_QN_PERIODIC THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `c:num->real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[QNOME_ADD_PERIOD; REAL_LT_01] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[JINV_ADD_NUM]] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "ser"
  (MP_TAC o C MP (ASSUME `z IN upper_halfplane`) o SPEC `z:complex`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!y. vsum (0..K)
         (\k. ((G:num->num->complex->complex) k 1 z *
               nome (&n) z pow (n * n * k) -
               nome (&n) z pow (n * n * K) *
               vsum (0..n * K)
                   (\i. modular_polynomial n k i * klein_j z pow i)) *
              y pow k) = Cx(&0)`
  MP_TAC THENL
   [X_GEN_TAC `y:complex` THEN
    SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
    REWRITE_TAC[COMPLEX_SUB_0; GSYM COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    SUBGOAL_THEN
     `!k. nome (&n) z pow (n * n * k) * y pow k =
          (nome (&n) z pow (n * n) * y) pow k`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW; MULT_ASSOC]; ALL_TAC] THEN
    USE_THEN "id" (fun th ->
      REWRITE_TAC[GSYM(SPECL [`nome (&n) z pow (n * n) * y`; `1`] th)]) THEN
    USE_THEN "phi" (fun th -> REWRITE_TAC[GSYM(MP
      (SPECL [`y:complex`; `z:complex`] th) (ASSUME `z IN upper_halfplane`))])
      THEN
    REWRITE_TAC[HNF_TWIST_1; GSYM COMPLEX_SUB_LDISTRIB] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CPRODUCT_MUL th;
                                      MATCH_MP CPRODUCT_CONST th]) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_POW; MULT_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN
  ASM_SIMP_TAC[SPEC `n:num` QNOME_1_POW; COMPLEX_POW_POW] THEN
  REWRITE_TAC[MULT_ASSOC] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_MUL_SYM]);;

let MODULAR_POLYNOMIAL_INTEGER = prove
 (`!n k i. ~(n = 0) ==> ?r. integer r /\ modular_polynomial n k i = Cx r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
  ASM_CASES_TAC `k <= CARD(hnf_prim n) /\ i <= n * CARD(hnf_prim n)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    EXISTS_TAC `&0:real` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `k:num`] MODULAR_POLYNOMIAL_COEFF_ZQEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `N = n * CARD(hnf_prim n)` THEN
  MP_TAC(ISPECL [`N:num`;
                 `\z. vsum (0..N)
                        (\i. modular_polynomial n k i * klein_j z pow i)`]
    LEVEL_ONE_MODULAR_FUNCTION_POLY_J) THEN
  MATCH_MP_TAC(TAUT
   `b /\ (a1 /\ a2 ==> c) ==> (a1 /\ a2 /\ x <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `modular_polynomial n k` THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`N:num`;
                 `\z. vsum (0..N)
                        (\i. modular_polynomial n k i * klein_j z pow i)`]
    LEVEL_ONE_MODULAR_FUNCTION_POLY_J_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  EXISTS_TAC `(c:num->real) i` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `modular_polynomial n k`; `\i. Cx((c:num->real) i)`]
    JINV_POLY_UNIQUE) THEN
  ASM_SIMP_TAC[]);;
the_interface := mf_modpolyint_saved_interface;;
