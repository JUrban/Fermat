(* ========================================================================= *)
(* The q-expansion package for the Weierstrass function at N-torsion         *)
(* points. Write W r s t for                                                 *)
(*   wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) / (Cx(&2) * Cx pi * ii) pow 2     *)
(* (r, s < N, (r,s) <> (0,0)), zeta = cexp(Cx(&2) * Cx pi * ii / Cx(&N))     *)
(* and K = ring_carrier(subfield_generated complex_ring {zeta}).             *)
(*   (1) WP_TORSION_QN_HOLOMORPHIC_PERIODIC: W r s is holomorphic on the     *)
(*       upper half plane, N-periodic, bounded at infinity, and its          *)
(*       q_N-coefficients lie in K (through WPTORS_COEFF_ZCYCLO and          *)
(*       ZCYCLO_IN_QZETA);                                                   *)
(*   (2) WP_TORSION_EQ_IMP_PM: W r s = W r' s' on the upper half plane       *)
(*       forces (r',s') = (r,s) or (r',s') = -(r,s) mod N;                   *)
(*   (3) WP_TORSION_QCOEFF_GALOIS: a ring homomorphism sg from K to C with   *)
(*       sg zeta = zeta pow s' (coprime(s',N)) maps the n-th coefficient     *)
(*       of W r s to that of W r ((s' * s) MOD N);                           *)
(*   (4) QCOEFF_WIDTH_PERIODIC: for a 1-periodic f the q_N-coefficients      *)
(*       are the q-coefficients spread out by N;                             *)
(*   (5)-(7) QCOEFF_E4_E6_DELTA_INTEGER: E4, E6 and Delta have integer       *)
(*       q-coefficients.                                                     *)
(* Helpers: ZCYCLO_IN_QZETA, TORSION_COORD_INTEGER, QCOEFF_WP_TORSION        *)
(* (qcoefficient of W r s = wptors_coeff N r s), QZETA_HOM_RULES,            *)
(* QZETA_IN_RULES and QZETA_HOM_VSUM (closure of K and ring homomorphisms on *)
(* K).                                                                       *)
(*                                                                           *)
(* The theorem is WEIERSTRASSP_TORSION_QEXPANSION_PACKAGE (the conjunction   *)
(* of (1), (2), (3), (4) and (5)-(7): q-expansions are qcoefficient (&N) on  *)
(* the upper half plane, the Galois action is a ring homomorphism on K       *)
(* fixing nothing but given on zeta).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

needs "FLT/mf_wptorsqn.ml";;
needs "FLT/mf_ellcurve.ml";;
needs "FLT/mf_fricke.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_rootunityint.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;

let QCOEFF_WIDTH_PERIODIC = prove
 (`!(f:complex->complex) (N:num) (m:num).
        f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        bounded_at_infinity f /\ ~(N = 0)
        ==> qcoefficient (&N) f m =
            if N divides m then qcoefficient (&1) f (m DIV N) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&1:real`; `f:complex->complex`] QEXPANSION_EXISTS) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
  SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = (a:num->complex)`
   SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&N) (f:complex->complex) =
    (\j. if (N:num) divides j then (a:num->complex)(j DIV N) else Cx(&0))`
   SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  MATCH_MP_TAC QCOEFF_UNIQUE THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP QNOME_1_POW th]) THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n * (nome (&N) z pow N) pow n`;
                 `(f:complex->complex) z`; `N:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_POW_POW] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
  SIMP_TAC[MULT_SYM]);;

let QCOEFF_E4_E6_DELTA_INTEGER = prove
 (`!n:num.
        (?x:real. integer x /\ qcoefficient (&1) (eisenstein_e 4) n = Cx x) /\
        (?x:real. integer x /\ qcoefficient (&1) (eisenstein_e 6) n = Cx x) /\
        (?x:real. integer x /\
         qcoefficient (&1) modular_discriminant n = Cx x)`,
  GEN_TAC THEN REWRITE_TAC[QCOEFF_E4_SIGMA; QCOEFF_E6_SIGMA] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `if (n:num) =
    0 then &1 else &240 * &(divisor_sum 3 n):real` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN SIMP_TAC[INTEGER_CLOSED];
    EXISTS_TAC
     `if (n:num) = 0 then &1 else --(&504 * &(divisor_sum 5 n)):real` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN SIMP_TAC[INTEGER_CLOSED];
    MP_TAC ZQEXP_DELTA THEN REWRITE_TAC[ZQEXP_IFF_QCOEFF] THEN
    SIMP_TAC[]]);;

let ZCYCLO_IN_QZETA = prove
 (`!N x. zcyclo N x
         ==> x IN ring_carrier(subfield_generated complex_ring
                                 {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})`,
  GEN_TAC THEN
  ABBREV_TAC
   `K = ring_carrier(subfield_generated complex_ring
                       {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})` THEN
  SUBGOAL_THEN `(K:complex->bool) subfield_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `cexp(Cx(&2) * Cx pi * ii / Cx(&N)) IN K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MP_TAC(ISPECL [`complex_ring`; `{cexp(Cx(&2) * Cx pi * ii / Cx(&N))}`]
           SUBFIELD_GENERATED_INC) THEN
    REWRITE_TAC[SUBSET; IN_INTER; COMPLEX_RING_CLAUSES; IN_UNIV; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC zcyclo_INDUCT THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_NUM) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_NEG) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_ADD) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
  SIMP_TAC[]);;

let QZETA_IN_RULES = prove
 (`!z:complex.
     (!x y. x IN ring_carrier(subfield_generated complex_ring {z}) /\
            y IN ring_carrier(subfield_generated complex_ring {z})
            ==> x + y IN ring_carrier(subfield_generated complex_ring {z}) /\
                x * y IN ring_carrier(subfield_generated complex_ring {z}) /\
                x - y IN ring_carrier(subfield_generated complex_ring {z})) /\
     (!x. x IN ring_carrier(subfield_generated complex_ring {z})
          ==> --x IN ring_carrier(subfield_generated complex_ring {z}) /\
              inv x IN ring_carrier(subfield_generated complex_ring {z}) /\
              !n. x pow n IN
                  ring_carrier(subfield_generated complex_ring {z})) /\
     (!n. Cx(&n) IN ring_carrier(subfield_generated complex_ring {z})) /\
     z IN ring_carrier(subfield_generated complex_ring {z})`,
  GEN_TAC THEN
  ABBREV_TAC
   `K = ring_carrier(subfield_generated complex_ring {z:complex})` THEN
  SUBGOAL_THEN `(K:complex->bool) subfield_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_NUM) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_NEG) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_ADD) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_MUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_INV) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM;
                  COMPLEX_RING_INV] THEN
  REPLICATE_TAC 5 DISCH_TAC THEN
  SUBGOAL_THEN `!x n. x IN K ==> (x:complex) pow n IN K` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN K ==> inv(x:complex) IN K` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `x = Cx(&0)` THEN
    ASM_SIMP_TAC[COMPLEX_INV_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MP_TAC(ISPECL [`complex_ring`; `{z:complex}`]
           SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; INTER_UNIV; SING_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[complex_sub]);;

let WP_TORSION_QN_HOLOMORPHIC_PERIODIC = prove
 (`!N r s.
     r < N /\ s < N /\ ~(r = 0 /\ s = 0)
     ==> (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
              (Cx(&2) * Cx pi * ii) pow 2) holomorphic_on upper_halfplane /\
         (!t. t IN upper_halfplane
              ==> wp (t + Cx(&N))
                     ((Cx(&r) * (t + Cx(&N)) + Cx(&s)) / Cx(&N)) /
                  (Cx(&2) * Cx pi * ii) pow 2 =
                  wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                  (Cx(&2) * Cx pi * ii) pow 2) /\
         bounded_at_infinity
          (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
               (Cx(&2) * Cx pi * ii) pow 2) /\
         (!n. qcoefficient (&N)
                (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                     (Cx(&2) * Cx pi * ii) pow 2) n IN
              ring_carrier(subfield_generated complex_ring
                             {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N:real` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`&N:real`; `wptors_coeff N r s`] THEN
    ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION];
    X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `t + Cx(&N) IN upper_halfplane` ASSUME_TAC THENL
     [UNDISCH_TAC `(t:complex) IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. wptors_coeff N r s n * nome (&N) t pow n`; `from 0`] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `nome (&N) t = nome (&N) (t + Cx(&N))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[QNOME_ADD_PERIOD]; ALL_TAC] THEN
      ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION];
      ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION]];
    MATCH_MP_TAC QEXPANSION_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`&N:real`; `wptors_coeff N r s`] THEN
    ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&N) (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                     (Cx(&2) * Cx pi * ii) pow 2) = wptors_coeff N r s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `s:num`; `n:num`] WPTORS_COEFF_ZCYCLO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP ZCYCLO_IN_QZETA) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(Cx(&12 * &N pow 2) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&12 * &N pow 2) IN
    ring_carrier(subfield_generated complex_ring
                   {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZCYCLO_IN_QZETA THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; ZCYCLO_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wptors_coeff N r s n =
    inv(Cx(&12 * &N pow 2)) * (Cx(&12 * &N pow 2) * wptors_coeff N r s n)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(COMPLEX_FIELD
     `~(c = Cx(&0)) ==> (x:complex) = inv c * (c * x)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `cexp(Cx(&2) * Cx pi * ii / Cx(&N))` QZETA_IN_RULES) THEN
  ASM_SIMP_TAC[]);;

let TORSION_COORD_INTEGER = prove
 (`!N r r'. r < N /\ r' < N
            ==> (integer((&r - &r') / &N) ==> r' = r) /\
                (integer((&r + &r') / &N) ==> r' = (N - r) MOD N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N:real /\ &r < &N:real /\ &r' < &N:real`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[integer] THEN CONJ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` MP_TAC) THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_EQ_LDIV_EQ] THENL
   [ASM_CASES_TAC `k = 0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ABS_ZERO; REAL_SUB_0] THEN
      REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC;
      DISCH_TAC THEN SUBGOAL_THEN `&1 * &N <= &k * &N:real` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    REWRITE_TAC[REAL_ABS_NUM; REAL_OF_NUM_ADD; REAL_OF_NUM_MUL;
                REAL_OF_NUM_EQ] THEN
    ASM_CASES_TAC `k = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
      SUBGOAL_THEN `r = 0 /\ r' = 0` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[SUB_0; MOD_REFL]];
      ALL_TAC] THEN
    ASM_CASES_TAC `k = 1` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
      MP_TAC(ARITH_RULE `!r r' N:num. r' < N /\ r + r' = N
                                      ==> N - r < N /\ r' = N - r`) THEN
      DISCH_THEN(MP_TAC o SPECL [`r:num`; `r':num`; `N:num`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[MOD_LT];
      DISCH_TAC THEN SUBGOAL_THEN `2 * N <= k * N` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]]);;

let WP_TORSION_EQ_IMP_PM = prove
 (`!N r s r' s'.
     r < N /\ s < N /\ ~(r = 0 /\ s = 0) /\
     r' < N /\ s' < N /\ ~(r' = 0 /\ s' = 0) /\
     (!t. t IN upper_halfplane
          ==> wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
              (Cx(&2) * Cx pi * ii) pow 2 =
              wp t ((Cx(&r') * t + Cx(&s')) / Cx(&N)) /
              (Cx(&2) * Cx pi * ii) pow 2)
     ==> (r' = r /\ s' = s) \/
         (r' = (N - r) MOD N /\ s' = (N - s) MOD N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ii IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((Cx(&2) * Cx pi * ii) pow 2 = Cx(&0))` ASSUME_TAC THENL
   [SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ;
             REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_FIELD
   `~(c = Cx(&0)) ==> (a / c = b / c <=> a = b)`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ii`; `(Cx(&r) * ii + Cx(&s)) / Cx(&N)`;
                 `(Cx(&r') * ii + Cx(&s')) / Cx(&N)`] WP_TWO_TO_ONE) THEN
  ASM_SIMP_TAC[TORSION_POINT_NOT_IN_LATTICE] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&r) * ii + Cx(&s)) / Cx(&N) - (Cx(&r') * ii + Cx(&s')) / Cx(&N) =
    Cx((&r - &r') / &N) * ii + Cx((&s - &s') / &N) /\
    (Cx(&r) * ii + Cx(&s)) / Cx(&N) + (Cx(&r') * ii + Cx(&s')) / Cx(&N) =
    Cx((&r + &r') / &N) * ii + Cx((&s + &s') / &N)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[CX_DIV; CX_SUB; CX_ADD] THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_REAL_COORDS] THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `r':num`] TORSION_COORD_INTEGER) THEN
  MP_TAC(SPECL [`N:num`; `s:num`; `s':num`] TORSION_COORD_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let QCOEFF_WP_TORSION = prove
 (`!N r s.
     r < N /\ s < N /\ ~(r = 0 /\ s = 0)
     ==> qcoefficient (&N) (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                          (Cx(&2) * Cx pi * ii) pow 2) =
         wptors_coeff N r s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION] THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC);;

let QZETA_HOM_RULES = prove
 (`!z (sg:complex->complex).
     ring_homomorphism(subfield_generated complex_ring {z},complex_ring) sg
     ==> (!x y. x IN ring_carrier(subfield_generated complex_ring {z}) /\
                y IN ring_carrier(subfield_generated complex_ring {z})
                ==> sg(x + y) = sg x + sg y /\
                    sg(x * y) = sg x * sg y /\
                    sg(x - y) = sg x - sg y) /\
         (!x. x IN ring_carrier(subfield_generated complex_ring {z})
              ==> sg(--x) = --(sg x) /\ sg(inv x) = inv(sg x) /\
                  !n. sg(x pow n) = sg x pow n) /\
         (!n. sg(Cx(&n)) = Cx(&n))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `K = ring_carrier(subfield_generated complex_ring {z:complex})` THEN
  SUBGOAL_THEN `(K:complex->bool) subfield_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_NUM) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_NEG) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_ADD) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_MUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_INV) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM;
                  COMPLEX_RING_INV] THEN
  REPLICATE_TAC 5 DISCH_TAC THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES] THEN
  ASM_REWRITE_TAC(tl(CONJUNCTS SUBFIELD_GENERATED)) THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES]) THEN
  SUBGOAL_THEN `!x n. x IN K ==> (x:complex) pow n IN K` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[complex_sub];
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `x = Cx(&0)` THEN ASM_REWRITE_TAC[COMPLEX_INV_0] THEN
      SUBGOAL_THEN `(sg:complex->complex)(x * inv x) = sg x * sg(inv x)`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(x:complex) * inv x = Cx(&1)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_MUL_RINV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
        `!w z:complex. w * z = Cx(&1) ==> inv w = z`) o SYM) THEN
      MESON_TAC[];
      INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]];
    INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    ASM_SIMP_TAC[]]);;

let QZETA_HOM_VSUM = prove
 (`!z (sg:complex->complex) (f:A->complex) s.
     ring_homomorphism(subfield_generated complex_ring {z},complex_ring) sg /\
     FINITE s /\
     (!x. x IN s
          ==> f x IN ring_carrier(subfield_generated complex_ring {z}))
     ==> vsum s f IN ring_carrier(subfield_generated complex_ring {z}) /\
         sg(vsum s f) = vsum s (\x. sg(f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` QZETA_IN_RULES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QZETA_HOM_RULES) THEN
  REPLICATE_TAC 2 DISCH_TAC THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES]);;

let WP_TORSION_QCOEFF_GALOIS = prove
 (`!N s' (sg:complex->complex).
     coprime(s',N) /\
     ring_homomorphism(subfield_generated complex_ring
                        {cexp(Cx(&2) * Cx pi * ii / Cx(&N))},complex_ring) sg
                            /\
     sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
     cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s'
     ==> !r s n.
           r < N /\ s < N /\ ~(r = 0 /\ s = 0)
           ==>
           sg(qcoefficient (&N) (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                                   (Cx(&2) * Cx pi * ii) pow 2) n) =
               qcoefficient (&N)
                (\t. wp t ((Cx(&r) * t + Cx(&((s' * s) MOD N))) / Cx(&N)) /
                     (Cx(&2) * Cx pi * ii) pow 2) n`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&N))` THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((N:num) = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `u = ((s':num) * s) MOD N` THEN
  SUBGOAL_THEN `(u:num) < N /\ ~((r:num) = 0 /\ u = 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[MOD_LT_EQ; GSYM DIVIDES_MOD] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> ~b`] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(N:num) divides s` MP_TAC THENL
     [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `s':num` THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[QCOEFF_WP_TORSION] THEN
  SUBGOAL_THEN
   `(!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     (N * FST x + r) * SND x = n}) /\
    (!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     (N * FST x - r) * SND x = n}) /\
    (!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     N * FST x * SND x = n})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_FIBRES_FROM1 THEN
    REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `r:num`; `m:num`; `j:num`]
           TORSION_EXPONENT_BOUNDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[wptors_coeff; wptors_lambert] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[complex_div; COMPLEX_POW_2] THEN
  SUBGOAL_THEN `(z:complex) pow N = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[ROOT_UNITY_ZETA_POW_D]; ALL_TAC] THEN
  MP_TAC(SPEC `z:complex` QZETA_IN_RULES) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m. (sg:complex->complex)(z pow (s * m)) = z pow (u * m)) /\
    (!m. (sg:complex->complex)(inv z pow (s * m)) = inv z pow (u * m)) /\
    (sg:complex->complex)(z pow s) = z pow u`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!k. (sg:complex->complex)(z pow k) = z pow (s' * k)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP QZETA_HOM_RULES) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; COMPLEX_POW_POW]);
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP QZETA_HOM_RULES) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; COMPLEX_POW_INV]) THEN
    EXPAND_TAC "u" THEN
    SUBGOAL_THEN `!a. (z:complex) pow (a MOD N) = z pow a` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COMPLEX_POW_ROOT_UNITY_MOD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    REWRITE_TAC[COMPLEX_POW_POW; MULT_ASSOC];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = ring_carrier(subfield_generated complex_ring {z:complex})` THEN
  SUBGOAL_THEN
   `(!x y. x IN (K:complex->bool) /\ y IN K ==> x + y IN K) /\
    (!x y. x IN K /\ y IN K ==> x * y IN K) /\
    (!x y. x IN K /\ y IN K ==> x - y IN K) /\
    (!x. x IN K ==> inv x IN K) /\
    (!x n. x IN K ==> x pow n IN K) /\
    (!n. Cx(&n) IN K) /\ z IN K /\
    (!f s. FINITE s /\ (!x:num#num. x IN s ==> f x IN K)
           ==> vsum s f IN K) /\
    (!x y x' y'. x IN K /\ y IN K /\ sg x = x' /\ sg y = y'
                 ==> (sg:complex->complex)(x + y) = x' + y') /\
    (!x y x' y'. x IN K /\ y IN K /\ sg x = x' /\ sg y = y'
                 ==> (sg:complex->complex)(x * y) = x' * y') /\
    (!x y x' y'. x IN K /\ y IN K /\ sg x = x' /\ sg y = y'
                 ==> (sg:complex->complex)(x - y) = x' - y') /\
    (!x x'. x IN K /\ sg x = x' ==> (sg:complex->complex)(inv x) = inv x') /\
    (!n. (sg:complex->complex)(Cx(&n)) = Cx(&n)) /\
    (!f g s. FINITE s /\
             (!x:num#num. x IN s ==> f x IN K /\ sg(f x) = g x)
             ==> (sg:complex->complex)(vsum s f) = vsum s g)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MP_TAC(SPEC `z:complex` QZETA_IN_RULES) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP QZETA_HOM_RULES) THEN
    MP_TAC(ISPECL [`z:complex`; `sg:complex->complex`]
           (INST_TYPE [`:num#num`,`:A`] QZETA_HOM_VSUM)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(r:num) = 0` THENL [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(n:num) = 0` THEN ASM_CASES_TAC `(r:num) divides n` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; CONJ_TAC; GEN_TAC; DISCH_TAC;
                CHANGED_TAC BETA_TAC; FIRST_ASSUM MATCH_MP_TAC]));;
