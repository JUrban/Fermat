(* ========================================================================= *)
(* Places of X0(N) over j = 0, part a: Taylor series of holomorphic          *)
(* functions as elements of laurent_field complex_ring (complex_taylor_      *)
(* laurent f z, coefficients higher_complex_derivative n f z / n!), its      *)
(* ring rules (sum, product by the Leibniz rule, constants), its order       *)
(* (= analytic_order), and klein_j rho = 0 for rho = (-1 + i sqrt 3) / 2     *)
(* (the weight 4 invariance under ST fixes rho and forces eisenstein_g 4 rho *)
(* = 0). These feed the point embeddings of x0_function_field_full at the    *)
(* points g rho and the place bound 3 CARD s0 <= psi + 2 nu3 of the genus    *)
(* lower bound.                                                              *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "FLT/complexorders.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_structure.ml";;

(* ------------------------------------------------------------------------- *)
(* complex_taylor_laurent and COMPLEX_TAYLOR_LAURENT                         *)
(* ------------------------------------------------------------------------- *)

let complex_taylor_laurent = new_definition
 `complex_taylor_laurent (f:complex->complex) (z:complex) =
        laurent_of complex_ring
         (\i. if &0 <= i
              then higher_complex_derivative (num_of_int i) f z /
                   Cx(&(FACT(num_of_int i)))
              else Cx(&0))`;;

let COMPLEX_TAYLOR_LAURENT = prove
 (`!(f:complex->complex) (z:complex).
        complex_taylor_laurent f z IN
        ring_carrier(laurent_field complex_ring) /\
        !i. laurent_coeff complex_ring i (complex_taylor_laurent f z) =
            if &0 <= i
            then higher_complex_derivative (num_of_int i) f z /
                 Cx(&(FACT(num_of_int i)))
            else Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_taylor_laurent] THEN
  MATCH_MP_TAC LAURENT_OF THEN EXISTS_TAC `&0:int` THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  SIMP_TAC[INT_ARITH `(i:int) < &0 ==> ~(&0 <= i)`]);;

(* ------------------------------------------------------------------------- *)
(* COMPLEX_TAYLOR_LAURENT_ADD                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR_LAURENT_ADD = prove
 (`!(f:complex->complex) g s z.
        open s /\ f holomorphic_on s /\ g holomorphic_on s /\ z IN s
        ==> complex_taylor_laurent (\w. f w + g w) z =
            ring_add (laurent_field complex_ring)
             (complex_taylor_laurent f z) (complex_taylor_laurent g z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `complex_ring` THEN
  SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT; RING_ADD;
           LAURENT_COEFF_ADD] THEN
  X_GEN_TAC `i:int` THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`; `s:complex->bool`;
                 `num_of_int i`; `z:complex`]
    HIGHER_COMPLEX_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_ADD_RDISTRIB]);;

(* ------------------------------------------------------------------------- *)
(* COMPLEX_TAYLOR_LAURENT_CONST                                              *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR_LAURENT_CONST = prove
 (`!(c:complex) (z:complex).
        complex_taylor_laurent (\w. c) z = laurent_const complex_ring c`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `complex_ring` THEN
  SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT; LAURENT_CONST;
           COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  X_GEN_TAC `i:int` THEN REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_CONST] THEN
  ASM_CASES_TAC `i:int = &0` THEN
  ASM_REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; FACT; COMPLEX_DIV_1] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(num_of_int i = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[INT_OF_NUM_OF_INT];
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* COMPLEX_TAYLOR_LAURENT_MUL                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR_LAURENT_MUL =
  let csum_bridge = prove
   (`!(h:A->complex) s. FINITE s ==> ring_sum complex_ring s h = vsum s h`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV;
             COMPLEX_VEC_0]) in
  prove
   (`!(f:complex->complex) g s z.
        open s /\ f holomorphic_on s /\ g holomorphic_on s /\ z IN s
        ==> complex_taylor_laurent (\w. f w * g w) z =
            ring_mul (laurent_field complex_ring)
             (complex_taylor_laurent f z) (complex_taylor_laurent g z)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `complex_ring` THEN
    SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT; RING_MUL] THEN
    X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`complex_ring`; `complex_taylor_laurent f z`;
                   `complex_taylor_laurent g z`; `0`; `i:int`]
      LAURENT_COEFF_MUL) THEN
    SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT; INT_NEG_0;
             INT_ADD_RID; COMPLEX_RING_CLAUSES;
             INT_ARITH `(j:int) < &0 ==> ~(&0 <= j)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      SUBGOAL_THEN `{j:int | &0 <= j /\ j <= i} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN GEN_TAC THEN
        UNDISCH_TAC `~(&0:int <= i)` THEN INT_ARITH_TAC;
        REWRITE_TAC[RING_SUM_CLAUSES; COMPLEX_RING_CLAUSES]]] THEN
    SUBGOAL_THEN `?n. i:int = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `num_of_int i` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      ALL_TAC] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    SUBGOAL_THEN `{j:int | &0 <= j /\ j <= &n} = IMAGE (&) (0..n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
      X_GEN_TAC `j:int` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `num_of_int j` THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; LE_0; GSYM INT_OF_NUM_LE];
        STRIP_TAC THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LE]];
      ALL_TAC] THEN
    SIMP_TAC[RING_SUM_IMAGE; INT_OF_NUM_EQ] THEN
    SIMP_TAC[csum_bridge; FINITE_NUMSEG; o_THM] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `s:complex->bool`; `n:num`; `z:complex`]
      HIGHER_COMPLEX_DERIVATIVE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[complex_div] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[INT_POS; NUM_OF_INT_OF_NUM; INT_OF_NUM_SUB] THEN
    MP_TAC(SPECL [`n - m:num`; `m:num`] BINOM_FACT) THEN
    ASM_SIMP_TAC[SUB_ADD] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx` o AP_TERM `(&):num->real`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(&(binom(n,m))) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; BINOM_EQ_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `m:num` FACT_NZ) THEN MP_TAC(SPEC `n - m:num` FACT_NZ) THEN
    REWRITE_TAC[GSYM CX_INJ; GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* COMPLEX_TAYLOR_LAURENT_ORD                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR_LAURENT_ORD = prove
 (`!(f:complex->complex) z.
        f analytic_on {z} /\ ~(eventually (\w. f w = Cx(&0)) (at z))
        ==> ~(complex_taylor_laurent f z =
              ring_0(laurent_field complex_ring)) /\
            laurent_ord complex_ring (complex_taylor_laurent f z) =
            &(analytic_order f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?n. ~(higher_complex_derivative n f z = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `z:complex`]
      ANALYTIC_ORDER_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `analytic_order f z = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[analytic_order]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[higher_complex_derivative] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL; complex_pow; COMPLEX_MUL_LID] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `analytic_order f z =
    (minimal n. ~(higher_complex_derivative n f z = Cx(&0)))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[analytic_order]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
  ABBREV_TAC `N = minimal n. ~(higher_complex_derivative n f z = Cx(&0))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~(laurent_coeff complex_ring (&N) (complex_taylor_laurent f z) =
      Cx(&0)) /\
    !j. j < &N ==> laurent_coeff complex_ring j (complex_taylor_laurent f z) =
                   Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_TAYLOR_LAURENT; INT_POS; NUM_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ;
                    REAL_OF_NUM_EQ; FACT_NZ] THEN
    X_GEN_TAC `j:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[TAUT `~ ~p <=> p`]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(complex_taylor_laurent f z = ring_0(laurent_field complex_ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(laurent_coeff complex_ring (&N)
                    (complex_taylor_laurent f z) = Cx(&0))` THEN
    ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_taylor_laurent f z`] LAURENT_ORD) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                  CONJUNCT1(SPEC_ALL COMPLEX_TAYLOR_LAURENT)] THEN
  ABBREV_TAC `d0 = laurent_ord complex_ring (complex_taylor_laurent f z)` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `~(d0:int < &N) /\ ~(&N < d0) ==> d0 = &N`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [UNDISCH_TAC `~(laurent_coeff complex_ring d0
                    (complex_taylor_laurent f z) = Cx(&0))`;
    UNDISCH_TAC `~(laurent_coeff complex_ring (&N)
                    (complex_taylor_laurent f z) = Cx(&0))`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* JINV_RHO_ZERO                                                             *)
(* ------------------------------------------------------------------------- *)

let JINV_RHO_ZERO = prove
 (`klein_j((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)) = Cx(&0)`,
  ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
  SUBGOAL_THEN `Cx(sqrt(&3)) pow 2 = Cx(&3)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_POW] THEN SIMP_TAC[SQRT_POW_2; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `rho pow 2 + rho + Cx(&1) = Cx(&0)` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    UNDISCH_TAC `Cx(sqrt(&3)) pow 2 = Cx(&3)` THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:complex) IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_NEG; IM_CX;
                IM_MUL_II; RE_CX] THEN
    MP_TAC(SPEC `&3:real` SQRT_POS_LT) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `eisenstein_g 4 (rho + Cx(&1)) =
      eisenstein_g 4 rho` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_1 THEN
    MAP_EVERY EXISTS_TAC [`4:num`; `1:num`; `\A:mat2. Cx(&1)`] THEN
    ASM_REWRITE_TAC[GAMMA0_1; GSYM MODULAR_FORM_ALT] THEN
    SIMP_TAC[EISENSTEIN_MODULAR_FORM; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `--inv rho = rho + Cx(&1)` ASSUME_TAC THENL
   [UNDISCH_TAC `rho pow 2 + rho + Cx(&1) = Cx(&0)` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`4:num`; `rho:complex`] EISENSTEIN_S) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  SUBGOAL_THEN `(rho:complex) pow 4 = rho` SUBST1_TAC THENL
   [UNDISCH_TAC `rho pow 2 + rho + Cx(&1) = Cx(&0)` THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rho = Cx(&1))` MP_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(rho:complex) IN upper_halfplane` THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
   `~(r = Cx(&1)) /\ e = r * e ==> e = Cx(&0)`)) THEN
  ASM_SIMP_TAC[klein_j; EISENSTEIN_E_EISENSTEIN_G; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO] THEN CONV_TAC COMPLEX_RING);;
