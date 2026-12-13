(* ========================================================================= *)
(* Hecke's weight-one Eisenstein series of Gamma(N). For                     *)
(* N >= 1 and x = (x_1,x_2) in Z^2, with w = (x_1 t + x_2)/N,                *)
(*                                                                           *)
(*   eis1g N x t = wzeta t w - w (pi^2/3) E_2(t) + 2 pi i x_1/N,             *)
(*                                                                           *)
(* which is Hecke's e_1 of the point x/N of the torus. It depends only on x  *)
(* mod N (EIS1G_PERIODIC, from the quasi-periods of mf_wzetarows.ml), and    *)
(* for A in SL2(Z) (EIS1G_MOEBIUS)                                           *)
(*                                                                           *)
(*   eis1g N x (A t) = j(A,t) eis1g N (x A) t,                               *)
(*                                                                           *)
(* since the anomaly of E_2 under A is cancelled by the term in x_1. For x   *)
(* not in N Z^2 it is bounded at infinity (EIS1G_BOUNDED). The q-expansions  *)
(* and the series with a character are in mf_eis1chi.ml.                     *)
(*                                                                           *)
(*   QUASI_PERIODIC_INT_MULTIPLES, INT_T_IN_LATTICE_EIS1G,                   *)
(*   WZETA_LATTICE_SHIFT.                                                    *)
(*                                                                           *)
(*   eis1g, EIS1G_NOT_LATTICE, EIS1G_PERIODIC, EIS1G_MOEBIUS,                *)
(*   EIS1G_ROWS_USUMS.                                                       *)
(*                                                                           *)
(*   COT_BOUND_UHP_WZB, COT_BOUND_LHP_WZB, NORM_QNOME_LE_WZB,                *)
(*   RHO_BOUNDS_WZB, IM_BOUND_POS_WZB, IM_BOUND_NEG_WZB,                     *)
(*   COT_BOUND_RHO_WZB, WZCOT_BOUND_POS_WZB, WZCOT_BOUND_NEG_WZB,            *)
(*   WZCOT0_BOUND_WZB, GEOM_BOUND_WZB, EIS1G_BOUND_WZB, EIS1G_BOUNDED.       *)
(*                                                                           *)
(* Proofs. The law under SL2(Z) from WZETA_MOEBIUS, LAT_MOEBIUS and          *)
(* E2_TRANSFORM, with the determinant ad - bc = 1. The bound: by periodicity *)
(* 0 <= x_1 < N; for Im t >= 1 the row at c /= 0 of eis1g (EIS1G_ROWS_USUMS) *)
(* is at most 4 pi rho^|c|/(1 - rho), rho = exp(-2 pi/N), since by           *)
(* COT_QSERIES the cotangent at a point u of the upper half-plane is within  *)
(* 2 pi |q_u|/(1 - |q_u|) of -pi i; the symmetric partial sums of the rows   *)
(* are then bounded by a geometric series, and so is their limit             *)
(* (LIM_NORM_UBOUND).                                                        *)
(* ========================================================================= *)

needs "FLT/mf_wzetarows.ml";;
let mf_eis1g_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Quasi-periodicity on the whole lattice: a function on a set closed under  *)
(* z -> z +- w with f(z + w) = f(z) + e satisfies f(z + n w) = f(z) + n e    *)
(* for every integer n, so off the lattice wzeta t (z + c t + d) = wzeta t z *)
(* + c eta(t) + d eta(1) with the quasi-periods 2 wzeta t (t/2) and          *)
(* 2 wzeta t (1/2).                                                          *)
(* ------------------------------------------------------------------------- *)

let QUASI_PERIODIC_INT_MULTIPLES = prove
 (`!f:complex->complex s w e.
        (!z. z IN s ==> z + w IN s /\ z - w IN s /\ f(z + w) = f z + e)
        ==> !n z. z IN s
                  ==> f(z + Cx(real_of_int n) * w) =
                      f z + Cx(real_of_int n) * e`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "per") THEN
  SUBGOAL_THEN `!z. z IN s ==> (f:complex->complex)(z - w) = f z - e`
  (LABEL_TAC "neg") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:complex) - w IN s` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "per" (MP_TAC o C MATCH_MP (ASSUME `(z:complex) - w IN s`) o
                    SPEC `z - w:complex`) THEN
    REWRITE_TAC[COMPLEX_RING `(z - w) + w:complex = z`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k z. z IN s
          ==> z + Cx(&k) * w IN s /\
              (f:complex->complex)(z + Cx(&k) * w) = f z + Cx(&k) * e /\
              z - Cx(&k) * w IN s /\
              f(z - Cx(&k) * w) = f z - Cx(&k) * e`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_SUB_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_RDISTRIB;
                COMPLEX_MUL_LID] THEN
    REWRITE_TAC[COMPLEX_RING `z + (a + w):complex = (z + a) + w`;
                COMPLEX_RING `z - (a + w):complex = (z - a) - w`] THEN
    USE_THEN "per" (MP_TAC o C MATCH_MP (ASSUME `z + Cx(&k) * w IN s`) o
                    SPEC `z + Cx(&k) * w`) THEN
    USE_THEN "per" (MP_TAC o C MATCH_MP (ASSUME `z - Cx(&k) * w IN s`) o
                    SPEC `z - Cx(&k) * w`) THEN
    USE_THEN "neg" (MP_TAC o C MATCH_MP (ASSUME `z - Cx(&k) * w IN s`) o
                    SPEC `z - Cx(&k) * w`) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_MUL_LNEG;
               GSYM complex_sub] THEN
  CONV_TAC COMPLEX_RING);;

let INT_T_IN_LATTICE_EIS1G = prove
 (`!t c. Cx(real_of_int c) * t IN lattice t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LATTICE] THEN
  EXISTS_TAC `(c:int,&0:int)` THEN
  REWRITE_TAC[mf_lat; FST; SND; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let WZETA_LATTICE_SHIFT = prove
 (`!t z c d.
        t IN upper_halfplane /\ ~(z IN lattice t)
        ==> wzeta t (z + mf_lat t (c,d)) =
            wzeta t z +
            Cx(real_of_int c) * (Cx(&2) * wzeta t (t / Cx(&2))) +
            Cx(real_of_int d) * (Cx(&2) * wzeta t (Cx(&1) / Cx(&2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n z. ~(z IN lattice t)
          ==> wzeta t (z + Cx(real_of_int n) * t) =
              wzeta t z + Cx(real_of_int n) * (Cx(&2) * wzeta t (t / Cx(&2)))`
  (LABEL_TAC "T") THENL
   [MP_TAC(ISPECL [`wzeta t`; `(:complex) DIFF lattice t`; `t:complex`;
                   `Cx(&2) * wzeta t (t / Cx(&2))`]
      QUASI_PERIODIC_INT_MULTIPLES) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[WZETA_PERIODIC_T; LATTICE_TRANSLATE; LATTICE_SUB_TRANSLATE;
                 T_IN_LATTICE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n z. ~(z IN lattice t)
          ==> wzeta t (z + Cx(real_of_int n) * Cx(&1)) =
              wzeta t z +
              Cx(real_of_int n) * (Cx(&2) * wzeta t (Cx(&1) / Cx(&2)))`
  (LABEL_TAC "1") THENL
   [MP_TAC(ISPECL [`wzeta t`; `(:complex) DIFF lattice t`; `Cx(&1)`;
                   `Cx(&2) * wzeta t (Cx(&1) / Cx(&2))`]
      QUASI_PERIODIC_INT_MULTIPLES) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[WZETA_PERIODIC_1; LATTICE_TRANSLATE; LATTICE_SUB_TRANSLATE;
                 ONE_IN_LATTICE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z + Cx(real_of_int c) * t IN lattice t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LATTICE_TRANSLATE; INT_T_IN_LATTICE_EIS1G]; ALL_TAC] THEN
  REWRITE_TAC[mf_lat; FST; SND] THEN
  SUBGOAL_THEN
   `z + (Cx(real_of_int c) * t + Cx(real_of_int d)) =
    (z + Cx(real_of_int c) * t) + Cx(real_of_int d) * Cx(&1)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  USE_THEN "1" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "T" (fun th -> ASM_SIMP_TAC[th]) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Hecke's weight-one Eisenstein series of Gamma(N): eis1g N x t = wzeta t w *)
(* - w (pi^2/3) E_2(t) + 2 pi i x_1/N with w = (x_1 t + x_2)/N, off the      *)
(* lattice unless N divides x_1 and x_2 (EIS1G_NOT_LATTICE). It depends on x *)
(* mod N (EIS1G_PERIODIC, by Legendre's relation), and eis1g N x (A t) =     *)
(* j(A,t) eis1g N (x A) t for A in SL2(Z) (EIS1G_MOEBIUS: WZETA_MOEBIUS,     *)
(* with the anomaly of E_2 cancelled by the term in x_1, as c y_2 - d y_1 =  *)
(* -x_1 for y = x A). Its rows are those of the zeta function                *)
(* (EIS1G_ROWS_USUMS).                                                       *)
(* ------------------------------------------------------------------------- *)

let eis1g = new_definition
 `eis1g N (x:int#int) t =
    wzeta t (mf_lat t x / Cx(&N)) -
    mf_lat t x / Cx(&N) * (Cx(pi pow 2 / &3) * mf_e2 t) +
    Cx(&2) * Cx pi * ii * Cx(real_of_int(FST x)) / Cx(&N)`;;

let EIS1G_NOT_LATTICE = prove
 (`!N t x. ~(N = 0) /\ t IN upper_halfplane /\
           ~((&N:int) divides FST x /\ (&N:int) divides SND x)
           ==> ~(mf_lat t x / Cx(&N) IN lattice t)`,
  REWRITE_TAC[IN_LATTICE; FORALL_PAIR_THM; EXISTS_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `t:complex`; `a:int`; `b:int`] THEN
  STRIP_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((&N:int) divides a /\ (&N:int) divides b)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `mf_lat t (a,b) = mf_lat t (&N * c,&N * d)` MP_TAC THENL
   [UNDISCH_TAC `mf_lat t (a,b) / Cx(&N) = mf_lat t (c,d)` THEN
    REWRITE_TAC[mf_lat; FST; SND; int_mul_th; int_of_num_th; CX_MUL] THEN
    UNDISCH_TAC `~(N = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM COMPLEX_SUB_0]) THEN
  REWRITE_TAC[GSYM LAT_SUB] THEN ASM_SIMP_TAC[LAT_EQ_0] THEN
  REWRITE_TAC[PAIR_EQ; INT_SUB_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[int_divides] THEN MESON_TAC[]);;

let EIS1G_PERIODIC = prove
 (`!N t a b c d.
        ~(N = 0) /\ t IN upper_halfplane /\
            ~(mf_lat t (a,b) / Cx(&N) IN lattice t)
        ==> eis1g N (a + &N * c,b + &N * d) t = eis1g N (a,b) t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eis1g; FST] THEN
  SUBGOAL_THEN
   `mf_lat t (a + &N * c,b + &N * d) / Cx(&N) =
    mf_lat t (a,b) / Cx(&N) + mf_lat t (c,d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[mf_lat; FST; SND; int_add_th; int_mul_th; int_of_num_th;
                CX_ADD; CX_MUL] THEN
    UNDISCH_TAC `~(N = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[WZETA_LATTICE_SHIFT; WZETA_ETA_1; WZETA_LEGENDRE] THEN
  REWRITE_TAC[mf_lat; FST; SND; int_add_th; int_mul_th; int_of_num_th;
              CX_ADD; CX_MUL] THEN
  UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let EIS1G_MOEBIUS = prove
 (`!N A t x.
        ~(N = 0) /\ A IN group_carrier modular_group /\ t IN upper_halfplane
        ==> eis1g N x (fractional_linear A t) =
            automorphy_factor A t * eis1g N (rowmul x A) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `t:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[eis1g] THEN ASM_SIMP_TAC[LAT_MOEBIUS; E2_TRANSFORM] THEN
  SUBGOAL_THEN
   `mf_lat t (rowmul x A) / automorphy_factor A t / Cx(&N) =
    (mf_lat t (rowmul x A) / Cx(&N)) / automorphy_factor A t`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[WZETA_MOEBIUS] THEN
  UNDISCH_TAC `A IN group_carrier modular_group` THEN
  UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
  UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  SPEC_TAC(`wzeta t (mf_lat t (rowmul x A) / Cx(&N))`,`zz:complex`) THEN
  SPEC_TAC(`x:int#int`,`x:int#int`) THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; FORALL_PAIR_THM; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
              INTEGER_MATRIX_DET_MAT2;
              rowmul; mf_lat; AUTOMORPHY_FACTOR_MAT2; RING_MAT2_COMPONENT;
                FST; SND] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_sub_th; int_eq; int_of_num_th] THEN
  REWRITE_TAC[CX_ADD; CX_MUL] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_SUB; CX_MUL] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[CX_DIV; CX_POW] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let EIS1G_ROWS_USUMS = prove
 (`!N t x. t IN upper_halfplane /\ ~(mf_lat t x / Cx(&N) IN lattice t)
           ==> ((wzcot t (mf_lat t x / Cx(&N))) family_sums (eis1g N x t -
                         Cx(&2) * Cx pi * ii * Cx(real_of_int(FST x)) /
                             Cx(&N)))
                (:int)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eis1g] THEN
  REWRITE_TAC[COMPLEX_RING `(a - b + c) - c:complex = a - b`] THEN
  ASM_SIMP_TAC[WZETA_COT_USUMS]);;

(* ------------------------------------------------------------------------- *)
(* Boundedness at infinity. For 0 <= x_1 < N and Im t >= 1, the row at c /=  *)
(* 0 is at most 4 pi rho^|c|/(1 - rho) with rho = exp(-2 pi/N) (the          *)
(* cotangent is within 2 pi r/(1 - r) of -+pi i where |q| <= r,              *)
(* COT_BOUND_UHP_WZB and COT_BOUND_LHP_WZB), the row at 0 is bounded, and so *)
(* are the symmetric partial sums (a geometric series, GEOM_BOUND_WZB) and   *)
(* their limit (EIS1G_BOUND_WZB). By periodicity eis1g N x is bounded at     *)
(* infinity for every x not in N Z^2 (EIS1G_BOUNDED).                        *)
(* ------------------------------------------------------------------------- *)

let COT_BOUND_UHP_WZB = prove
 (`!u r. u IN upper_halfplane /\ norm(nome (&1) u) <= r /\ r < &1
         ==> norm(Cx pi * ccos(Cx pi * u) / csin(Cx pi * u) + Cx pi * ii) <=
             &2 * pi * r / (&1 - r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COT_QSERIES] THEN
  ABBREV_TAC `q = nome (&1) u` THEN
  SUBGOAL_THEN `&1 - r <= norm(Cx(&1) - q)` ASSUME_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) = &1 /\ norm(b:complex) <= r ==> &1 - r <=
       norm(a - b)`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&1) - q = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(Cx pi * ii) * (Cx(&1) + Cx(&2) * q / (Cx(&1) - q)) + Cx pi * ii =
    --(Cx(&2) * Cx pi * ii) * q / (Cx(&1) - q)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(Cx(&1) - q = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX;
              COMPLEX_NORM_II; REAL_ABS_NUM; REAL_ABS_PI; REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * pi * norm(q:complex) / (&1 - r)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC; real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POS; PI_POS_LE; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_ASSOC; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; PI_POS_LE];
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC]]);;

let COT_BOUND_LHP_WZB = prove
 (`!u r. --u IN upper_halfplane /\ norm(nome (&1) (--u)) <= r /\ r < &1
         ==> norm(Cx pi * ccos(Cx pi * u) / csin(Cx pi * u) - Cx pi * ii) <=
             &2 * pi * r / (&1 - r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`--u:complex`; `r:real`] COT_BOUND_UHP_WZB) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= b ==> y <= b:real`) THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; CCOS_NEG; CSIN_NEG; complex_div;
              COMPLEX_INV_NEG] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM NORM_NEG] THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let NORM_QNOME_LE_WZB = prove
 (`!u k N. ~(N = 0) /\ &k / &N <= Im u
           ==> norm(nome (&1) u) <= exp(--(&2 * pi / &N)) pow k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_NOME; GSYM REAL_EXP_N] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_DIV_1] THEN
  SUBGOAL_THEN `&0 < &N:real` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * pi * x) <= &k * --(&2 * pi / n) <=>
                          &2 * pi * (&k / n) <= &2 * pi * x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[PI_POS_LE]);;

let RHO_BOUNDS_WZB = prove
 (`!N. ~(N = 0)
       ==> &0 < exp(--(&2 * pi / &N)) /\ exp(--(&2 * pi / &N)) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
    PI_POS; LT_NZ]);;

let IM_BOUND_POS_WZB = prove
 (`!N a k s. ~(N = 0) /\ &0 <= a /\ a <= &N - &1 /\ &1 <= s /\ 1 <= k
             ==> &k / &N <= &k * s - a * s / &N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N:real` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &k:real` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(&k * s - a * s / &N) * &N = &k * s * &N - a * s`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &N:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&k - &1) * (&N - &1):real` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (s - &1) * (&k * &N - a):real` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 <= (&k - &1) * &N:real` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let IM_BOUND_NEG_WZB = prove
 (`!N a k s. ~(N = 0) /\ &0 <= a /\ &1 <= s
             ==> &k / &N <= a * s / &N + &k * s /\ &k / &N <= &k * s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &N:real` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&k / &N <= &k * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&k:real` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= n ==> &0 < n:real`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= a * s / &N` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN TRY(FIRST_ASSUM
     ACCEPT_TAC) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let COT_BOUND_RHO_WZB = prove
 (`!r rho. &0 <= r /\ r <= rho /\ rho < &1
           ==> &2 * pi * r / (&1 - r) <= &2 * pi * r / (&1 - rho)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[PI_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

let WZCOT_BOUND_POS_WZB = prove
 (`!N a b t k.
        ~(N = 0) /\ &0 <= real_of_int a /\ real_of_int a <= &N - &1 /\
        &1 <= Im t /\ 1 <= k
        ==> norm(wzcot t ((Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N))
                   (&k)) <=
            &4 * pi * exp(--(&2 * pi / &N)) pow k /
            (&1 - exp(--(&2 * pi / &N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` RHO_BOUNDS_WZB) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= exp(--(&2 * pi / &N)) pow k /\
    exp(--(&2 * pi / &N)) pow k <= exp(--(&2 * pi / &N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `w = (Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N)` THEN
  SUBGOAL_THEN `Im w = real_of_int a * Im t / &N` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &k / &N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&k / &N <= Im(--(w - Cx(&k) * t)) /\ &k / &N <= Im(Cx(&k) * t)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IM_NEG; IM_SUB; IM_MUL_CX; REAL_NEG_SUB] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `real_of_int a`; `k:num`; `Im t`]
      IM_BOUND_POS_WZB) THEN
    MP_TAC(SPECL [`N:num`; `real_of_int a`; `k:num`; `Im t`]
      IM_BOUND_NEG_WZB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[wzcot; INT_OF_NUM_EQ; int_of_num_th] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= k ==> ~(k = 0)`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&2 * pi * exp(--(&2 * pi / &N)) pow k /
       (&1 - exp(--(&2 * pi / &N)) pow k) +
    &2 * pi * exp(--(&2 * pi / &N)) pow k /
       (&1 - exp(--(&2 * pi / &N)) pow k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(x - Cx pi * ii) <= e /\ norm(y + Cx pi * ii) <= e
      ==> norm(x + y:complex) <= e + e`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COT_BOUND_LHP_WZB THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NORM_QNOME_LE_WZB THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC COT_BOUND_UHP_WZB THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NORM_QNOME_LE_WZB THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC]];
    MP_TAC(SPECL [`exp(--(&2 * pi / &N)) pow k`; `exp(--(&2 * pi / &N))`]
      COT_BOUND_RHO_WZB) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let WZCOT_BOUND_NEG_WZB = prove
 (`!N a b t k.
        ~(N = 0) /\ &0 <= real_of_int a /\ &1 <= Im t /\ 1 <= k
        ==> norm(wzcot t ((Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N))
                   (--(&k))) <=
            &4 * pi * exp(--(&2 * pi / &N)) pow k /
            (&1 - exp(--(&2 * pi / &N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` RHO_BOUNDS_WZB) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= exp(--(&2 * pi / &N)) pow k /\
    exp(--(&2 * pi / &N)) pow k <= exp(--(&2 * pi / &N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `w = (Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N)` THEN
  SUBGOAL_THEN `Im w = real_of_int a * Im t / &N` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &k / &N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&k / &N <= Im(w - --Cx(&k) * t) /\ &k / &N <= Im(--(--Cx(&k) * t))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IM_NEG; IM_SUB; IM_MUL_CX; REAL_NEG_NEG; COMPLEX_MUL_LNEG;
                REAL_SUB_RNEG] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `real_of_int a`; `k:num`; `Im t`]
      IM_BOUND_NEG_WZB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[wzcot; INT_NEG_EQ_0; INT_OF_NUM_EQ; int_of_num_th;
              int_neg_th; CX_NEG] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= k ==> ~(k = 0)`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&2 * pi * exp(--(&2 * pi / &N)) pow k /
       (&1 - exp(--(&2 * pi / &N)) pow k) +
    &2 * pi * exp(--(&2 * pi / &N)) pow k /
       (&1 - exp(--(&2 * pi / &N)) pow k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(x + Cx pi * ii) <= e /\ norm(y - Cx pi * ii) <= e
      ==> norm(x + y:complex) <= e + e`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COT_BOUND_UHP_WZB THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NORM_QNOME_LE_WZB THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC COT_BOUND_LHP_WZB THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NORM_QNOME_LE_WZB THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC]];
    MP_TAC(SPECL [`exp(--(&2 * pi / &N)) pow k`; `exp(--(&2 * pi / &N))`]
      COT_BOUND_RHO_WZB) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let WZCOT0_BOUND_WZB = prove
 (`!N a b t.
        ~(N = 0) /\ &0 <= real_of_int a /\ &1 <= Im t
        ==> norm(wzcot t ((Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N))
                   (&0)) <=
            norm(Cx pi * ccos(Cx pi * (Cx(real_of_int b) / Cx(&N))) /
                 csin(Cx pi * (Cx(real_of_int b) / Cx(&N)))) +
            pi + &2 * pi * exp(--(&2 * pi / &N)) / (&1 - exp(--(&2 *
              pi / &N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` RHO_BOUNDS_WZB) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &2 * pi * exp(--(&2 * pi / &N)) /
                      (&1 - exp(--(&2 * pi / &N)))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[PI_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[wzcot; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              COMPLEX_ADD_RID] THEN
  ASM_CASES_TAC `a:int = &0` THENL
   [ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    MP_TAC PI_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= real_of_int a` ASSUME_TAC THENL
   [UNDISCH_TAC `~(a:int = &0)` THEN UNDISCH_TAC `&0 <= real_of_int a` THEN
    REWRITE_TAC[GSYM int_le; GSYM int_of_num_th; int_eq] THEN
    REWRITE_TAC[GSYM int_eq; INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = (Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N)` THEN
  SUBGOAL_THEN `&1 / &N <= Im w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID] THEN
    SUBGOAL_THEN `&0 < &N:real` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x + Cx pi * ii) <= e /\ &0 <= c /\ norm(Cx pi * ii) = pi
    ==> norm(x:complex) <= c + pi + e`) THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
              REAL_ABS_PI; REAL_MUL_RID] THEN
  MATCH_MP_TAC COT_BOUND_UHP_WZB THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `&1 / &N` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT;
      LT_NZ; ARITH];
    MP_TAC(SPECL [`w:complex`; `1`; `N:num`] NORM_QNOME_LE_WZB) THEN
    ASM_REWRITE_TAC[REAL_POW_1];
    ASM_REAL_ARITH_TAC]);;

let GEOM_BOUND_WZB = prove
 (`!rho c n. &0 <= rho /\ rho < &1 /\ &0 <= c
             ==> sum(1..n) (\k. c / (&1 - rho) * rho pow k) <=
                 c * rho / (&1 - rho) pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_LMUL; SUM_GP] THEN
  SUBGOAL_THEN `&0 < &1 - rho:real` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[REAL_MUL_RZERO] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_LT_REFL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN
  SUBGOAL_THEN
   `c / (&1 - rho) * (rho - rho pow SUC n) / (&1 - rho) =
    c * rho / (&1 - rho) pow 2 - c * rho pow SUC n / (&1 - rho) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &1 - rho:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x:real`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]);;

let EIS1G_BOUND_WZB = prove
 (`!N a b t.
        ~(N = 0) /\ &0 <= real_of_int a /\ real_of_int a <= &N - &1 /\
        &1 <= Im t /\ ~(mf_lat t (a,b) / Cx(&N) IN lattice t)
        ==> norm(eis1g N (a,b) t) <=
            &2 * pi +
            (norm(Cx pi * ccos(Cx pi * (Cx(real_of_int b) / Cx(&N))) /
                  csin(Cx pi * (Cx(real_of_int b) / Cx(&N)))) +
             pi + &2 * pi * exp(--(&2 * pi / &N)) /
                  (&1 - exp(--(&2 * pi / &N)))) +
            (&8 * pi) * exp(--(&2 * pi / &N)) /
            (&1 - exp(--(&2 * pi / &N))) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `N:num` RHO_BOUNDS_WZB) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `a:int`; `b:int`; `t:complex`] WZCOT0_BOUND_WZB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k
        ==> norm(wzcot t ((Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N))
                   (&k)) +
            norm(wzcot t ((Cx(real_of_int a) * t + Cx(real_of_int b)) / Cx(&N))
                   (--(&k))) <=
            (&8 * pi) / (&1 - exp(--(&2 * pi / &N))) *
            exp(--(&2 * pi / &N)) pow k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `a:int`; `b:int`; `t:complex`; `k:num`]
      WZCOT_BOUND_POS_WZB) THEN
    MP_TAC(SPECL [`N:num`; `a:int`; `b:int`; `t:complex`; `k:num`]
      WZCOT_BOUND_NEG_WZB) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(REAL_ARITH `&2 * x = y:real ==> a <= x /\ b <= x ==> b +
      a <= y`) THEN
    UNDISCH_TAC `exp(--(&2 * pi / &N)) < &1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `rho = exp(--(&2 * pi / &N))` THEN
  ABBREV_TAC `g = wzcot t ((Cx(real_of_int a) * t + Cx(real_of_int b)) /
    Cx(&N))` THEN
  MP_TAC(SPECL [`N:num`; `t:complex`; `(a:int,b:int)`] EIS1G_ROWS_USUMS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[mf_lat; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN
  REWRITE_TAC[zsums; sums; FROM_0; INTER_UNIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(eis1g N (a,b) t -
         Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N)) <=
    (norm(Cx pi * ccos(Cx pi * (Cx(real_of_int b) / Cx(&N))) /
          csin(Cx pi * (Cx(real_of_int b) / Cx(&N)))) +
     pi + &2 * pi * rho / (&1 - rho)) +
    (&8 * pi) * rho / (&1 - rho) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\n. vsum(0..n) (zfold g)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(0..n) (\k. norm(zfold g k))` THEN
    SIMP_TAC[VSUM_NORM; FINITE_NUMSEG] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
    REWRITE_TAC[zfold] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= a /\ y <= b ==> x + y <= a + b:real`) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..n) (\k. (&8 * pi) / (&1 - rho) * rho pow k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= k ==> ~(k = 0)`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((g:int->complex)(&k)) + norm(g(--(&k)))` THEN
      ASM_SIMP_TAC[NORM_TRIANGLE];
      MATCH_MP_TAC GEOM_BOUND_WZB THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL; REAL_POS; PI_POS_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x - Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N)) <= B /\
    norm(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N)) <= &2 * pi
    ==> norm(x:complex) <= &2 * pi + B`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              COMPLEX_NORM_II; REAL_ABS_NUM; REAL_ABS_PI; REAL_MUL_RID] THEN
  SUBGOAL_THEN `&0 < &N:real` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a:real`; REAL_MUL_LID] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&2 * pi = &2 * pi * &1`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[PI_POS_LE] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let EIS1G_BOUNDED = prove
 (`!N x. ~(N = 0) /\ ~((&N:int) divides FST x /\ (&N:int) divides SND x)
         ==> bounded_at_infinity (eis1g N x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `a:int`; `b:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&N:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `&N:int`] INT_DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a0 = a rem &N` THEN ABBREV_TAC `q = a div &N` THEN
  REWRITE_TAC[INT_ABS_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&N:int) divides a0 /\ (&N:int) divides b)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((&N:int) divides a /\ (&N:int) divides b)` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(&N:int) divides a0` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  EXISTS_TAC
   `&2 * pi +
    (norm(Cx pi * ccos(Cx pi * (Cx(real_of_int b) / Cx(&N))) /
          csin(Cx pi * (Cx(real_of_int b) / Cx(&N)))) +
     pi + &2 * pi * exp(--(&2 * pi / &N)) / (&1 - exp(--(&2 * pi / &N)))) +
    (&8 * pi) * exp(--(&2 * pi / &N)) /
    (&1 - exp(--(&2 * pi / &N))) pow 2` THEN
  EXISTS_TAC `&1:real` THEN X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `t IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(mf_lat t (a0,b) / Cx(&N) IN lattice t)` ASSUME_TAC THENL
   [MATCH_MP_TAC EIS1G_NOT_LATTICE THEN ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `eis1g N (a,b) t = eis1g N (a0,b) t` SUBST1_TAC THENL
   [MP_TAC(SPECL [`N:num`; `t:complex`; `a0:int`; `b:int`; `q:int`; `&0:int`]
      EIS1G_PERIODIC) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN
    UNDISCH_TAC `a:int = q * &N + a0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EIS1G_BOUND_WZB THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM int_le; GSYM int_of_num_th; GSYM int_sub_th] THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
  UNDISCH_TAC `a0:int < &N` THEN INT_ARITH_TAC);;
the_interface := mf_eis1g_saved_interface;;
