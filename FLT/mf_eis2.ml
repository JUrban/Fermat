(* ========================================================================= *)
(* Weight 2 Eisenstein series, part 1: lattice sums. Let N >= 1 and let wt   *)
(* be a weight that is periodic mod N in both variables (latper). The sums   *)
(* of (c t + d)^-2 converge only conditionally, so the weight 2 lattice sum  *)
(* is defined through the Weierstrass function wp t of the lattice Z t + Z   *)
(* (mf_weierstrass.ml) and E_2 (e2, mf_level1.ml):                           *)
(*   L(t) = N^-2 sum_{a,b < N} wt(a,b) (wp t ((a t + b)/N) + pi^2 E_2(t)/3)  *)
(* (latsum2). It is the sum over c, unordered, of the absolutely convergent  *)
(* sums over d of wt(c,d) (c t + d)^-2 (LATSUM2_USUMS), and it has the       *)
(* q_N-expansion of the lattice sums of mf_eisconst.ml for k = 2             *)
(* (LATSUM2_QEXPANSION). For A = (a b; c d) in SL2(Z) (LATSUM2_SLASH)        *)
(*   L | A = L1 - 2 pi i c N^-2 M / (c t + d),                               *)
(* where L1 is the lattice sum of the weight x -> wt(x A^-1) and M is the    *)
(* total mass sum_{a,b < N} wt(a,b) (latmass). So the lattice sum is in      *)
(* M_2(N,chi) when M = 0 and wt(x A^-1) = chi(d_A) wt(x) for A in Gamma0(N)  *)
(* (LATSUM2_MODULAR_FORM_CHAR).                                              *)
(*                                                                           *)
(* The Weierstrass function. For A in SL2(Z), lat (A t) x = lat t (x         *)
(* A)/j(A,t) (LAT_MOEBIUS), and x -> x A is a bijection of Z^2, so wp (A t)  *)
(* (w/j) = j^2 wp t w (WP_MOEBIUS). The points ((x A)_1 t + (x A)_2)/N       *)
(* reduce mod the lattice to the points of the residues of x A mod N         *)
(* (WP_RESIDUE_POINT, by WP_PERIODIC), x -> x A permutes the residues mod N  *)
(* (RESIDUE_BOX_PERMUTE), and E_2 transforms by E2_TRANSFORM.                *)
(*                                                                           *)
(* The iterated sums. The rows sum_d (w + d)^-2 converge absolutely          *)
(* (INV_SQUARE_SHIFT_USUMMABLE), and so does the sum over c of the rows of   *)
(* E_2, by the auxiliary series e2aux of mf_level1.ml (E2_ROWS_USUMS). Sums  *)
(* over Z split into the residue classes mod N (USUMS_RESIDUES). For         *)
(* c = a + N c1 and d = b + N d1 the sum over d of (c t + d)^-2 is N^-2      *)
(* times the row of wpterm t (-w) plus the row of (c1 t + d1)^-2, where      *)
(* w = (a t + b)/N (WP_ROW_SPLIT). The first rows sum to wp t w              *)
(* (WP_ROWS_USUMS, WP_EVEN) and the second to (pi^2/3) E_2(t).               *)
(*                                                                           *)
(* The q-expansion. The row computation of mf_eisconst.ml (the Lipschitz     *)
(* formula and the Lambert regrouping) works for k = 2 once the rows         *)
(* converge absolutely (LATSUM2_ROW), and the q-expansion gives the          *)
(* holomorphy and the boundedness at infinity (QEXPANSION_HOLOMORPHIC,       *)
(* QEXPANSION_BOUNDED).                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 32 theorems of this file are kept.   *)

needs "FLT/mf_eisdim.ml";;
needs "FLT/mf_weierstrass.ml";;
let mf_eis2_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass function under SL2(Z).                                    *)
(* ------------------------------------------------------------------------- *)

let LAT_MOEBIUS = prove
 (`!A t x. A IN group_carrier modular_group /\ t IN upper_halfplane
           ==> mf_lat (fractional_linear A t) x =
               mf_lat t (rowmul x A) / automorphy_factor A t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `t:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`x:int#int`,`x:int#int`) THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; FORALL_PAIR_THM; mf_lat; rowmul;
              FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2;
              RING_MAT2_COMPONENT; FST; SND] THEN
  REWRITE_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let ROWMUL_BIJECTION = prove
 (`!A. A IN group_carrier modular_group
       ==> (!x y. rowmul x A = rowmul y A ==> x = y) /\
           (!y. ?x. rowmul x A = y)`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[ROWMUL_ADJ];
    EXISTS_TAC `rowmul y (mat2_adj A)` THEN ASM_MESON_TAC[ROWMUL_ADJ]]);;

let WP_MOEBIUS = prove
 (`!A t w. A IN group_carrier modular_group /\ t IN upper_halfplane
           ==> wp (fractional_linear A t) (w / automorphy_factor A t) =
               automorphy_factor A t pow 2 * wp t w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wp] THEN
  SUBGOAL_THEN
   `wpterm (fractional_linear A t) (w / automorphy_factor A t) =
    (\x. automorphy_factor A t pow 2 * wpterm t w x) o (\x. rowmul x A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; wpterm] THEN X_GEN_TAC `x:int#int` THEN
    ASM_SIMP_TAC[LAT_MOEBIUS] THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_POW_MUL;
                COMPLEX_INV_MUL; COMPLEX_POW_INV; COMPLEX_INV_INV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:int#int. rowmul x A`;
                 `\x. automorphy_factor A t pow 2 * wpterm t w x`]
                 USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[ROWMUL_BIJECTION];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC USUMS_USUM THEN
  ASM_SIMP_TAC[WPTERM_USUMMABLE]);;

(* ------------------------------------------------------------------------- *)
(* Absolute convergence of the rows of weight 2 lattice sums, and sums over  *)
(* the residue classes mod N.                                                *)
(* ------------------------------------------------------------------------- *)

let NORM_INV_SQUARE_SHIFT = prove
 (`!w x. &2 * norm(w:complex) <= norm x /\ ~(x = Cx(&0))
         ==> norm(inv((w + x) pow 2)) <= &4 * inv(norm x pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  SUBGOAL_THEN `&0 < norm(x:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv((norm(x:complex) / &2) pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&2 * norm(w:complex) <= norm(x:complex)` THEN
        NORM_ARITH_TAC]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < norm(x:complex)` THEN
    CONV_TAC REAL_FIELD]);;

let INV_SQUARE_SHIFT_USUMMABLE = prove
 (`!w. family_summable (:int) (\n. inv((w + Cx(real_of_int n)) pow 2))`,
  GEN_TAC THEN MATCH_MP_TAC USUMMABLE_INT_SYM THEN
  X_CHOOSE_TAC `M:num` (SPEC `&2 * norm(w:complex) + &1` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC
   `\m. if m <= M
        then norm(inv((w + Cx(&m)) pow 2)) + norm(inv((w - Cx(&m)) pow 2))
        else &4 * inv(&m pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_EQ_EVENTUALLY THEN
    EXISTS_TAC `\m. &4 * inv(&m pow 2)` THEN CONJ_TAC THENL
     [EXISTS_TAC `M + 1` THEN
      SIMP_TAC[ARITH_RULE `M + 1 <= n ==> ~(n <= M)`];
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      SIMP_TAC[REAL_SUMMABLE_ZETA_INTEGER; LE_REFL]];
    X_GEN_TAC `m:num` THEN
    REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; GSYM complex_sub] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPEC `inv((w + Cx(&m)) pow 2)` NORM_POS_LE) THEN
      MP_TAC(ISPEC `inv((w - Cx(&m)) pow 2)` NORM_POS_LE) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * norm(w:complex) <= &m /\ ~(&m = &0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(m:num <= M)` THEN
      REWRITE_TAC[NOT_LE; GSYM REAL_OF_NUM_LT] THEN
      UNDISCH_TAC `&2 * norm(w:complex) + &1 <= &M` THEN
      MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`w:complex`; `Cx(&m)`] NORM_INV_SQUARE_SHIFT);
      MP_TAC(SPECL [`w:complex`; `--Cx(&m)`] NORM_INV_SQUARE_SHIFT)] THEN
    ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM; CX_INJ;
                    COMPLEX_NEG_EQ_0; GSYM complex_sub]]);;

let E2_ROWS_USUMS = prove
 (`!z. z IN upper_halfplane
       ==> ((\c. family_sum (:int)
                   (\d. inv((Cx(real_of_int c) * z +
                             Cx(real_of_int d)) pow 2)))
            family_sums (Cx(pi pow 2 / &3) * mf_e2 z)) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. family_sum (:int)
          (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2)) =
        family_sum (:int) (\d. e2aux z (c,d))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[E2_ROW_AUX] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ZSUM_UNIQUE THEN MATCH_MP_TAC USUM_ZSUM THEN
    REWRITE_TAC[INV_SQUARE_SHIFT_USUMMABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`; `e2aux z`] FAMILY_SUMS_FST) THEN
  ASM_SIMP_TAC[CROSS_UNIV; E2AUX_USUMMABLE; GSYM E2_VALUE_AUX] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[eisenstein2] THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
  ASM_SIMP_TAC[EISENSTEIN2_E2]);;

let USUMS_VSUM = prove
 (`!(k:B->bool) s (f:B->A->complex) l.
        FINITE k /\ (!i. i IN k ==> ((f i) family_sums (l i)) s)
        ==> ((\x. vsum k (\i. f i x)) family_sums (vsum k l)) s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:A->bool`; `{}:A->bool`; `\x:A. vec 0:complex`;
                   `vec 0:complex`] FAMILY_SUMS_SUPERSET) THEN
    REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`{}:A->bool`; `\x:A. vec 0:complex`] FAMILY_SUMS_FINITE)
    THEN
    REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES];
    MAP_EVERY X_GEN_TAC [`i:B`; `k:B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
    MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The transformation law of the weight 2 lattice sums, and their            *)
(* modularity when the total mass of the weight vanishes.                    *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eis2_saved_interface;;
