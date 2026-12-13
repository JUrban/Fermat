(* ========================================================================= *)
(* The Eisenstein space, part 2: constant terms at the cusps. Let N >= 1,    *)
(* chi a Dirichlet character mod N and k >= 3. A weight is a function F on   *)
(* Z^2 that is periodic mod N in both variables (latper), and its lattice    *)
(* sum is                                                                    *)
(*   L_F(z) = sum_{(m,n)} F(m,n) (m z + n)^-k     (latsum).                  *)
(* For F the indicator of a residue class this is the series G_k^v of level  *)
(* Gamma(N). Every lattice sum is in M_k(Gamma(N))                           *)
(* (LATSUM_MODULAR_FORM_GAMMAN), and it is in M_k(N,chi) when                *)
(* F(x A^-1) = chi(d_A) F(x) for all A in Gamma0(N)                          *)
(* (LATSUM_MODULAR_FORM_CHAR). Every f in M_k(N,chi) is such a lattice sum   *)
(* plus a cusp form (EISENSTEIN_PLUS_CUSP,                                   *)
(* MODULAR_FORM_CHAR_EISENSTEIN_CUSP), with a weight computed from the       *)
(* constant terms of f at all the cusps. Identifying these lattice sums with *)
(* the dilates of eischar is left to a later file.                           *)
(*                                                                           *)
(* Lattice sums. Row vectors act on the right (rowmul), and L_F | A = L_G    *)
(* with G(x) = F(x A^-1) (SLASH_LATSUM). The rows are evaluated by residues  *)
(* mod N and the Lipschitz formula, and a Lambert regrouping with bounded    *)
(* coefficients (LAMBERT_SERIES_GEN) gives the q_N-expansion                 *)
(* (LATSUM_QEXPANSION), with q_N = exp(2 pi i z/N),                          *)
(*   a(0) = sum_{n in Z} F(0,n) n^-k,                                        *)
(*   a(n) = C_k N^-k sum_{d | n} J(n/d,d) d^(k-1)   (n >= 1),                *)
(* where C_k = (-2 pi i)^k/(k-1)! and J(m,l) is the finite Fourier transform *)
(* in the second variable of F(m,s) + (-1)^k F(-m,-s). So the constant term  *)
(* of L_F | A for A = (a b; c d) is the sum over n of F(-n c, n a) n^-k      *)
(* (LATSUM_SLASH_QCOEFF_0).                                                  *)
(*                                                                           *)
(* Constant terms. For f in M_k(N,chi) and A in SL2(Z), cuspterm is the      *)
(* constant term of the q_N-expansion of f | A. It depends only on the first *)
(* column of A mod N (CUSPTERM_COLUMN): if the first columns agree, then     *)
(* A = C B T^x with C in Gamma(N) (GAMMAN_COLUMN), so f | A is a translate   *)
(* of f | B. Also cuspterm(-A) = (-1)^k cuspterm(A), and                     *)
(* cuspterm(A B) = chi(d_A) cuspterm(B) for A in Gamma0(N). So cuspval, the  *)
(* constant term at any A whose inverse has bottom row w mod N (invrow), is  *)
(* a periodic function of w with the same parity and equivariance            *)
(* (CUSPVAL_CONG, CUSPVAL_NEG, CUSPVAL_GAMMA0).                              *)
(*                                                                           *)
(* Moebius inversion. The weight is                                          *)
(*   cuspweight(w) = 1/2 sum_{m >= 1} mu(m) m^-k cuspval(m w),               *)
(* and the sum over n in Z of cuspweight(n w) n^-k is cuspval(w)             *)
(* (CUSPWEIGHT_SUM), by MOBIUS_SERIES_INVERSION and the parity of cuspval.   *)
(* Hence f - L_F has constant term 0 at every cusp.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 61 theorems of this file are kept.   *)

needs "FLT/mf_eisspace.ml";;
let mf_eisconst_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Lattice sums with a weight that is periodic mod N, and their slashes.     *)
(* ------------------------------------------------------------------------- *)

let latsum = new_definition
 `latsum k (wt:int#int->complex) z =
    family_sum (:int#int)
         (\x. wt x * inv((Cx(real_of_int(FST x)) * z +
                         Cx(real_of_int(SND x))) pow k))`;;

let rowmul = new_definition
 `rowmul (x:int#int) (A:mat2) =
    FST x * A$1$1 + SND x * A$2$1,FST x * A$1$2 + SND x * A$2$2`;;

let ROWMUL_ADJ = prove
 (`!x A. ring_matrix_det integer_ring A = &1
         ==> rowmul (rowmul x A) (mat2_adj A) = x /\
             rowmul (rowmul x (mat2_adj A)) A = x`,
  REWRITE_TAC[FORALL_PAIR_THM; FORALL_MAT2; rowmul; mat2_adj;
              INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT; FST; SND; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The q_N-expansion of a lattice sum with a periodic weight: rows by        *)
(* residues mod N and Lipschitz, and a Lambert regrouping.                   *)
(* ------------------------------------------------------------------------- *)

let dsiggen = new_definition
 `dsiggen (c:num->num->complex) j n =
    vsum {d | d divides n} (\d. c (n DIV d) d * Cx(&d) pow j)`;;

let LAMBERT_FIBRE_GEN = prove
 (`!c j q N.
        ~(N = 0)
        ==> family_sum
            {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}
                 (\x. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                      q pow (FST x * SND x)) =
            dsiggen c j N * q pow N`,
  REPEAT STRIP_TAC THEN SIMP_TAC[FAMILY_SUM_FINITE; FINITE_LAMBERT_FIBRE] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}
         (\x. (c (N DIV SND x) (SND x) * Cx(&(SND x)) pow j) *
              q pow N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `N DIV b = a` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_LAMBERT_FIBRE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[dsiggen] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP LAMBERT_FIBRE_IMAGE th)]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_LAMBERT_FIBRE] THEN MESON_TAC[LAMBERT_FIBRE_INJ];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]]);;

let LAMBERT_SERIES_GEN = prove
 (`!c j q C.
        (!m l. norm(c m l:complex) <= C) /\ norm q < &1
        ==> ?L. ((\N. dsiggen c j N * q pow N) sums L) (from 1) /\
                ((\n. infsum (from 1)
                        (\m. c n m * Cx(&m) pow j * (q pow n) pow m))
                 sums L) (from 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ww = \x:num#num. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                    q pow (FST x * SND x)` THEN
  SUBGOAL_THEN `family_summable (from 1 CROSS from 1) (ww:num#num->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ww" THEN MATCH_MP_TAC USUMMABLE_NORM_LE THEN
    EXISTS_TAC `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)` THEN
    EXISTS_TAC `C:real` THEN ASM_SIMP_TAC[LAMBERT_USUMMABLE] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC] THEN
  EXISTS_TAC `family_sum (from 1 CROSS from 1) (ww:num#num->complex)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
      `ww:num#num->complex`] FAMILY_SUMS_PARTITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
      ASM_SIMP_TAC[NUM_LE_MULT_L];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    EXPAND_TAC "ww" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LAMBERT_FIBRE_GEN THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`from 1`; `from 1`; `ww:num#num->complex`] FAMILY_SUMS_FST)
    THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`from 1`; `from 1`; `ww:num#num->complex`; `n:num`]
      FAMILY_SUMMABLE_ROW) THEN
    ASM_REWRITE_TAC[IN_FROM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP USUM_SERIES) THEN
    EXPAND_TAC "ww" THEN REWRITE_TAC[FST; SND; COMPLEX_POW_POW]]);;

let NORM_QNOME_LT = prove
 (`!N z. ~(N = 0) /\ z IN upper_halfplane ==> norm(nome (&N) z) < &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&N`; `z:complex`] QNOME_IN_BALL) THEN
  ASM_REWRITE_TAC[IN_BALL_CX0; REAL_OF_NUM_LT] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every modular form of weight k >= 3 with character is a lattice sum with  *)
(* a periodic, equivariant weight plus a cusp form.                          *)
(* ------------------------------------------------------------------------- *)

let SLASH_SUB = prove
 (`!k A f g. modular_slash (&k) A (\z. f z - g z) =
  \z. modular_slash (&k) A f z - modular_slash (&k) A g z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;
the_interface := mf_eisconst_saved_interface;;
