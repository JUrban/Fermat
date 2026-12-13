(* ========================================================================= *)
(* Weight 2 Eisenstein series, part 3: the basis of M_2(N,chi) modulo        *)
(* S_2(N,chi) and the dimensions. With [P] = 1 for chi principal (chi(a) = 1 *)
(* for a coprime to N) and 0 otherwise,                                      *)
(*   dim M_2(N,chi) + [P] = #(eisadm 2 N chi) + dim S_2(N,chi)               *)
(*   dim M_2(Gamma0(N)) + 1 = sum_(d|N) phi(gcd(d,N/d)) + dim S_2(Gamma0(N)) *)
(* (FDIM_MODULAR_FORM_CHAR_2, FDIM_MODULAR_FORM_GAMMA0_2), so the weight 2   *)
(* Eisenstein space of Gamma0(N) has dimension (number of cusps) - 1. An     *)
(* explicit basis modulo S_2(N,chi) is eis2fam q over q in eis2adm N chi,    *)
(* the admissible quintuples q = (u,v,t,psi,xi) other than (1,1,1,1,1):      *)
(* eis2fam q z = eischar2 u v psi xi (t z) for (u,v) other than (1,1), and   *)
(* eis2fam q = e2level t, that is E_2(z) - t E_2(t z), for u = v = 1         *)
(* (EISENSTEIN2_SPAN, EIS2FAM_INDEP_MOD_CUSP, EISENSTEIN2_BASIS,             *)
(* EISENSTEIN2_DECOMPOSITION; for Gamma0(N) EISENSTEIN2_BASIS_GAMMA0 and     *)
(* CARD_EIS2ADM_CHI_0).                                                      *)
(*                                                                           *)
(* Linear algebra. A finite family that spans an fspace modulo a subspace    *)
(* with a basis gives an upper bound for the dimension                       *)
(* (FAMILY_SPAN_MOD_FDIMLE), and if it is independent modulo the subspace,   *)
(* the basis of the subspace extends to a basis (FAMILY_MOD_FBASIS). A       *)
(* spanning family that is no larger than an independent one is independent  *)
(* (FAMILY_INDEP_MOD_OF_SPAN).                                               *)
(*                                                                           *)
(* Constant terms. For k = 2 the Hecke bound does not separate the           *)
(* Eisenstein series from the cusp forms, so the constant terms at the cusps *)
(* are used. The constant-term functions (cuspfun k N chi lam) are periodic  *)
(* mod N, zero off the bottom rows of inverses of SL2(Z) matrices, of parity *)
(* (-1)^k and Gamma0(N) equivariant with chi. For f in M_k(N,chi),           *)
(* cuspval k N f is one (CUSPVAL_CUSPFUN), linear in f (CUSPVAL_VSUM), and 0 *)
(* exactly for cusp forms (CUSP_FORM_CHAR_CUSPVAL). With the Moebius weights *)
(* mobwt k lam, latsum k (mobwt k lam) for k >= 3 and                        *)
(* latsum2 N (mobwt 2 lam) when the sum of lam over the residues (cuspsum)   *)
(* is 0 are modular with cuspval lam (LATSUM_MOBWT, LATSUM2_MOBWT). For chi  *)
(* not principal that sum is always 0 (CUSPFUN_SUM_ZERO).                    *)
(*                                                                           *)
(* Transfer from weight 4. Weights 2 and 4 have the same constant-term       *)
(* functions (CUSPFUN_2_4), and in weight 4 those of the admissible dilates  *)
(* eisdil 4 i are independent and span (EIS4_CUSPVAL_INDEP, CUSPFUN4_SPAN).  *)
(* For chi principal one of them has nonzero sum (EIS4_CUSPSUM_NZ), and      *)
(* subtracting multiples of it gives a basis of the functions with sum 0     *)
(* (EIS2_CUSPFUN_BASIS). Their weight 2 lattice sums form a basis of         *)
(* M_2(N,chi) modulo S_2(N,chi) (EISENSTEIN2_SPACE).                         *)
(*                                                                           *)
(* The explicit basis. The dilates are in M_2(N,chi)                         *)
(* (EISCHAR2_DILATE_MODULAR_FORM, E2LEVEL_MODULAR_FORM_CHAR),                *)
(* eischar2 1 1 psi xi = -E_2/24 for the trivial characters                  *)
(* (EISCHAR2_TRIVIAL), and a E_2 + c in M_2(N,chi) forces a = c = 0          *)
(* (E2_NOT_MODULAR). The coefficient comparison of mf_eisbasis.ml for k = 2  *)
(* expresses a mass-zero equivariant lattice sum as a combination of the     *)
(* eischar2 dilates plus a constant (LATSUM2_JEXPANSION). Writing            *)
(* E_2(t z) = (E_2(z) - e2level t z)/t for the trivial pairs and regrouping, *)
(* it is a combination of the eis2fam q plus a E_2 + c, so a = c = 0         *)
(* (EIS2_REGROUP, LATSUM2_EISENSTEIN). The family eis2fam has the size of    *)
(* the basis of EISENSTEIN2_SPACE (CARD_EIS2ADM), so it is independent       *)
(* modulo S_2(N,chi).                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 76 theorems of this file is kept.    *)

needs "FLT/mf_eis2char.ml";;
let mf_eis2basis_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Weight 2 dilates: modularity at level N and q-expansions, E_2 (t z) and   *)
(* E_2(z) - t E_2(t z) at level N, and the non-modularity of E_2.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_CHAR_DILATE_LIFT = prove
 (`!k N0 N d chi0 chi f.
        ~(N0 = 0) /\ ~(N = 0) /\ ~(d = 0) /\ (N0 * d) divides N /\
        dirichlet_character N0 chi0 /\
        (!a. coprime(a,N) ==> chi a = chi0 a) /\
        modular_form_char k N0 chi0 f
        ==> modular_form_char k N chi (\z. f(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(SPEC `k:num` SLASH_DILATE)] THEN
  ABBREV_TAC `(X:mat2) = (ring_mat2 (&d) (&0) (&0) (&1):mat2)` THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (X:mat2)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `modular_form_char k N0 chi0 f` THEN
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 (N0 * d)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_MONO; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`N0:num`; `d:num`; `A:mat2`] GAMMA0_DILATE_CONJ_D) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
        &0 < ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SL2Z_DET_POS; GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `modular_slash (&k) X
         (\w. chi0 (num_of_int (((B:mat2)$2$2) rem &N0)) *
          (f:complex->complex) w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SLASH_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `N0:num`; `chi0:num->complex`; `(A:mat2)$2$2`]
      ZCHAR_DIVISOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(N0 * d) divides N` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    MP_TAC(SPECL [`k:num`; `X:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The basis of the weight 2 Eisenstein space: span, independence modulo     *)
(* cusp forms and the decomposition, with the count for Gamma0(N).           *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eis2basis_saved_interface;;
