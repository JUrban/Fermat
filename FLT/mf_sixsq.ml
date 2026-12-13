(* ========================================================================= *)
(* Lemmas for Jacobi's six-squares formula. chi4 = chi_{-4}, a primitive     *)
(* character mod 4 (CHI4_PRIMCHAR). E_k^(psi,xi) = eischar k u v psi xi of   *)
(* mf_eischar.ml. The file needs both the main and the theta chain.          *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 17 theorems of this file are kept.   *)

needs "FLT/mf_jexpansion.ml";;
needs "100/sqrt.ml";;
needs "FLT/mf_thetaeta.ml";;
let mf_sixsq_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The character chi4 = chi_{-4} and the trivial character mod 1.            *)
(* ------------------------------------------------------------------------- *)

let chi4 = new_definition
 `chi4 n = if n MOD 4 = 1 then Cx(&1)
           else if n MOD 4 = 3 then --Cx(&1) else Cx(&0)`;;

let CHI4_MOD = prove
 (`!n. chi4 n = chi4 (n MOD 4)`,
  REWRITE_TAC[chi4; MOD_MOD_REFL]);;

let CHI4_VALUES = prove
 (`chi4 0 = Cx(&0) /\ chi4 1 = Cx(&1) /\ chi4 2 = Cx(&0) /\
   chi4 3 = --Cx(&1)`,
  REWRITE_TAC[chi4] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let ODD_MOD_4 = prove
 (`!n. ODD n <=> n MOD 4 = 1 \/ n MOD 4 = 3`,
  GEN_TAC THEN REWRITE_TAC[ODD_MOD] THEN
  SUBGOAL_THEN `n MOD 2 = (n MOD 4) MOD 2` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `2`; `2`] MOD_MOD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `4`] MOD_LT_EQ) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`n MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

let COPRIME_4 = prove
 (`!n. coprime(n,4) <=> ODD n`,
  GEN_TAC THEN SUBGOAL_THEN `4 = 2 EXP 2` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[COPRIME_REXP; COPRIME_2; ARITH_EQ]]);;

let CHI4_DIRICHLET = prove
 (`dirichlet_character 4 chi4`,
  REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[CHI4_MOD] THEN
    SUBGOAL_THEN `n + 4 = 1 * 4 + n` SUBST1_TAC THENL
     [ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]];
    GEN_TAC THEN REWRITE_TAC[COPRIME_4; ODD_MOD_4; chi4] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CHI4_MOD] THEN
    SUBGOAL_THEN `(m * n) MOD 4 = (m MOD 4 * n MOD 4) MOD 4` SUBST1_TAC
    THENL [REWRITE_TAC[MOD_MULT_MOD2]; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `4`] MOD_LT_EQ) THEN
    MP_TAC(SPECL [`m:num`; `4`] MOD_LT_EQ) THEN REWRITE_TAC[ARITH_EQ] THEN
    SPEC_TAC(`n MOD 4`,`s:num`) THEN SPEC_TAC(`m MOD 4`,`r:num`) THEN
    REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[CHI4_VALUES] THEN CONV_TAC COMPLEX_RING]);;

let CHI4_PRIMCHAR = prove
 (`primchar 4 chi4`,
  REWRITE_TAC[primchar; CHI4_DIRICHLET] THEN X_GEN_TAC `d:num` THEN
  STRIP_TAC THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[COPRIME_4; CHI4_VALUES; GSYM CX_NEG; CX_INJ; ARITH] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `d = 1 \/ d = 2` MP_TAC THENL
   [UNDISCH_TAC `d divides 4` THEN UNDISCH_TAC `d < 4` THEN
    SPEC_TAC(`d:num`,`d:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[ARITH];
    STRIP_TAC THEN ASM_REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* E_3^(1,chi4) and E_3^(chi4,1).                                            *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_sixsq_saved_interface;;
