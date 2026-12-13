(* ========================================================================= *)
(* Diamond pullbacks on the q-expansion function field of Gamma_H(M): which  *)
(* elements of Gamma_0(M) act trivially.                                     *)
(*                                                                           *)
(* A diamond pullback (is_diamond_pullback_mod_l k M H rho,                  *)
(* FLT/xhdrdiamondfrob.ml) sends the ratio of the reductions of f|gm, g|gm   *)
(* to the ratio of the reductions of f, g, for forms f, g on Gamma_H(M) with *)
(* integral q-expansions and gm in Gamma_0(M).                               *)
(*                                                                           *)
(*   EXISTS_INT_SERIES_C_MUL_NE_SLASH_OF_GAMMA0_UNITS_NOT_MEM   for gm in    *)
(*       Gamma_0(M) whose lower right entry is not +-h (mod M), h in H,      *)
(*       there are forms f, g on Gamma_H(M) with integral q-expansions such  *)
(*       that f|gm, g|gm have integral q-expansions and the cross products   *)
(*       of the reductions differ over every field. This is                  *)
(*       EXISTS_INT_SERIES_C_MUL_NE_OF_GAMMA0_UNITS_NOT_MEM                  *)
(*       (FLT/modcurve_gamma0unitsfaith.ml) with the slashes themselves in   *)
(*       the place of constant multiples of them; the proof is the same.     *)
(*   ZMOD_UNIT_SUBGROUP_RESIDUES, GAMMAH_RESIDUES_EQ   a subgroup of the     *)
(*       units mod M given by representatives may be replaced by its set of  *)
(*       residues below M.                                                   *)
(*   DIAMOND_PULLBACK_SEPARATION   a pullback for H0 that fixes the field    *)
(*       of Gamma_H(M), H above H0, comes from a matrix with lower right     *)
(*       entry in +-H.                                                       *)
(*   DIAMOND_PULLBACK_FIXES_SUBFIELD   the pullback by gm fixes the field    *)
(*       of every group that contains Gamma_H(M) and gm.                     *)
(*   DIAMOND_PULLBACK_NEG_ID, DIAMOND_PULLBACK_EQ_I   the pullbacks by -1    *)
(*       and by the matrices with lower right entry in +-H are the identity. *)
(*   DIAMOND_PULLBACK_APPLY_EQ_ONE_IFF   the main statement: rho gm = I if   *)
(*       and only if the lower right entry of gm lies in +-H modulo M.       *)
(* ========================================================================= *)

let mg_dia_sep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/mf_dazlevel.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_frobplaces.ml";;
needs "FLT/modcurve_qexpfrobplace.ml";;
needs "FLT/modcurve_qexparithfrob.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/ecdivpoly.ml";;
needs "FLT/ecedsnet.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ecdivtors.ml";;
needs "FLT/ecdivdeg.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/mf_fldefs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_charlplace.ml";;
needs "FLT/ecssjperfect.ml";;
needs "Library/agm.ml";;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := true;;

let mg_dia_sep_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The separating forms with the slashes themselves.                         *)
(* ------------------------------------------------------------------------- *)

let EXISTS_INT_SERIES_C_MUL_NE_SLASH_OF_GAMMA0_UNITS_NOT_MEM = prove
 (`!(k:A ring) M (H:num->bool) R.
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!j. j IN H ==> j < M) /\ R IN congruence_subgroup_0 M /\
     ~(?h. h IN H /\
           ((R$2$2 == &h) (mod &M) \/ (R$2$2 == -- &h) (mod &M)))
     ==> ?w f r f1 g1 (pf:(1->num)->int) pg pf1 pg1.
           modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) r /\
           modular_form w (gammaH M H) f1 /\
           modular_form w (gammaH M H) g1 /\
           is_integral_qexp f pf /\ is_integral_qexp r pg /\
           is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
           (!z. z IN upper_halfplane ==> f1 z = modular_slash (&w) R f z) /\
           (!z. z IN upper_halfplane ==> g1 z = modular_slash (&w) R r z) /\
           ~(int_series_c k pg = ring_0(laurent_field k)) /\
           ~(int_series_c k pg1 = ring_0(laurent_field k)) /\
           ~(ring_mul (laurent_field k) (int_series_c k pf)
               (int_series_c k pg1) =
             ring_mul (laurent_field k) (int_series_c k pg)
               (int_series_c k pf1))`,
  let g0u_sign = prove
 (`!c m J d L Q D:int.
     (c * d * J == &1) (mod m)
     ==> (J * Q == &1) (mod m)
     ==> (d == D) (mod m)
     ==> ~((D == L) (mod m) \/ (D == --L) (mod m))
     ==> (Q == L) (mod m) \/ (Q == --L) (mod m)
     ==> ~((&1 == c) (mod m)) /\ ~((&1 == --c) (mod m))`,
  let l1 = INTEGER_RULE
   `!c m J d Q D:int. (c * d * J == &1) (mod m) /\ (J * Q == &1) (mod m) /\
       (d == D) (mod m) /\ (&1 == c) (mod m) ==> (D == Q) (mod m)`
  and l2 = INTEGER_RULE
   `!c m J d Q D:int. (c * d * J == &1) (mod m) /\ (J * Q == &1) (mod m) /\
       (d == D) (mod m) /\ (&1 == --c) (mod m) ==> (D == --Q) (mod m)`
  and l3 = INTEGER_RULE
   `!m Q L D:int.
       ((D == Q) (mod m) /\ (Q == L) (mod m) ==> (D == L) (mod m)) /\
       ((D == Q) (mod m) /\ (Q == --L) (mod m) ==> (D == --L) (mod m)) /\
       ((D == --Q) (mod m) /\ (Q == L) (mod m) ==> (D == --L) (mod m)) /\
       ((D == --Q) (mod m) /\ (Q == --L) (mod m) ==> (D == L) (mod m))` in
  MESON_TAC[l1; l2; l3]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hd" o check (is_neg o concl)) THEN
SUBGOAL_THEN `3 <= M` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `R:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "hd" (MP_TAC o SPEC `1` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
      [zmod_unit_subgroup] th)]) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `M = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(((R:mat2)$2$2 == &1) (mod &1))` THEN
      REWRITE_TAC[INTEGER_RULE `!x y:int. (x == y) (mod &1)`];
      ALL_TAC] THEN
    ASM_CASES_TAC `M = 2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `num_of_int((R:mat2)$2$2 rem &2) = 1` ASSUME_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `n < 2 /\ ~(n = 0) ==> n = 1`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `coprime(num_of_int((R:mat2)$2$2 rem &2),2)` THEN
        ASM_REWRITE_TAC[COPRIME_0] THEN ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `(&(num_of_int((R:mat2)$2$2 rem &2)) == R$2$2) (mod &2)` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
      ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
MP_TAC(SPECL [`M:num`; `4`] GAMMA1_EISENSTEIN_INTEGRAL_QEXP_SLASH) THEN
  ASM_REWRITE_TAC[ARITH] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `G:int->complex->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "Gm") (CONJUNCTS_THEN2 (LABEL_TAC "Gc")
      (CONJUNCTS_THEN2 (LABEL_TAC "Gq") (LABEL_TAC "Gs"))))) THEN
  ABBREV_TAC `Ap = {j | j < M /\ ?h. h IN H /\
     ((&j:int == &h) (mod &M) \/ (&j:int == -- &h) (mod &M))}` THEN
  SUBGOAL_THEN `zmod_unit_subgroup M Ap` (LABEL_TAC "Apz") THENL
   [EXPAND_TAC "Ap" THEN MATCH_MP_TAC ZMOD_UNIT_SUBGROUP_PLUS_MINUS THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN (Ap:num->bool) ==> j < M` (LABEL_TAC "Apl") THENL
   [EXPAND_TAC "Ap" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Ap:num->bool)` (LABEL_TAC "Apf") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < M}` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `gammaH M H SUBSET gammaH M Ap` (LABEL_TAC "Hsub") THENL
   [EXPAND_TAC "Ap" THEN REWRITE_TAC[gammaH; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:mat2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h:num` THEN ASM_SIMP_TAC[] THEN EXISTS_TAC `h:num` THEN
    ASM_REWRITE_TAC[INT_CONG_REFL]; ALL_TAC] THEN
SUBGOAL_THEN
   `!t Q z. Q IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> modular_slash (&4) Q ((G:int->complex->complex)
                                        (&(t EXP (phi M - 1)))) z =
                G (&(((t * num_of_int(Q$2$2 rem &M)) MOD M) EXP
                     (phi M - 1))) z`
  (LABEL_TAC "hs") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Gs" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_THM_TAC THEN USE_THEN "Gc" MATCH_MP_TAC THEN
    MP_TAC(SPECL [`M:num`; `Q:mat2`] GAMMA0_MAT2_A_CONG_D_RESIDUE_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`num_of_int((Q:mat2)$2$2 rem &M)`,`d0:num`) THEN GEN_TAC THEN
    SPEC_TAC(`(Q:mat2)$1$1`,`a:int`) THEN GEN_TAC THEN
    SUBGOAL_THEN
     `(&(((t * d0) MOD M) EXP (phi M - 1)):int ==
       &(t EXP (phi M - 1)) * &(d0 EXP (phi M - 1))) (mod &M)`
    MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent; GSYM MULT_EXP] THEN
      MATCH_MP_TAC CONG_EXP THEN REWRITE_TAC[CONG_LMOD; CONG_REFL];
      ALL_TAC] THEN
    SPEC_TAC(`&(t EXP (phi M - 1)):int`,`x:int`) THEN
    SPEC_TAC(`&(d0 EXP (phi M - 1)):int`,`y:int`) THEN
    SPEC_TAC(`&(((t * d0) MOD M) EXP (phi M - 1)):int`,`u:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
MP_TAC(ISPECL [`M:num`; `Ap:num->bool`; `4`;
    `\t. (G:int->complex->complex) (&(t EXP (phi M - 1)))`]
    GAMMAH_FAMILY_VSUM_SLASH_GAMMA0) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->complex->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "Vm") (CONJUNCTS_THEN2 (LABEL_TAC "Vv")
      (LABEL_TAC "Vs")))) THEN
  ABBREV_TAC `pE = \c:int. \i:1->num.
     if i one = 0 then &0
     else isum {m | m divides i one /\ (&(i one DIV m) == c) (mod &M)}
               (\m. &m pow 3) +
          isum {m | m divides i one /\ (&(i one DIV m) == --c) (mod &M)}
               (\m. &m pow 3)` THEN
  SUBGOAL_THEN
   `!c. ~((c == &0) (mod &M))
        ==> is_integral_qexp ((G:int->complex->complex) c) (pE c)`
  (LABEL_TAC "Gq2") THENL
   [EXPAND_TAC "pE" THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    USE_THEN "Gq" (ACCEPT_TAC o
      REWRITE_RULE[INT_REDUCE_CONV `(-- &1:int) pow 4`; INT_MUL_LID]);
    ALL_TAC] THEN
SUBGOAL_THEN
   `!c c'. (c == c') (mod &M) \/ (c == --c') (mod &M)
           ==> (pE:int->(1->num)->int) c = pE c'`
  (LABEL_TAC "pEs") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "pE" THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:1->num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [SUBGOAL_THEN
       `!x:int. ((x == c) (mod &M) <=> (x == c') (mod &M)) /\
                ((x == --c) (mod &M) <=> (x == --c') (mod &M))`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `(c:int == c') (mod &M)` THEN CONV_TAC INTEGER_RULE;
      SUBGOAL_THEN
       `!x:int. ((x == c) (mod &M) <=> (x == --c') (mod &M)) /\
                ((x == --c) (mod &M) <=> (x == c') (mod &M))`
       (fun th -> REWRITE_TAC[th] THEN MATCH_ACCEPT_TAC INT_ADD_SYM) THEN
      UNDISCH_TAC `(c:int == --c') (mod &M)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (pE:int->(1->num)->int) c (\i. 1) =
        (if (&1 == c) (mod &M) then &1 else &0) +
        (if (&1 == --c) (mod &M) then &1 else &0)`
  (LABEL_TAC "pE1") THENL
   [GEN_TAC THEN EXPAND_TAC "pE" THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ARITH_RULE `~(1 = 0)`; DIVIDES_ONE] THEN
    SUBGOAL_THEN `!P. {m:num | m = 1 /\ P m} = if P 1 then {1} else {}`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[DIV_1] THEN BINOP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[ISUM_SING; ISUM_CLAUSES; INT_POW_ONE];
    ALL_TAC] THEN
SUBGOAL_THEN `~((&1:int == &0) (mod &M))` (LABEL_TAC "n10") THENL
   [REWRITE_TAC[GSYM num_congruent] THEN
    REWRITE_TAC[NUMBER_RULE `(1 == 0) (mod n) <=> n divides 1`;
                DIVIDES_ONE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. coprime(x,M)
        ==> (&((x MOD M) EXP (phi M - 1)) * &x == &1:int) (mod &M)`
  (LABEL_TAC "Cx") THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x MOD M`; `M:num`] FERMAT_LITTLE) THEN
    ASM_REWRITE_TAC[COPRIME_LMOD] THEN
    SUBGOAL_THEN
     `(x MOD M) EXP phi M = (x MOD M) * (x MOD M) EXP (phi M - 1)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `M:num` PHI_LOWERBOUND_1_STRONG) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[GSYM(CONJUNCT2 EXP); ARITH_RULE `1 <= n ==> SUC(n - 1) = n`];
      ALL_TAC] THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    SUBGOAL_THEN `(&(x MOD M):int == &x) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[GSYM num_congruent; CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
    SPEC_TAC(`&((x MOD M) EXP (phi M - 1)):int`,`y:int`) THEN
    SPEC_TAC(`&(x MOD M):int`,`u:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN (Ap:num->bool) ==> coprime(j,M)`
  (LABEL_TAC "Apc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "Apz" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent] THEN
    MESON_TAC[NUMBER_RULE `(j * b == 1) (mod M) ==> coprime(j,M)`];
    ALL_TAC] THEN
SUBGOAL_THEN `!j. j IN Ap ==> ~(2 * j = M) /\ M - j IN Ap`
  (LABEL_TAC "Hc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(j:num,M) /\ j < M` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `coprime(j:num,M)` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COPRIME_RMUL; COPRIME_REFL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `coprime(0,M)` THEN
      REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `j IN (Ap:num->bool)` THEN EXPAND_TAC "Ap" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `h:num` THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    UNDISCH_TAC `(&j:int == &h) (mod &M) \/ (&j:int == -- &h) (mod &M)` THEN
    DISCH_THEN DISJ_CASES_TAC THENL [DISJ2_TAC; DISJ1_TAC] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
SUBGOAL_THEN
   `!t j. coprime(t,M) /\ j IN Ap
          ==> (&(((t * (M - j)) MOD M) EXP (phi M - 1)) ==
               --(&(((t * j) MOD M) EXP (phi M - 1))):int) (mod &M)`
  (LABEL_TAC "Hn") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(t * j:num,M) /\ coprime(t * (M - j),M) /\ j < M`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    SUBGOAL_THEN `&(M - j):int = &M - &j` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE]; ALL_TAC] THEN
    USE_THEN "Cx" (MP_TAC o SPEC `t * j:num`) THEN
    USE_THEN "Cx" (MP_TAC o SPEC `t * (M - j):num`) THEN
    REWRITE_TAC[ASSUME `coprime(t * j:num,M)`;
                ASSUME `coprime(t * (M - j:num),M)`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; ASSUME `&(M - j):int = &M - &j`] THEN
    SPEC_TAC(`&(((t * (M - j)) MOD M) EXP (phi M - 1)):int`,`a:int`) THEN
    SPEC_TAC(`&(((t * j) MOD M) EXP (phi M - 1)):int`,`b:int`) THEN
    REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC(INTEGER_RULE
     `!a b t j m:int. (a * (t * (m - j)) == &1) (mod m)
                      ==> (b * (t * j) == &1) (mod m) ==> (a == --b) (mod m)`);
    ALL_TAC] THEN
SUBGOAL_THEN
   `!t. coprime(t,M)
        ==> is_integral_qexp (\z. Cx(inv(&2)) * (W:num->complex->complex) t z)
              (\i. isum {j | j IN Ap /\ 2 * j < M}
                     (\j. (pE:int->(1->num)->int)
                            (&(((t * j) MOD M) EXP (phi M - 1))) i))`
  (LABEL_TAC "Vq") THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. j IN Ap
          ==> qcoefficient (&1) ((G:int->complex->complex)
                            (&(((t * j) MOD M) EXP (phi M - 1)))) =
              (\n. Cx(real_of_int((pE:int->(1->num)->int)
                     (&(((t * j) MOD M) EXP (phi M - 1))) (\i. n))))`
    (LABEL_TAC "qj") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `coprime(t * j:num,M)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[COPRIME_LMUL]; ALL_TAC] THEN
      USE_THEN "Gq2"
        (MP_TAC o SPEC `&(((t * j) MOD M) EXP (phi M - 1)):int`) THEN
      ANTS_TAC THENL
       [DISCH_TAC THEN USE_THEN "n10" MP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(INTEGER_RULE
         `!x c m:int. (c == &0) (mod m) /\ (c * x == &1) (mod m)
                      ==> (&1 == &0) (mod m)`) THEN
        EXISTS_TAC `&(t * j):int` THEN
        EXISTS_TAC `&(((t * j) MOD M) EXP (phi M - 1)):int` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        USE_THEN "Cx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[FUN_EQ_THM; th])];
      ALL_TAC] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN X_GEN_TAC `n:num` THEN
    USE_THEN "Vv" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; ASSUME `FINITE (Ap:num->bool)`] THEN
    MP_TAC(ISPECL
     [`\j. (G:int->complex->complex) (&(((t * j) MOD M) EXP (phi M - 1)))`;
      `\j:num. Cx(inv(&2))`; `Ap:num->bool`] QCOEFF_VSUM_QEXP1) THEN
    REWRITE_TAC[ASSUME `FINITE (Ap:num->bool)`] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`4`; `congruence_subgroup_1 M`] THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
      USE_THEN "Gm" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `vsum Ap (\j. Cx(inv(&2)) * qcoefficient (&1) ((G:int->complex->complex)
                     (&(((t * j) MOD M) EXP (phi M - 1)))) n) =
      vsum Ap (\j. Cx(inv(&2) * real_of_int((pE:int->(1->num)->int)
                     (&(((t * j) MOD M) EXP (phi M - 1))) (\i. n))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "qj" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `j IN (Ap:num->bool)`)]) THEN
      REWRITE_TAC[CX_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_CX; CX_INJ; SUM_LMUL; GSYM int_isum] THEN
    MP_TAC(ISPECL [`M:num`; `Ap:num->bool`;
      `\j. (pE:int->(1->num)->int) (&(((t * j) MOD M) EXP (phi M - 1)))
             (\i. n)`] ISUM_PAIRED_COMPLEMENT_EVEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ASSUME `FINITE (Ap:num->bool)`] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "Apl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "Hc" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `j IN (Ap:num->bool)`)]);
        USE_THEN "Hc" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `j IN (Ap:num->bool)`)]);
        REWRITE_TAC[] THEN AP_THM_TAC THEN USE_THEN "pEs" MATCH_MP_TAC THEN
        DISJ2_TAC THEN USE_THEN "Hn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_mul_th; int_of_num_th] THEN
      MATCH_ACCEPT_TAC(REAL_FIELD `!x:real. inv(&2) * &2 * x = x`)];
    ALL_TAC] THEN
SUBGOAL_THEN
   `isum {j | j IN Ap /\ 2 * j < M}
      (\j. (pE:int->(1->num)->int)
             (&(((num_of_int((R:mat2)$2$2 rem &M) * j) MOD M) EXP (phi M - 1)))
             (\i. 1)) = &0`
  (LABEL_TAC "P0") THENL
   [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "pE1" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`M:num`; `R:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`num_of_int((R:mat2)$2$2 rem &M)`,`d0:num`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(d0 * j:num,M)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    USE_THEN "Cx" (MP_TAC o SPEC `d0 * j:num`) THEN
    REWRITE_TAC[ASSUME `coprime(d0 * j:num,M)`; GSYM INT_OF_NUM_MUL] THEN
    SPEC_TAC(`&(((d0 * j) MOD M) EXP (phi M - 1)):int`,`c:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((&1:int == c) (mod &M)) /\ ~((&1:int == --c) (mod &M))`
     (fun th -> REWRITE_TAC[th; INT_ADD_LID]) THEN
    USE_THEN "Apz" (MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `b IN (Ap:num->bool)` THEN EXPAND_TAC "Ap" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num` MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "hd" (MP_TAC o SPEC `h:num` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    REWRITE_TAC[ASSUME `(h:num) IN H`] THEN
    UNDISCH_TAC `(&d0 == (R:mat2)$2$2) (mod &M)` THEN
    UNDISCH_TAC `(&j * &b == &1:int) (mod &M)` THEN
    UNDISCH_TAC `(c * &d0 * &j == &1:int) (mod &M)` THEN
    SPEC_TAC(`(R:mat2)$2$2`,`D:int`) THEN SPEC_TAC(`&b:int`,`Q:int`) THEN
    SPEC_TAC(`&h:int`,`L:int`) THEN SPEC_TAC(`&d0:int`,`d:int`) THEN
    SPEC_TAC(`&j:int`,`J:int`) THEN SPEC_TAC(`&M:int`,`m:int`) THEN
    ACCEPT_TAC(SPEC `c:int` g0u_sign);
    ALL_TAC] THEN
SUBGOAL_THEN
   `isum {j | j IN Ap /\ 2 * j < M}
      (\j. (pE:int->(1->num)->int)
             (&(((1 * j) MOD M) EXP (phi M - 1))) (\i. 1)) = &1`
  (LABEL_TAC "P1") THENL
   [SUBGOAL_THEN
     `isum {j | j IN Ap /\ 2 * j < M}
        (\j. (pE:int->(1->num)->int)
               (&(((1 * j) MOD M) EXP (phi M - 1))) (\i. 1)) =
      isum {j | j IN Ap /\ 2 * j < M} (\j. if j = 1 then &1 else &0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "pE1" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `coprime(1 * j,M) /\ j < M` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "Cx" (MP_TAC o SPEC `1 * j`) THEN
      REWRITE_TAC[ASSUME `coprime(1 * j,M)`] THEN
      SPEC_TAC(`&(((1 * j) MOD M) EXP (phi M - 1)):int`,`c:int`) THEN
      GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `((&1:int == c) (mod &M) <=> j = 1) /\ ~((&1:int == --c) (mod &M))`
       (fun th -> REWRITE_TAC[th; INT_ADD_RID]) THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `(&j:int == &1) (mod &M)` THEN CONJ_TAC THENL
         [UNDISCH_TAC `(c * &j == &1:int) (mod &M)` THEN CONV_TAC INTEGER_RULE;
          REWRITE_TAC[GSYM num_congruent; CONG] THEN
          ASM_SIMP_TAC[MOD_LT; ARITH_RULE `3 <= M ==> 1 < M`]];
        DISCH_TAC THEN SUBGOAL_THEN `(&M:int) divides (&j + &1)` MP_TAC THENL
         [UNDISCH_TAC `(c * &j == &1:int) (mod &M)` THEN
          UNDISCH_TAC `(&1:int == --c) (mod &M)` THEN CONV_TAC INTEGER_RULE;
          ALL_TAC] THEN
        REWRITE_TAC[INT_OF_NUM_ADD; GSYM num_divides] THEN
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(1:num) IN Ap /\ 2 * 1 < M` (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    EXPAND_TAC "Ap" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[INT_CONG_REFL] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]);
    ALL_TAC] THEN
SUBGOAL_THEN
   `~(int_series_c (k:A ring)
       (\m:1->num. if m one = 0 then &1 else &240 * &(divisor_sum 3 (m one))) =
      ring_0(laurent_field k))`
  (LABEL_TAC "E0") THENL
   [ASM_SIMP_TAC[INT_SERIES_C_EQ_0] THEN
    DISCH_THEN(MP_TAC o SPEC `(\i:1. 0)`) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  (LABEL_TAC "Lc") THENL
   [REWRITE_TAC[INT_SERIES_C] THEN GEN_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP LRF_EMBED) THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `R IN group_carrier modular_group /\
      gammaH M H SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; gammaH; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `R:mat2`] GAMMA0_D_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
MAP_EVERY EXISTS_TAC
   [`4`; `\z. Cx(inv(&2)) * (W:num->complex->complex) 1 z`; `eisenstein_e 4`;
    `\z. Cx(inv(&2)) * (W:num->complex->complex)
                         (num_of_int((R:mat2)$2$2 rem &M)) z`;
    `eisenstein_e 4`;
    `\i. isum {j | j IN Ap /\ 2 * j < M}
           (\j. (pE:int->(1->num)->int)
                  (&(((1 * j) MOD M) EXP (phi M - 1))) i)`;
    `\m:1->num. if m one =
        0 then (&1:int) else &240 * &(divisor_sum 3 (m one))`;
    `\i. isum {j | j IN Ap /\ 2 * j < M}
           (\j. (pE:int->(1->num)->int)
                  (&(((num_of_int((R:mat2)$2$2 rem &M) * j) MOD M) EXP
                     (phi M - 1))) i)`;
    `\m:1->num. if m one =
        0 then (&1:int) else &240 * &(divisor_sum 3 (m one))`]
  THEN
  REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4] THEN
  USE_THEN "E0" (fun th -> REWRITE_TAC[th]) THEN
REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M Ap` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET gammaH M Ap`; GSYM MODULAR_FORM_ALT]
    THEN
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "Vm" (fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET
                group_carrier modular_group`; GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M Ap` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET gammaH M Ap`; GSYM MODULAR_FORM_ALT]
    THEN
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "Vm" (fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET
                group_carrier modular_group`; GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    USE_THEN "Vq" MATCH_MP_TAC THEN REWRITE_TAC[COPRIME_1];
    USE_THEN "Vq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "Vs" (MP_TAC o SPECL [`1`; `R:mat2`; `z:complex`]) THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; ASSUME `R IN
                congruence_subgroup_0 M`; ASSUME `z IN
                upper_halfplane`;
                MULT_CLAUSES] THEN
    SIMP_TAC[MOD_LT; ASSUME `num_of_int ((R:mat2)$2$2 rem &M) < M`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `4` EISNORM_MODULAR_FORM) THEN
    REWRITE_TAC[ARITH; MODULAR_FORM_ALT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`R:mat2`; `z:complex`] o
      CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[ASSUME `R IN group_carrier modular_group`; ASSUME `z IN
                upper_halfplane`; COMPLEX_MUL_LID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN
    SUBGOAL_THEN
     `int_series_c (k:A ring)
        (\i. isum {j | j IN Ap /\ 2 * j < M}
               (\j. (pE:int->(1->num)->int)
                      (&(((1 * j) MOD M) EXP (phi M - 1))) i)) =
      int_series_c k
        (\i. isum {j | j IN Ap /\ 2 * j < M}
               (\j. pE (&(((num_of_int((R:mat2)$2$2 rem &M) * j) MOD M) EXP
                          (phi M - 1))) i))`
    MP_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`laurent_field (k:A ring)`;
        `int_series_c (k:A ring) (\m:1->num. if m one = 0 then (&1:int)
                                  else &240 * &(divisor_sum 3 (m one)))`] THEN
      USE_THEN "Lc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "E0" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_SIMP_TAC[LRF_BASICS];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN USE_THEN "Lc" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SIMP_TAC[INT_SERIES_C_EQ; ASSUME `field (k:A ring)`] THEN
    DISCH_THEN(MP_TAC o SPEC `(\i:1. 1)`) THEN
    USE_THEN "P1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "P0" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup of the units mod M given by representatives, and its set of    *)
(* residues below M.                                                         *)
(* ------------------------------------------------------------------------- *)

let ZMOD_UNIT_SUBGROUP_RESIDUES = prove
 (`!M (H:num->bool).
        2 <= M /\ zmod_unit_subgroup M H
        ==> zmod_unit_subgroup M
              {j | j < M /\ ?h. h IN H /\ (&j:int == &h) (mod &M)}`,
  let lemma1 = INTEGER_RULE
   `!m x a b h1 h2 c:int.
        (x == a * b) (mod m) /\ (a == h1) (mod m) /\ (b == h2) (mod m) /\
        (c == h1 * h2) (mod m)
        ==> (x == c) (mod m)`
  and lemma2 = INTEGER_RULE
   `!m a x h b:int.
        (a == h) (mod m) /\ (x == b) (mod m) /\ (h * b == &1) (mod m)
        ==> (a * x == &1) (mod m)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "inv")))) THEN
  SUBGOAL_THEN `!x:num. x MOD M < M /\ (&(x MOD M):int == &x) (mod &M)`
  (LABEL_TAC "red") THENL
   [GEN_TAC THEN
    REWRITE_TAC[MOD_LT_EQ; GSYM num_congruent; CONG_LMOD; CONG_REFL] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h1:num` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h2:num` STRIP_ASSUME_TAC)))
    THEN
    REMOVE_THEN "mul" (MP_TAC o SPECL [`h1:num`; `h2:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(a * b) MOD M` THEN
    USE_THEN "red" (MP_TAC o SPEC `a * b:num`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c0:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma1 THEN
    MAP_EVERY EXISTS_TAC [`&a:int`; `&b:int`; `&h1:int`; `&h2:int`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "inv" (MP_TAC o SPEC `h:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b0 MOD M` THEN
    USE_THEN "red" (STRIP_ASSUME_TAC o SPEC `b0:num`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `b0:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma2 THEN
      MAP_EVERY EXISTS_TAC [`&h:int`; `&b0:int`] THEN ASM_REWRITE_TAC[]]]);;

let GAMMAH_RESIDUES_EQ = prove
 (`!M (H:num->bool).
        ~(M = 0)
        ==> gammaH M {j | j < M /\ ?h. h IN H /\ (&j:int == &h) (mod &M)} =
            gammaH M H`,
  let lemma1 = INTEGER_RULE
   `!m x y z:int. (x == y) (mod m) /\ (y == z) (mod m) ==> (x == z) (mod m)`
  and lemma2 = INTEGER_RULE
   `!m x y z:int. (x == y) (mod m) /\ (z == y) (mod m) ==> (x == z) (mod m)`
  in
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; gammaH; IN_ELIM_THM] THEN
  X_GEN_TAC `gm:mat2` THEN
  ASM_CASES_TAC `gm IN congruence_subgroup_0 M` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))
     ASSUME_TAC)) THEN
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma1 THEN EXISTS_TAC `&j:int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `h MOD M` THEN
    SUBGOAL_THEN `h MOD M < M /\ (&(h MOD M):int == &h) (mod &M)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MOD_LT_EQ; GSYM num_congruent; CONG_LMOD; CONG_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma2 THEN EXISTS_TAC `&h:int` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Separation: a diamond pullback for H0 by gm that fixes the field of       *)
(* Gamma_H(M), for a group H above H0, has the lower right entry of gm in    *)
(* +-H modulo M.                                                             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_SEPARATION = prove
 (`!(k:A ring) M (H0:num->bool) (H:num->bool) rho gm.
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     gammaH M H0 SUBSET gammaH M H /\
     is_diamond_pullback_mod_l k M H0 rho /\ gm IN congruence_subgroup_0 M /\
     (!x. x IN ring_carrier(qexp_function_field_c k (gammaH M H))
          ==> rho gm x = x)
     ==> ?h. h IN H /\
             ((gm$2$2 == &h) (mod &M) \/ (gm$2$2 == -- &h) (mod &M))`,
  let lemma1 = INTEGER_RULE
   `!m d j h:int. (j == h) (mod m) /\ (d == j) (mod m) ==> (d == h) (mod m)`
  and lemma2 = INTEGER_RULE
   `!m d j h:int.
        (j == h) (mod m) /\ (d == --j) (mod m) ==> (d == --h) (mod m)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pb")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))))))) THEN
  ASM_CASES_TAC `M = 1` THENL
   [EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[INTEGER_RULE `!x y:int. (x == y) (mod &1)`] THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= M` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `Hr = {j | j < M /\ ?h. h IN H /\ (&j:int == &h) (mod &M)}` THEN
  SUBGOAL_THEN
   `zmod_unit_subgroup M Hr /\ (!j. j IN Hr ==> j < M) /\
    gammaH M Hr = gammaH M H`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "geq"))) THENL
   [EXPAND_TAC "Hr" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ZMOD_UNIT_SUBGROUP_RESIDUES THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC GAMMAH_RESIDUES_EQ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "neg") THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `Hr:num->bool`; `gm:mat2`]
    EXISTS_INT_SERIES_C_MUL_NE_SLASH_OF_GAMMA0_UNITS_NOT_MEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "neg" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    EXPAND_TAC "Hr" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))
     DISJ_CASES_TAC)) THEN
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN MATCH_MP_TAC lemma1;
      DISJ2_TAC THEN MATCH_MP_TAC lemma2] THEN
    EXISTS_TAC `&j:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "geq" SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` (X_CHOOSE_THEN `pf1:(1->num)->int`
   (X_CHOOSE_THEN `pg1:(1->num)->int` STRIP_ASSUME_TAC))))))))) THEN
  ABBREV_TAC
   `x = ring_div (laurent_field (k:A ring)) (int_series_c k pf1)
                 (int_series_c k pg1)` THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(qexp_function_field_c k (gammaH M H))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `gammaH M H`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f1:complex->complex`; `g1:complex->complex`;
      `pf1:(1->num)->int`; `pg1:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. modular_form w (gammaH M H) u ==> modular_form w (gammaH M H0) u`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(qexp_function_field_c k (gammaH M H0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `gammaH M H`; `gammaH M H0`]
      QEXP_FUNCTION_FIELD_C_MONO) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pb" (MP_TAC o SPECL
   [`gm:mat2`; `w:num`; `f:complex->complex`; `f':complex->complex`;
    `f1:complex->complex`; `g1:complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`; `pf1:(1->num)->int`; `pg1:(1->num)->int`;
    `x:((1->num)->A)#((1->num)->A)->bool`] o
   GEN_REWRITE_RULE I [IS_DIAMOND_PULLBACK_MOD_L]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "fix" (MP_TAC o SPEC `x:((1->num)->A)#((1->num)->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "x" THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `int_series_c (k:A ring) pf1`;
    `int_series_c (k:A ring) pg1`; `int_series_c (k:A ring) pf`;
    `int_series_c (k:A ring) pg`] FIELD_DIV_EQ_CROSS) THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER; LAURENT_FIELD] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) (int_series_c k pf1)
             (int_series_c k pg) =
    ring_mul (laurent_field k) (int_series_c k pg) (int_series_c k pf1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field inside the field of Laurent series.        *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_LAURENT_BASICS = prove
 (`!(k:A ring) G.
      field k
      ==> field(laurent_field k) /\
          field(qexp_function_field_c k G) /\
          ring_carrier(qexp_function_field_c k G) SUBSET
          ring_carrier(laurent_field k) /\
          int_form_ratios_c k G SUBSET
          ring_carrier(qexp_function_field_c k G) /\
          (!c. c IN ring_carrier k
               ==> laurent_const k c IN
                   ring_carrier(qexp_function_field_c k G))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`)) THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD (ASSUME `field (k:A ring)`)))
  THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k)`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       int_form_ratios_c k G`] SUBSET_CARRIER_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET_UNION] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* An automorphism of the field of G0 over the constants that fixes the      *)
(* ratios of the integral forms on a larger group G fixes the field of G.    *)

let QEXP_FIELD_AUT_FIXES_SUBFIELD = prove
 (`!(k:A ring) G0 G s.
     field k /\ G0 SUBSET G /\
     s IN group_carrier
       (galois_group (k,qexp_function_field_c k G0) (laurent_const k)) /\
     (!x. x IN int_form_ratios_c k G ==> s x = x)
     ==> !x. x IN ring_carrier(qexp_function_field_c k G) ==> s x = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (LABEL_TAC "rat")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G0:mat2->bool`] QEXP_FIELD_LAURENT_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_LAURENT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `fixed_field (qexp_function_field_c (k:A ring) G0)
                {s:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool)}
    subfield_of laurent_field k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED_REV THEN
    EXISTS_TAC `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
                int_form_ratios_c k G0` THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) G) SUBSET
    fixed_field (qexp_function_field_c k G0)
                {s:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool)}`
  MP_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_FIXED_FIELD; IN_SING;
                FORALL_UNWIND_THM2] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[GALOIS_GROUP_FIXES];
      X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "rat" (fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `G0:mat2->bool`]
        QEXP_FUNCTION_FIELD_C_MONO) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC
       `int_form_ratios_c (k:A ring) G SUBSET
        ring_carrier(qexp_function_field_c k G)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_SING; FORALL_UNWIND_THM2] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pullback by gm fixes the q-expansion field of every group G that      *)
(* contains Gamma_H(M) and gm: the forms on G are invariant under gm.        *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_FIXES_SUBFIELD = prove
 (`!(k:A ring) M (H:num->bool) rho gm G.
     field k /\ is_diamond_pullback_mod_l k M H rho /\
         gm IN congruence_subgroup_0 M /\
     rho gm IN group_carrier
       (galois_group (k,qexp_function_field_c k (gammaH M H))
                     (laurent_const k)) /\
     gammaH M H SUBSET G /\ gm IN G
     ==> !x. x IN ring_carrier(qexp_function_field_c k G) ==> rho gm x = x`,
  let slashinv = prove
   (`!w G G' gm u.
        G' SUBSET G /\ gm IN G /\ modular_form w G u
        ==> modular_form w G' u /\
            (!z. z IN upper_halfplane ==> u z = modular_slash (&w) gm u z)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [modular_form_mult]) THEN
      DISCH_THEN(MP_TAC o SPEC `gm:mat2` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN MESON_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pb")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gal")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gammaH M H`; `G:mat2->bool`;
    `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) gm`]
   QEXP_FIELD_AUT_FIXES_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(qexp_function_field_c k (gammaH M H))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `gammaH M H`]
      QEXP_FUNCTION_FIELD_C_MONO) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:((1->num)->A)#((1->num)->A)->bool) IN int_form_ratios_c k G` THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))))))) THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `gammaH M H`; `gm:mat2`;
                `f:complex->complex`] slashinv) THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `gammaH M H`; `gm:mat2`;
                `f':complex->complex`] slashinv) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  USE_THEN "pb" (MP_TAC o SPECL
   [`gm:mat2`; `w:num`; `f:complex->complex`; `f':complex->complex`;
    `f:complex->complex`; `f':complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `ring_div (laurent_field (k:A ring)) (int_series_c k pf)
              (int_series_c k pg)`] o
   GEN_REWRITE_RULE I [IS_DIAMOND_PULLBACK_MOD_L]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cancelling a common factor in a quotient; the image of a power of -1 in   *)
(* a field is not zero.                                                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_MUL_LCANCEL = prove
 (`!(r:A ring) a b c.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ ~(b = ring_0 r) /\ ~(c = ring_0 r)
        ==> ring_div r (ring_mul r c a) (ring_mul r c b) = ring_div r a b`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let RING_OF_INT_NEG_ONE_POW_NONZERO = prove
 (`!(r:A ring) n.
        field r ==> ~(ring_of_int r ((-- &1) pow n) = ring_0 r)`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[INT_POW_NEG; INT_POW_ONE] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_NEG; RING_NEG_EQ_0; RING_1;
               FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The pullback by -1 is the identity: f|(-1) = (-1)^w f for a form of       *)
(* weight w, and the sign cancels in the ratios.                             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_NEG_ID = prove
 (`!(k:A ring) M (H:num->bool) rho.
     field k /\ zmod_unit_subgroup M H /\
     is_diamond_pullback_mod_l k M H rho /\
     rho (mat2_neg (ring_matrix_1 integer_ring)) IN group_carrier
       (galois_group (k,qexp_function_field_c k (gammaH M H))
                     (laurent_const k))
     ==> !x. x IN ring_carrier(qexp_function_field_c k (gammaH M H))
             ==> rho (mat2_neg (ring_matrix_1 integer_ring)) x = x`,
  let neglemma = prove
   (`!M (H:num->bool) w u (p:(1->num)->int).
        1 IN H /\ modular_form w (gammaH M H) u /\ is_integral_qexp u p
        ==> modular_form w (gammaH M H)
              (\z. Cx(real_of_int((-- &1) pow w)) * u z) /\
            is_integral_qexp (\z. Cx(real_of_int((-- &1) pow w)) * u z)
                             (\m. (-- &1) pow w * p m) /\
            (!z. z IN upper_halfplane
                 ==> Cx(real_of_int((-- &1) pow w)) * u z =
                     modular_slash (&w) (mat2_neg (ring_matrix_1 integer_ring))
                         u z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (u:complex->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
      ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_FORM_CMUL; IS_INTEGRAL_QEXP_INT_CMUL] THEN
    REWRITE_TAC[SLASH_NEG; SLASH_ID; int_pow_th; int_neg_th; int_of_num_th;
                CX_POW; CX_NEG]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pb") (LABEL_TAC "gal")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gammaH M H`; `gammaH M H`;
    `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
              (mat2_neg (ring_matrix_1 integer_ring))`]
   QEXP_FIELD_AUT_FIXES_SUBFIELD) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_LAURENT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(qexp_function_field_c k (gammaH M H))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `int_form_ratios_c (k:A ring) (gammaH M H) SUBSET
      ring_carrier(qexp_function_field_c k (gammaH M H))` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    int_form_ratios_c k (gammaH M H)` THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))))))) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`; `w:num`; `f:complex->complex`;
                `pf:(1->num)->int`] neglemma) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`; `w:num`; `f':complex->complex`;
                `pg:(1->num)->int`] neglemma) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  USE_THEN "pb" (MP_TAC o SPECL
   [`mat2_neg (ring_matrix_1 integer_ring)`; `w:num`; `f:complex->complex`;
    `f':complex->complex`;
    `\z. Cx(real_of_int((-- &1) pow w)) * (f:complex->complex) z`;
    `\z. Cx(real_of_int((-- &1) pow w)) * (f':complex->complex) z`;
    `pf:(1->num)->int`; `pg:(1->num)->int`;
    `\m. (-- &1) pow w * (pf:(1->num)->int) m`;
    `\m. (-- &1) pow w * (pg:(1->num)->int) m`;
    `ring_div (laurent_field (k:A ring)) (int_series_c k pf)
              (int_series_c k pg)`] o
   GEN_REWRITE_RULE I [IS_DIAMOND_PULLBACK_MOD_L]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MAT2_NEG_ID_IN_GAMMA0] THEN
    ASM_SIMP_TAC[INT_SERIES_C_INT_CMUL] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FIELD_DIV_MUL_LCANCEL THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER; RING_OF_INT;
                 RING_OF_INT_NEG_ONE_POW_NONZERO];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pullbacks by the matrices with lower right entry in +-H are the       *)
(* identity: for the entry in H the matrix lies in Gamma_H(M), and           *)
(* gm = (-1)(-gm) for the entry in -H.                                       *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_EQ_I = prove
 (`!(k:A ring) M (H:num->bool) rho gm.
     field k /\ zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho gm IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho (ring_matrix_mul integer_ring gm gm') =
                   rho gm o rho gm') /\
     is_diamond_pullback_mod_l k M H rho /\
     gm IN congruence_subgroup_0 M /\
     (?h. h IN H /\
          ((gm$2$2 == &h) (mod &M) \/ (gm$2$2 == -- &h) (mod &M)))
     ==> rho gm = I`,
  let lemma1 = INTEGER_RULE
   `!m d h:int. (d == --h) (mod m) ==> (--d == h) (mod m)`
  and lemma2 = prove
   (`!gm. (mat2_neg gm)$2$2 = --(gm$2$2)`,
    REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "pb")
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SUBGOAL_THEN
   `!gm'. gm' IN gammaH M H
          ==> (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool)) gm' = I`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `gm':mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `gm' IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMAH_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC PERMUTES_EQ THEN
    EXISTS_TAC
     `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))` THEN
    REWRITE_TAC[PERMUTES_I; I_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`;
      `gm':mat2`; `gammaH M H`] DIAMOND_PULLBACK_FIXES_SUBFIELD) THEN
    ASM_SIMP_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool))
             (mat2_neg (ring_matrix_1 integer_ring)) = I`
  (LABEL_TAC "negid") THENL
   [MATCH_MP_TAC PERMUTES_EQ THEN
    EXISTS_TAC
     `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))` THEN
    REWRITE_TAC[PERMUTES_I; I_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; MAT2_NEG_ID_IN_GAMMA0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`] DIAMOND_PULLBACK_NEG_ID) THEN
    ASM_SIMP_TAC[MAT2_NEG_ID_IN_GAMMA0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num`
   (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [USE_THEN "one" MATCH_MP_TAC THEN REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `mat2_neg gm IN gammaH M H` ASSUME_TAC THENL
   [REWRITE_TAC[gammaH; IN_ELIM_THM; lemma2] THEN
    ASM_SIMP_TAC[GAMMA0_NEG] THEN EXISTS_TAC `h:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `gm =
      ring_matrix_mul integer_ring (mat2_neg (ring_matrix_1 integer_ring))
          (mat2_neg gm)` SUBST1_TAC
  THENL
   [REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID; MAT2_NEG_NEG];
    ALL_TAC] THEN
  REMOVE_THEN "mul"
  (MP_TAC o SPECL [`mat2_neg (ring_matrix_1 integer_ring)`; `mat2_neg gm`])
  THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAT2_NEG_ID_IN_GAMMA0; GAMMA0_NEG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[I_O_ID]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: a diamond pullback is trivial exactly on the matrices *)
(* whose lower right entry lies in +-H modulo M.                             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_APPLY_EQ_ONE_IFF = prove
 (`!(k:A ring) M (H:num->bool) rho gm.
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho gm IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho (ring_matrix_mul integer_ring gm gm') =
                   rho gm o rho gm') /\
     is_diamond_pullback_mod_l k M H rho /\ gm IN congruence_subgroup_0 M
     ==> (rho gm = I <=>
          ?h. h IN H /\
              ((gm$2$2 == &h) (mod &M) \/
               (gm$2$2 == -- &h) (mod &M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`] DIAMOND_PULLBACK_SEPARATION) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; I_THM];
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`] DIAMOND_PULLBACK_EQ_I) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_dia_sep_saved_interface;;
type_invention_error := mg_dia_sep_saved_tie;;
