(* ========================================================================= *)
(* The weight-one Eisenstein series with an odd primitive character. For chi *)
(* primitive mod N and odd (chi(N - 1) = -1),                                *)
(*                                                                           *)
(*   eis1chi N chi                                                           *)
(*     = sum_(b < N) conj(chi b) eis1g N (0,b) / (-4 pi i tau(conj chi))     *)
(*                                                                           *)
(* (Hecke's series of mf_eis1g.ml, tau the Gauss sum gsum) is a modular form *)
(* of weight one on Gamma0(N) with character chi (EIS1CHI_MODULAR_FORM)      *)
(* whose q-coefficients are a_n = sum_(d | n) chi(d) for n >= 1              *)
(* (EIS1CHI_QCOEFF, with the constant term in eis1chicoeff): the main        *)
(* statement, WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD.                           *)
(*                                                                           *)
(*   QNOME_CMUL_NUM_E1C, COT_NEG_E1C, SUMS_GP1_E1C, UHP_SHIFTS_E1C,          *)
(*   WZCOT_ZFOLD_E1C, ZFOLD_ROW_SUMS_E1C, QNOME_RAT_E1C.                     *)
(*                                                                           *)
(*   eis1gzc, EIS1G_ZERO_ZFOLD_SUMS, EIS1G_ZERO_QEXP.                        *)
(*                                                                           *)
(*   PRIMCHAR_ODD_GE2_E1C, GSUM_VSUM_E1C, GSUM_ODD_E1C, EIS1GZC_COMB_E1C,    *)
(*   eis1chi, eis1chicoeff, EIS1CHI_QEXP.                                    *)
(*                                                                           *)
(*   VSUM_CHAR_REINDEX_E1C, EIS1CHI_SLASH_E1C, EIS1G_GAMMA0_TERM_E1C,        *)
(*   EIS1CHI_GAMMA0.                                                         *)
(*                                                                           *)
(*   EIS1CHI_BOUNDED_SLASH, EIS1CHI_QCOEFF, EIS1CHI_MODULAR_FORM,            *)
(*   WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD.                                    *)
(*                                                                           *)
(* Proofs. The q-expansion of eis1g N (0,b): its rows folded over +-c are    *)
(* geometric series in q^c (COT_QSERIES), then the Lambert rearrangement     *)
(* (LAMBERT_SERIES_GEN). The combination over b: Gauss sums of the primitive *)
(* character conj chi (GSUM_PRIMITIVE), with chi(-1) = -1. The law under     *)
(* Gamma0(N) from EIS1G_MOEBIUS, the periodicity of eis1g in x mod N and a   *)
(* reindexing of the residues; boundedness from EIS1G_BOUNDED; holomorphy    *)
(* from the q-expansion (QEXPANSION_HOLOMORPHIC).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "FLT/mf_eis1g.ml";;
let mf_eis1chi_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The rows of Hecke's series at x = (0,b) folded over +-c                   *)
(* (WZCOT_ZFOLD_E1C): the terms pi cot(pi c t) cancel, and pi cot(pi (b/N +  *)
(* c t)) and pi cot(pi (b/N - c t)) are -+pi i(1 + 2 q_c/(1 - q_c)) with q_c *)
(* = q^c zeta^(+-b) (COT_QSERIES), so the folded row is 2 pi i sum_(m >= 1)  *)
(* (zeta^(-bm) - zeta^(bm)) q^(cm) (ZFOLD_ROW_SUMS_E1C), zeta = rootu N      *)
(* (QNOME_RAT_E1C).                                                          *)
(* ------------------------------------------------------------------------- *)

let QNOME_CMUL_NUM_E1C = prove
 (`!h n z. nome h (Cx(&n) * z) = nome h z pow n`,
  REWRITE_TAC[nome; GSYM CEXP_N] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let COT_NEG_E1C = prove
 (`!x. Cx pi * ccos(--x) / csin(--x) = --(Cx pi * ccos x / csin x)`,
  REWRITE_TAC[CCOS_NEG; CSIN_NEG; complex_div; COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let SUMS_GP1_E1C = prove
 (`!q. norm q < &1 ==> ((\m. q pow m) sums (q / (Cx(&1) - q))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `q:complex`] SUMS_GP) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_1]);;

let UHP_SHIFTS_E1C = prove
 (`!t r n. t IN upper_halfplane /\ ~(n = 0)
           ==> Cx r + Cx(&n) * t IN upper_halfplane /\
               Cx(&n) * t - Cx r IN upper_halfplane`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_CX; IM_MUL_CX] THEN
  REWRITE_TAC[REAL_ADD_LID; REAL_SUB_RZERO] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

let WZCOT_ZFOLD_E1C = prove
 (`!t r n. t IN upper_halfplane /\ ~(n = 0)
           ==> zfold (wzcot t (Cx r)) n =
               Cx(&2) * Cx pi * ii *
               (nome (&1) (Cx(&n) * t - Cx r) /
                (Cx(&1) - nome (&1) (Cx(&n) * t - Cx r)) -
                nome (&1) (Cx r + Cx(&n) * t) /
                (Cx(&1) - nome (&1) (Cx r + Cx(&n) * t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `r:real`; `n:num`] UHP_SHIFTS_E1C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[zfold; wzcot; INT_OF_NUM_EQ; INT_NEG_EQ_0; int_of_num_th;
                  int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_SUB_RNEG] THEN
  SUBGOAL_THEN `Cx r - Cx(&n) * t = --(Cx(&n) * t - Cx r)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; COT_NEG_E1C] THEN
  ASM_SIMP_TAC[COT_QSERIES] THEN CONV_TAC COMPLEX_RING);;

let ZFOLD_ROW_SUMS_E1C = prove
 (`!t r n. t IN upper_halfplane /\ ~(n = 0)
           ==> ((\m. (nome (&1) (--Cx r) pow m - nome (&1) (Cx r) pow m) *
                     (nome (&1) t pow n) pow m)
                sums (nome (&1) (Cx(&n) * t - Cx r) /
                      (Cx(&1) - nome (&1) (Cx(&n) * t - Cx r)) -
                      nome (&1) (Cx r + Cx(&n) * t) /
                      (Cx(&1) - nome (&1) (Cx r + Cx(&n) * t)))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `r:real`; `n:num`] UHP_SHIFTS_E1C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `nome (&1) (Cx r + Cx(&n) * t)` SUMS_GP1_E1C) THEN
  MP_TAC(ISPEC `nome (&1) (Cx(&n) * t - Cx r)` SUMS_GP1_E1C) THEN
  ASM_SIMP_TAC[NORM_QNOME_LT; ARITH_EQ] THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[complex_sub; NOME_ADD; QNOME_CMUL_NUM_E1C; COMPLEX_POW_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let QNOME_RAT_E1C = prove
 (`!N b. ~(N = 0)
         ==> nome (&1) (Cx(&b / &N)) = rootu N pow b /\
             nome (&1) (--Cx(&b / &N)) = cnj(rootu N pow b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ROOTU_POW; nome;
    CNJ_CEXP] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_CX; CNJ_II; CX_DIV] THEN
  UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of eis1g N (0,b) for N not dividing b (EIS1G_ZERO_QEXP):  *)
(* the constant term pi cot(pi b/N) and, by the Lambert rearrangement        *)
(* LAMBERT_SERIES_GEN, the coefficients 2 pi i sum_(d | n) (conj(zeta^(bd))  *)
(* - zeta^(bd)) (eis1gzc).                                                   *)
(* ------------------------------------------------------------------------- *)

let eis1gzc = new_definition
 `eis1gzc N b n =
    if n = 0
    then Cx pi * ccos(Cx pi * Cx(&b / &N)) / csin(Cx pi * Cx(&b / &N))
    else Cx(&2) * Cx pi * ii *
         vsum {d | d divides n}
              (\d. cnj(rootu N pow (b * d)) - rootu N pow (b * d))`;;

let EIS1G_ZERO_ZFOLD_SUMS = prove
 (`!N b t. ~(N = 0) /\ ~(N divides b) /\ t IN upper_halfplane
           ==> (zfold (wzcot t (Cx(&b / &N))) sums eis1g N (&0,&b) t)
               (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `t:complex`; `(&0:int,&b:int)`]
    EIS1G_ROWS_USUMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EIS1G_NOT_LATTICE THEN
    ASM_REWRITE_TAC[FST; SND; GSYM num_divides; DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `mf_lat t (&0,&b) / Cx(&N) = Cx(&b / &N)` SUBST1_TAC THENL
   [REWRITE_TAC[mf_lat; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID; CX_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[FST; int_of_num_th; complex_div; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN REWRITE_TAC[zsums]);;

let EIS1G_ZERO_QEXP = prove
 (`!N b t. ~(N = 0) /\ ~(N divides b) /\ t IN upper_halfplane
           ==> ((\n. eis1gzc N b n * nome (&1) t pow n)
                sums eis1g N (&0,&b) t) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `b:num`; `t:complex`] EIS1G_ZERO_ZFOLD_SUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\(n:num) (m:num). nome (&1) (--Cx(&b / &N)) pow m -
               nome (&1) (Cx(&b / &N)) pow m`;
    `0`; `nome (&1) t`; `&2:real`] LAMBERT_SERIES_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NORM_QNOME_LT; ARITH_EQ] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) = &1 /\ norm(y:complex) = &1 ==> norm(x - y) <= &2`) THEN
    REWRITE_TAC[COMPLEX_NORM_POW; NORM_NOME; IM_NEG; IM_CX; REAL_NEG_0;
                real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_EXP_0;
                REAL_POW_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex` (CONJUNCTS_THEN2
    (LABEL_TAC "lam1") (LABEL_TAC "lam2"))) THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> zfold (wzcot t (Cx(&b / &N))) n =
            Cx(&2) * Cx pi * ii *
            infsum (from 1)
             (\m. (nome (&1) (--Cx(&b / &N)) pow m -
                   nome (&1) (Cx(&b / &N)) pow m) *
                  Cx(&m) pow 0 * (nome (&1) t pow n) pow m)`
  (LABEL_TAC "row") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[WZCOT_ZFOLD_E1C] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    REWRITE_TAC[CONJUNCT1 complex_pow; COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC ZFOLD_ROW_SUMS_E1C THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zfold (wzcot t (Cx(&b / &N))) sums (Cx(&2) * Cx pi * ii * L)) (from 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     `\n. Cx(&2) * Cx pi * ii *
          infsum (from 1)
           (\m. (nome (&1) (--Cx(&b / &N)) pow m -
                 nome (&1) (Cx(&b / &N)) pow m) *
                Cx(&m) pow 0 * (nome (&1) t pow n) pow m)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_FROM] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
      REMOVE_THEN "row" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT(MATCH_MP_TAC SERIES_COMPLEX_LMUL) THEN
      USE_THEN "lam2" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eis1g N (&0,&b) t =
    Cx(&2) * Cx pi * ii * L +
    Cx pi * ccos(Cx pi * Cx(&b / &N)) / csin(Cx pi * Cx(&b / &N))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`zfold (wzcot t (Cx(&b / &N)))`;
                   `eis1g N (&0,&b) t`; `0`; `1`] SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[ARITH; VSUM_SING_NUMSEG] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`zfold (wzcot t (Cx(&b / &N)))`;
                   `eis1g N (&0,&b) t - zfold (wzcot t (Cx(&b / &N))) 0`;
                   `Cx(&2) * Cx pi * ii * L`; `from 1`] SERIES_UNIQUE) THEN
    ASM_REWRITE_TAC[zfold; wzcot; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_SUB_RZERO; COMPLEX_ADD_RID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. eis1gzc N b n * nome (&1) t pow n`;
                 `Cx(&2) * Cx pi * ii * L`; `1`; `0`] SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; VSUM_SING_NUMSEG] THEN
  REWRITE_TAC[eis1gzc; complex_pow; COMPLEX_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. Cx(&2) * Cx pi * ii *
        dsiggen (\(n:num) (m:num). nome (&1) (--Cx(&b / &N)) pow m -
                           nome (&1) (Cx(&b / &N)) pow m) 0 n *
        nome (&1) t pow n` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[dsiggen] THEN ASM_SIMP_TAC[QNOME_RAT_E1C] THEN
    REWRITE_TAC[GSYM CNJ_POW; COMPLEX_POW_POW; CONJUNCT1 complex_pow;
                COMPLEX_MUL_RID; COMPLEX_MUL_ASSOC];
    REPEAT(MATCH_MP_TAC SERIES_COMPLEX_LMUL) THEN
    USE_THEN "lam1" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The odd combination. An odd character has modulus at least 2              *)
(* (PRIMCHAR_ODD_GE2_E1C; in fact at least 3), and for chi primitive and     *)
(* odd, sum_b conj(chi b) (conj(zeta^(bd)) - zeta^(bd)) =                    *)
(* -2 chi(d) tau(conj chi) (GSUM_ODD_E1C, from GSUM_PRIMITIVE and            *)
(* CNJ_ROOTU_POW). So eis1chi N chi = sum_(b < N) conj(chi b) eis1g N (0,b)  *)
(* / (-4 pi i tau(conj chi)) has the q-coefficients a_n = sum_(d | n) chi(d) *)
(* for n >= 1 (EIS1CHI_QEXP; the constant term is in eis1chicoeff).          *)
(* ------------------------------------------------------------------------- *)

let PRIMCHAR_ODD_GE2_E1C = prove
 (`!N chi. dirichlet_character N chi /\ chi(N - 1) = --Cx(&1) ==> 2 <= N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 <= N <=> ~(N = 0) /\ ~(N = 1)`] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `(chi:num->complex)(N - 1) = --Cx(&1)` THEN
  ASM_REWRITE_TAC[ARITH] THENL
   [FIRST_ASSUM(MP_TAC o SPEC `0` o MATCH_MP DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[COPRIME_0; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC;
    FIRST_ASSUM(MP_TAC o SPEC `0` o MATCH_MP DIRICHLET_CHARACTER_PERIODIC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC]);;

let GSUM_VSUM_E1C = prove
 (`!N (chi:num->complex) m.
        vsum {u | u < N} (\u. cnj(chi u) * rootu N pow (u * m)) =
        gsum N (\n. cnj(chi n)) m`,
  REWRITE_TAC[gsum]);;

let GSUM_ODD_E1C = prove
 (`!N chi d. primchar N chi /\ chi(N - 1) = --Cx(&1)
             ==> vsum {b | b < N}
                   (\b. cnj(chi b) *
                        (cnj(rootu N pow (b * d)) - rootu N pow (b * d))) =
                 --(Cx(&2) * chi d * gsum N (\n. cnj(chi n)) 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `chi:num->complex`] PRIMCHAR_ODD_GE2_E1C) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_ROOTU_POW] THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[ARITH_RULE `(N - 1) * b * d = b * (N - 1) * d`] THEN
  REWRITE_TAC[GSUM_VSUM_E1C] THEN
  SUBGOAL_THEN `primchar N (\n. cnj((chi:num->complex) n))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIMCHAR_CNJ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `\n. cnj((chi:num->complex) n)`] GSUM_PRIMITIVE) THEN
  ASM_REWRITE_TAC[CNJ_CNJ] THEN
  DISCH_THEN(fun th -> SUBST1_TAC(SPEC `d:num` th) THEN
                       SUBST1_TAC(SPEC `(N - 1) * d` th)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let EIS1GZC_COMB_E1C = prove
 (`!N chi n. primchar N chi /\ chi(N - 1) = --Cx(&1) /\ ~(n = 0)
             ==> vsum {b | b < N} (\b. cnj(chi b) * eis1gzc N b n) =
                 (--(Cx(&4) * Cx pi * ii) * gsum N (\n. cnj(chi n)) 1) *
                 vsum {d | d divides n} chi`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[eis1gzc] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `Cx(&2) * Cx pi * ii *
    vsum {d | d divides n}
     (\d. vsum {b | b < N}
           (\b. cnj((chi:num->complex) b) *
                (cnj(rootu N pow (b * d)) - rootu N pow (b * d))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT;
     FINITE_DIVISORS] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_DIVISORS]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ASM_SIMP_TAC[GSUM_ODD_E1C] THEN
    ASM_SIMP_TAC[VSUM_NEG; VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL;
                 FINITE_DIVISORS; ETA_AX] THEN
    SPEC_TAC(`vsum {d | d divides n} (chi:num->complex)`, `s:complex`) THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING]);;

let eis1chi = new_definition
 `eis1chi N (chi:num->complex) t =
    vsum {b | b < N} (\b. cnj(chi b) * eis1g N (&0,&b) t) /
    (--(Cx(&4) * Cx pi * ii) * gsum N (\n. cnj(chi n)) 1)`;;

let eis1chicoeff = new_definition
 `eis1chicoeff N (chi:num->complex) n =
    if n = 0
    then vsum {b | b < N} (\b. cnj(chi b) * eis1gzc N b 0) /
         (--(Cx(&4) * Cx pi * ii) * gsum N (\n. cnj(chi n)) 1)
    else vsum {d | d divides n} chi`;;

let EIS1CHI_QEXP = prove
 (`!N chi t.
        primchar N chi /\ chi(N - 1) = --Cx(&1) /\ t IN upper_halfplane
        ==> ((\n. eis1chicoeff N chi n * nome (&1) t pow n)
             sums eis1chi N chi t) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eis1chicoeff] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`] PRIMCHAR_ODD_GE2_E1C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[eis1chi] THEN
  ABBREV_TAC
   `K = --(Cx(&4) * Cx pi * ii) * gsum N (\n.
     cnj((chi:num->complex) n)) 1` THEN
  SUBGOAL_THEN `~(K = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[GSUM_CNJ_NONZERO; CX_INJ; PI_NZ; II_NZ; REAL_OF_NUM_EQ;
                 ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. vsum {b | b < N}
         (\b. cnj((chi:num->complex) b) * eis1gzc N b n *
              nome (&1) t pow n) / K` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
      SPEC_TAC(`vsum {b | b < N}
                  (\b. cnj((chi:num->complex) b) * eis1gzc N b 0)`,
               `s:complex`) THEN
      GEN_TAC THEN UNDISCH_TAC `~(K = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
      MP_TAC(SPECL [`N:num`; `chi:num->complex`; `n:num`]
        EIS1GZC_COMB_E1C) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SPEC_TAC(`vsum {d | d divides n} (chi:num->complex)`, `s:complex`) THEN
      GEN_TAC THEN UNDISCH_TAC `~(K = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_DIV THEN
  MATCH_MP_TAC SUMS_VSUM_FAMILY THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(chi:num->complex) b = Cx(&0)` THENL
   [ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MATCH_MP_TAC EIS1G_ZERO_QEXP THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:num` o MATCH_MP DIRICHLET_CHARACTER_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:num`; `N:num`]
   (NUMBER_RULE `!b N. coprime(b,N) /\ N divides b ==> N = 1`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The law under Gamma0(N). For A in SL2(Z),                                 *)
(* modular_slash (&1) A (eis1chi N chi) is                                   *)
(* the same combination of the series at (0,u) A (EIS1CHI_SLASH_E1C, from    *)
(* EIS1G_MOEBIUS). For A = [a,b;c,d] in Gamma0(N), (0,u) A = (u c, u d) is   *)
(* (0, u d mod N) mod N (EIS1G_GAMMA0_TERM_E1C), and the reindexing u -> u d *)
(* mod N (VSUM_CHAR_REINDEX_E1C, with a d = 1 mod N) gives the factor        *)
(* chi(d).                                                                   *)
(* ------------------------------------------------------------------------- *)

let VSUM_CHAR_REINDEX_E1C = prove
 (`!N (chi:num->complex) (h:num->complex) a a'.
        ~(N = 0) /\ dirichlet_character N chi /\ (a * a' == 1) (mod N)
        ==> vsum {u | u < N} (\u. cnj(chi u) * h((u * a) MOD N)) =
            chi a * vsum {u | u < N} (\u. cnj(chi u) * h u)`,
  (* FLT/mf_twist.ml *)
  MATCH_ACCEPT_TAC TWIST_REINDEX);;

let EIS1CHI_SLASH_E1C = prove
 (`!N (chi:num->complex) A t.
        ~(N = 0) /\ A IN group_carrier modular_group /\ t IN upper_halfplane
        ==> modular_slash (&1) A (eis1chi N chi) t =
            vsum {u | u < N}
              (\u. cnj(chi u) * eis1g N (rowmul (&0,&u) A) t) /
            (--(Cx(&4) * Cx pi * ii) * gsum N (\n. cnj(chi n)) 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `t:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SLASH_APPLY; eis1chi; COMPLEX_POW_1] THEN
  ASM_SIMP_TAC[EIS1G_MOEBIUS] THEN
  SUBGOAL_THEN
   `!u. cnj((chi:num->complex) u) *
        automorphy_factor A t * eis1g N (rowmul (&0,&u) A) t =
        automorphy_factor A t * cnj(chi u) * eis1g N (rowmul (&0,&u) A) t`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[COMPLEX_MUL_AC]; ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  SPEC_TAC(`vsum {u | u < N}
              (\u. cnj((chi:num->complex) u) *
                   eis1g N (rowmul (&0,&u) A) t)`, `s:complex`) THEN
  GEN_TAC THEN UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let EIS1G_GAMMA0_TERM_E1C = prove
 (`!N t u c d.
        2 <= N /\ t IN upper_halfplane /\ (&N:int) divides c /\
        ~((u * num_of_int(d rem &N)) MOD N = 0)
        ==> eis1g N (&u * c,&u * d) t =
            eis1g N (&0,&((u * num_of_int(d rem &N)) MOD N)) t`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `del = num_of_int(d rem &N)` THEN
  ABBREV_TAC `m = (u * del) MOD N` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m:num < N` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[MOD_LT_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&del:int = d rem &N` ASSUME_TAC THENL
   [EXPAND_TAC "del" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&u * d) rem &N = &m:int` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM
     INT_OF_NUM_MUL] THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d:int`; `&N:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int` o GEN_REWRITE_RULE I [int_divides]) THEN
  MP_TAC(SPECL [`&u * d:int`; `&N:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`N:num`; `t:complex`; `&0:int`; `&m:int`; `&u * k:int`;
                 `(&u * d) div &N:int`] EIS1G_PERIODIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EIS1G_NOT_LATTICE THEN
    ASM_REWRITE_TAC[FST; SND; GSYM num_divides; DIVIDES_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&u * d:int = (&u * d) div &N * &N + &m` THEN
    CONV_TAC INT_RING]);;

let EIS1CHI_GAMMA0 = prove
 (`!N chi A t.
        primchar N chi /\ chi(N - 1) = --Cx(&1) /\
            A IN congruence_subgroup_0 N /\ t IN upper_halfplane
        ==> modular_slash (&1) A (eis1chi N chi) t =
            chi (num_of_int ((A$2$2) rem &N)) * eis1chi N chi t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`] PRIMCHAR_ODD_GE2_E1C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN congruence_subgroup_0 N` THEN
    SIMP_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(chi (num_of_int (((A:mat2)$2$2) rem &N)) = Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZCHAR_GAMMA0_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[EIS1CHI_SLASH_E1C] THEN
  MP_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int` SUBST_ALL_TAC)))) THEN
  UNDISCH_TAC `ring_mat2 a b c d IN congruence_subgroup_0 N` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(chi (num_of_int (((ring_mat2 a b c d)$2$2) rem &N)) = Cx(&0))`
  THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
  REWRITE_TAC[rowmul; FST; SND; RING_MAT2_COMPONENT;
              INT_MUL_LZERO; INT_ADD_LID] THEN
  SUBGOAL_THEN
   `(num_of_int(d rem &N) * num_of_int(a rem &N) == 1) (mod N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    SUBGOAL_THEN `!x:int. &(num_of_int(x rem &N)) = x rem &N`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`d:int`; `&N:int`] INT_REM_MOD_SELF) THEN
    MP_TAC(SPECL [`a:int`; `&N:int`] INT_REM_MOD_SELF) THEN
    UNDISCH_TAC `(&N:int) divides c` THEN
    UNDISCH_TAC `a * d - b * c:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum {u | u < N}
      (\u. cnj((chi:num->complex) u) * eis1g N (&u * c,&u * d) t) =
    vsum {u | u < N}
      (\u. cnj(chi u) *
           eis1g N (&0,&((u * num_of_int(d rem &N)) MOD N)) t)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(chi:num->complex) u = Cx(&0)` THEN
    ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC EIS1G_GAMMA0_TERM_E1C THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(chi:num->complex) 0 = Cx(&0)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
      REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(chi:num->complex)((u * num_of_int(d rem &N)) MOD N) =
      chi u * chi(num_of_int(d rem &N))`
    MP_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[CONG_LMOD; CONG];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `chi:num->complex`; `\v. eis1g N (&0,&v) t`;
                 `num_of_int(d rem &N)`; `num_of_int(a rem &N)`]
    VSUM_CHAR_REINDEX_E1C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[eis1chi; complex_div; COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The weight-one Eisenstein series with an odd primitive character:         *)
(* holomorphic by its q-expansion (QEXPANSION_HOLOMORPHIC), with character   *)
(* chi under Gamma0(N), and bounded at infinity after every slash by SL2(Z)  *)
(* (EIS1CHI_BOUNDED_SLASH: (0,u) A is not in N Z^2 for u prime to N, so      *)
(* EIS1G_BOUNDED applies). Hence the main statement: a modular form of       *)
(* weight one with character chi and a_n = sum_(d | n) chi(d) for n >= 1.    *)
(* ------------------------------------------------------------------------- *)

let EIS1CHI_BOUNDED_SLASH = prove
 (`!N chi A.
        primchar N chi /\ chi(N - 1) = --Cx(&1) /\
            A IN group_carrier modular_group
        ==> bounded_at_infinity (modular_slash (&1) A (eis1chi N chi))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`] PRIMCHAR_ODD_GE2_E1C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_slash (&1) A (eis1chi N chi)`;
    `\t. inv(--(Cx(&4) * Cx pi * ii) * gsum N (\n.
      cnj((chi:num->complex) n)) 1) *
         vsum {u | u < N} (\u. cnj(chi u) * eis1g N (rowmul (&0,&u) A) t)`]
   BOUNDED_AT_INFINITY_EQ) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EIS1CHI_SLASH_E1C] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_SYM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(chi:num->complex) u = Cx(&0)` THEN
  ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; BOUNDED_AT_INFINITY_CONST] THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC EIS1G_BOUNDED THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int` SUBST_ALL_TAC)))) THEN
  UNDISCH_TAC `ring_mat2 a b c d IN group_carrier modular_group` THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; rowmul; FST; SND; RING_MAT2_COMPONENT;
              INT_MUL_LZERO; INT_ADD_LID] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&N:int) divides &u` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&N:int) divides &u * d`; `(&N:int) divides &u * c`;
      `a * d - b * c:int = &1`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM num_divides] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:num` o MATCH_MP DIRICHLET_CHARACTER_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`u:num`; `N:num`]
   (NUMBER_RULE `!b N. coprime(b,N) /\ N divides b ==> N = 1`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EIS1CHI_QCOEFF = prove
 (`!N chi. primchar N chi /\ chi(N - 1) = --Cx(&1)
           ==> qcoefficient (&1) (eis1chi N chi) = eis1chicoeff N chi`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EIS1CHI_QEXP THEN ASM_REWRITE_TAC[]);;

let EIS1CHI_MODULAR_FORM = prove
 (`!N chi. primchar N chi /\ chi(N - 1) = --Cx(&1)
           ==> modular_form_char 1 N chi (eis1chi N chi)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `eis1chicoeff N chi`] THEN
    REWRITE_TAC[REAL_LT_01] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EIS1CHI_QEXP THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EIS1CHI_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EIS1CHI_BOUNDED_SLASH THEN
    ASM_REWRITE_TAC[]]);;
the_interface := mf_eis1chi_saved_interface;;
