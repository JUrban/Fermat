(* ========================================================================= *)
(* Langlands-Tunnell at 3: lemmas for the chain to the statement of          *)
(* Langlands-Tunnell at 3 from a classical weight one form in place of the   *)
(* holomorphic adelic realization (joining and replaying of proofs of the    *)
(* tree).                                                                    *)
(*                                                                           *)
(* The reduction of the statement of Langlands-Tunnell at 3 in               *)
(* FLT/lthltreduction.ml asks, in lt_descent_pair, for holomorphic weight    *)
(* one adelic realizations over Qr = subfield_generated real_ring {} of a    *)
(* Hecke eigensystem and of its twist by chi_-3                              *)
(* (is_cusp_holomorphic_realization, FLT/cuspgeneral.ml).                    *)
(* The chain uses a realization at two places, both times only through       *)
(* WEIGHT_ONE_EIGENFORM_OF_REALIZATION (FLT/cuspweightone.ml), whose         *)
(* conclusion is that of W1_ENGINE (FLT/mf_weightone.ml): in the lemma       *)
(* LT_G3_RESIDUAL of the pinning theorem (FLT/ltresidual.ml) and, through    *)
(* WEIGHT_ONE_CUSP_FORM_OF_IS_CUSP_GENERAL (FLT/cuspw1general.ml), in        *)
(* LT_WT1_OF_DESCENT_PAIR (FLT/ltwt1assembly.ml). The hypotheses of          *)
(* W1_ENGINE: a function f on the upper half plane with cusp_form_char 1 M   *)
(* chi_-3 f, 3 | M, not identically zero there, whose q-coefficients satisfy *)
(* the Hecke relations                                                       *)
(*   a_(p n) + chi_-3(p) a_(n / p) = al(p) a_n  (a_(n / p) = 0 unless p | n) *)
(* with given eigenvalues al(p) at the primes p outside a finite set B that  *)
(* do not divide M ("a classical form for the eigenvalues al").              *)
(*                                                                           *)
(* lt_weight_one_form_pair L e                                               *)
(*     The predicate lt_descent_pair L e with the two realizations replaced  *)
(*     by classical forms for the eigenvalues c p * a(lt_rat_prime L p),     *)
(*     c = 1 and c = chi_-3 ("the classical pair").                          *)
(* LT_PINNING_OF_WEIGHT_ONE_FORM, LTWF_FORM_PAIR_PINNED, MG_S_LT_WT1         *)
(*     The pinning theorem from a classical form and the weight one          *)
(*     statement LT_WT1 from the classical pair rest on the residual         *)
(*     representations: they stand in FLT/mg_s_ltjoin.ml.                    *)
(* LT_CENTRAL_CHARACTER_OF_CONDITIONAL_RANKIN                                *)
(*     The central character theorem LT_CENTRAL_CHARACTER_OF_RANKIN          *)
(*     (FLT/ltcentralchar.ml) with the Rankin estimate (P4) assumed only     *)
(*     if b(p) = 1 at almost all primes p, the one case in which the proof   *)
(*     uses it.                                                              *)
(*                                                                           *)
(* Replayed proofs (the text of the original with the change named in the    *)
(* section comment); the original is given on the right:                     *)
(*   LTWF_CUSP_FORM_CHAR_CONG, LTWF_CHI3_DIRICHLET, LTWF_CHI3_DILATE,        *)
(*   LTWF_CHI3_UOP, LTWF_CHI3_BASICS, LTWF_CHI3_DEPRIVE,                     *)
(*   LTWF_CHI3_DEPRIVE_SET          local lemmas W1_... of W1_ENGINE         *)
(*   LTWF_DEPLETE_EIGEN, LTWF_INTEGRAL, LTWF_ZS_EIGEN                        *)
(*                                  local lemmas W1C_... of WEIGHT_ONE_CUSP_ *)
(*                                  FORM_OF_IS_CUSP_GENERAL                  *)
(*                                  (FLT/cuspw1general.ml)                   *)
(*   LTWF_ZSQRTD_COEFFICIENTS       the second half of the proof of that     *)
(*                                  theorem                                  *)
(*   LTWF_CC_MAIN                   LTCC_MAIN (FLT/ltcentralchar.ml)         *)
(*   LT_CENTRAL_CHARACTER_OF_CONDITIONAL_RANKIN                              *)
(*                                  LT_CENTRAL_CHARACTER_OF_RANKIN           *)
(* New proofs are only LTWF_ZSQRTD_FORM_OF_WEIGHT_ONE_FORM (W1_ENGINE joined *)
(* with LTWF_ZSQRTD_COEFFICIENTS) and the two derivations at the end of the  *)
(* file.                                                                     *)
(*                                                                           *)
(* The file needs FLT/lthltreduction.ml (which loads FLT/dstamefam.ml,       *)
(* then FLT/ltwt1assembly.ml and with it FLT/ltresidual.ml) and              *)
(* FLT/ltcentralchar.ml, which adds no other file. It sets its own numeral   *)
(* priorities after the needs lines and restores the interface at the end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 16 theorems of this file are kept.  *)

needs "FLT/lthltreduction.ml";;
needs "FLT/ltcentralchar.ml";;

let ltweightoneform_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* From complex coefficients to coefficients in Z[sqrt -2]. The first seven  *)
(* lemmas are the local lemmas W1_CUSP_FORM_CHAR_CONG, W1_CHI3_DIRICHLET,    *)
(* W1_CHI3_DILATE, W1_CHI3_UOP, W1_CHI3_BASICS, W1_CHI3_DEPRIVE and          *)
(* W1_CHI3_DEPRIVE_SET of W1_ENGINE in FLT/mf_weightone.ml (repeated as      *)
(* local lemmas of WEIGHT_ONE_CUSP_FORM_OF_IS_CUSP_GENERAL in                *)
(* FLT/cuspw1general.ml): a form of weight k with character chi_-3 can be    *)
(* deprived of the coefficients at the multiples of the primes of a finite   *)
(* set, at a level with the same prime divisors and these primes. The next   *)
(* three are the local lemmas W1C_DEPLETE_EIGEN, W1C_INTEGRAL and            *)
(* W1C_ZS_EIGEN of WEIGHT_ONE_CUSP_FORM_OF_IS_CUSP_GENERAL (copies; names    *)
(* changed only). Its local lemmas W1C_LT_IOTA_INJ and W1C_LT_IOTA_REAL are  *)
(* LTWA_IOTA_INJ and LTWA_IOTA_REAL of FLT/ltwt1assembly.ml, which are used  *)
(* here.                                                                     *)
(* ------------------------------------------------------------------------- *)

let LTWF_CUSP_FORM_CHAR_CONG = prove
 (`!k N (chi:num->complex) (chi':num->complex) (f:complex->complex).
        ~(N = 0) /\ (!a. coprime(a,N) ==> chi a = chi' a) /\
        cusp_form_char k N chi f
        ==> cusp_form_char k N chi' f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[GAMMA0_D_RESIDUE]);;

let LTWF_CHI3_DIRICHLET = prove
 (`dirichlet_character 3 (\n. Cx(real_of_int(chi_neg_three n)))`,
  REWRITE_TAC[dirichlet_character; CHI_NEG_THREE_VALUES; CHI_NEG_THREE_MUL;
              int_mul_th; CX_MUL; CX_INJ] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`n:num`; `3`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `q = n DIV 3` THEN ABBREV_TAC `r = n MOD 3` THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[chi_neg_three] THEN
  SUBGOAL_THEN `(q * 3 + r) MOD 3 = r` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `r = 0 \/ r = 1 \/ r = 2` MP_TAC THENL
   [UNDISCH_TAC `r < 3` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ; int_of_num_th; int_neg_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; COPRIME_LMUL; COPRIME_REFL; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  SIMP_TAC[PRIME_COPRIME_EQ; PRIME_CONV `prime 3`; DIVIDES_MOD; ARITH_EQ;
           MOD_MULT_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LTWF_CHI3_DILATE = prove
 (`!k N0 N d (f:complex->complex).
        ~(N0 = 0) /\ ~(N = 0) /\ ~(d = 0) /\ 3 divides N0 /\
        (N0 * d) divides N /\
        cusp_form_char k N0 (\n. Cx(real_of_int(chi_neg_three n))) f
        ==> cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n)))
              (\z. f(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `chi0 = \a. if coprime(a,N0)
                         then Cx(real_of_int(chi_neg_three a)) else Cx(&0)`
                             THEN
  SUBGOAL_THEN `dirichlet_character N0 (chi0:num->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "chi0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
    EXISTS_TAC `3` THEN ASM_REWRITE_TAC[LTWF_CHI3_DIRICHLET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N0:num) divides N` ASSUME_TAC THENL
   [UNDISCH_TAC `((N0:num) * (d:num)) divides (N:num)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORM_CHAR_DILATE_LIFT THEN
  MAP_EVERY EXISTS_TAC [`N0:num`; `chi0:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN EXPAND_TAC "chi0" THEN
    SUBGOAL_THEN `coprime(a:num,N0)` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC COPRIME_DIVISORS THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `N:num`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    MATCH_MP_TAC LTWF_CUSP_FORM_CHAR_CONG THEN
    EXISTS_TAC `\n. Cx(real_of_int(chi_neg_three n))` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi0" THEN SIMP_TAC[]]);;

let LTWF_CHI3_UOP = prove
 (`!k N p (f:complex->complex).
        ~(N = 0) /\ ~(p = 0) /\ 3 divides N /\ p divides N /\
        cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
        ==> cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n)))
              (uop p k f)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `chi0 = \a. if coprime(a,N)
                         then Cx(real_of_int(chi_neg_three a)) else Cx(&0)`
                             THEN
  SUBGOAL_THEN `dirichlet_character N (chi0:num->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "chi0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
    EXISTS_TAC `3` THEN ASM_REWRITE_TAC[LTWF_CHI3_DIRICHLET];
    ALL_TAC] THEN
  MATCH_MP_TAC LTWF_CUSP_FORM_CHAR_CONG THEN
  EXISTS_TAC `chi0:num->complex` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "chi0" THEN SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC UOP_CUSP_FORM_CHAR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LTWF_CUSP_FORM_CHAR_CONG THEN
  EXISTS_TAC `\n. Cx(real_of_int(chi_neg_three n))` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi0" THEN SIMP_TAC[]);;

let LTWF_CHI3_BASICS = prove
 (`!k N (f:complex->complex).
        ~(N = 0) /\ 3 divides N /\
        cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
        ==> qexp1 f /\ cusp_form k (congruence_subgroup_1 N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `chi0 = \a. if coprime(a,N)
                         then Cx(real_of_int(chi_neg_three a)) else Cx(&0)`
                             THEN
  SUBGOAL_THEN `dirichlet_character N (chi0:num->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "chi0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
    EXISTS_TAC `3` THEN ASM_REWRITE_TAC[LTWF_CHI3_DIRICHLET];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char k N (chi0:num->complex) f` ASSUME_TAC THENL
   [MATCH_MP_TAC LTWF_CUSP_FORM_CHAR_CONG THEN
    EXISTS_TAC `\n. Cx(real_of_int(chi_neg_three n))` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi0" THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_MESON_TAC[QEXP1_CUSP_CHAR; CUSP_FORM_CHAR_GAMMA1]);;

let LTWF_CHI3_DEPRIVE = prove
 (`!k N q (f:complex->complex).
        1 <= k /\ ~(N = 0) /\ ~(q = 0) /\ 3 divides N /\
        cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
        ==> ?g. cusp_form_char k (N * q * q)
                  (\n. Cx(real_of_int(chi_neg_three n))) g /\
                qcoefficient (&1) g =
                (\n. if q divides n then Cx(&0) else qcoefficient (&1) f n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!M. ~(M = 0) /\ (N:num) divides M
                    ==> cusp_form_char k M
                          (\n. Cx(real_of_int(chi_neg_three n))) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `N:num`; `M:num`; `1`; `f:complex->complex`]
           LTWF_CHI3_DILATE) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((N:num) * (q:num) = 0) /\ ~(N * q * q = 0) /\
                3 divides N * q /\ 3 divides N * q * q`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `h = uop q k (f:complex->complex)` THEN
  SUBGOAL_THEN `cusp_form_char k ((N:num) * (q:num))
                  (\n. Cx(real_of_int(chi_neg_three n))) h`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC LTWF_CHI3_UOP THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char k ((N:num) * (q:num) * q)
                  (\n. Cx(real_of_int(chi_neg_three n)))
                  (\z. (h:complex->complex)(Cx(&q) * z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTWF_CHI3_DILATE THEN EXISTS_TAC `(N:num) * (q:num)` THEN
    ASM_REWRITE_TAC[GSYM MULT_ASSOC; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char k ((N:num) * (q:num) * q)
                  (\n. Cx(real_of_int(chi_neg_three n))) f`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex) /\ qexp1 (h:complex->complex) /\
                qexp1 (\z. (h:complex->complex)(Cx(&q) * z)) /\
                modular_form k (congruence_subgroup_1 N) f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `N:num`; `f:complex->complex`]
      LTWF_CHI3_BASICS) THEN
    MP_TAC(SPECL [`k:num`; `(N:num) * (q:num)`; `h:complex->complex`]
      LTWF_CHI3_BASICS) THEN
    MP_TAC(SPECL [`k:num`; `(N:num) * (q:num) * q`;
                  `\z. (h:complex->complex)(Cx(&q) * z)`]
      LTWF_CHI3_BASICS) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) h =
      \n. qcoefficient (&1) f ((q:num) * n)` ASSUME_TAC
      THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC GAMMA1_UOP_QCOEFF THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\z. (f:complex->complex) z - h(Cx(&q) * z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `\z. (h:complex->complex)(Cx(&q) * z)`]
         QEXP1_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`q:num`; `h:complex->complex`] QCOEFF_DILATE_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  ASM_CASES_TAC `(q:num) divides n` THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT; COMPLEX_SUB_REFL]);;

let LTWF_CHI3_DEPRIVE_SET = prove
 (`!Q k N (f:complex->complex).
        FINITE Q /\ (!q. q IN Q ==> prime q) /\
        1 <= k /\ ~(N = 0) /\ 3 divides N /\
        cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
        ==> ?M g. ~(M = 0) /\ N divides M /\
                  (!p. prime p ==> (p divides M <=> p divides N \/ p IN Q)) /\
                  cusp_form_char k M (\n. Cx(real_of_int(chi_neg_three n))) g
                      /\
                  qcoefficient (&1) g =
                  (\n. if ?q. q IN Q /\ q divides n then Cx(&0)
                       else qcoefficient (&1) f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!q. q IN Q ==> prime q` THEN
  UNDISCH_TAC `FINITE(Q:num->bool)` THEN
  SPEC_TAC(`Q:num->bool`,`Q:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; FUN_EQ_THM] THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `Q:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num`
    (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `q:num`; `g:complex->complex`]
    LTWF_CHI3_DEPRIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ASM_MESON_TAC[DIVIDES_TRANS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`M * q * q:num`; `h:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    REWRITE_TAC[DIVIDES_REFL];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; IN_INSERT; DIVIDES_PRIME_PRIME] THEN
    TRY(CONV_TAC TAUT);
    REWRITE_TAC[FUN_EQ_THM; IN_INSERT; RIGHT_OR_DISTRIB; EXISTS_OR_THM;
                UNWIND_THM2] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(q:num) divides n` THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_REWRITE_TAC[]]);;

let LTWF_DEPLETE_EIGEN = prove
 (`!M (c:num->complex).
     formal_hecke_eigensystem complex_ring
       (\l. if l divides M then Cx(&0)
            else Cx(real_of_int(chi_neg_three l))) c
     ==> formal_hecke_eigensystem complex_ring
           (\l. if l divides M then Cx(&0)
                else Cx(real_of_int(chi_neg_three l)))
           (\n. if coprime(n,M) then c n else Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV;
              BETA_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COPRIME_1] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `n:num`]) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(l:num) divides M` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~coprime(l * n:num,M) /\ ~coprime(l:num,M)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[COPRIME_LMUL] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    DISCH_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COPRIME_LMUL] THEN
  ASM_CASES_TAC `(l:num) divides n` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `coprime(n DIV l,M) <=> coprime(n:num,M)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [GSYM th]) THEN
      ASM_REWRITE_TAC[COPRIME_LMUL];
      ALL_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let LTWF_INTEGRAL = prove
 (`!(e:num->complex) (d:num->complex).
     formal_hecke_eigensystem complex_ring e d /\
     (!l. prime l ==> ?x. e l = lt_iota x) /\
     (!l. prime l ==> ?x. d l = lt_iota x) /\ (?x. d 0 = lt_iota x)
     ==> !n. ?x. d n = lt_iota x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!A B C W:complex.
      (?x. A = lt_iota x) /\ (?x. B = lt_iota x) /\
      (?x. C = lt_iota x) /\ (?x. W = lt_iota x)
      ==> ?x. A * B - C * W = lt_iota x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_AND_EXISTS_THM] THEN
    REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:int#int`; `x2:int#int`; `x3:int#int`; `x4:int#int`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_add (zsqrtd_ring(--(&2)))
        (ring_mul (zsqrtd_ring(--(&2))) x1 x2)
        (--FST(ring_mul (zsqrtd_ring(--(&2))) x3 x4),
         --SND(ring_mul (zsqrtd_ring(--(&2))) x3 x4))` THEN
    SUBGOAL_THEN `!y:int#int. lt_iota(--FST y,--SND y) = --lt_iota y`
     (fun th -> REWRITE_TAC[th; LT_IOTA_HOMOMORPHISM]) THENL
     [REWRITE_TAC[lt_iota; FST; SND; int_neg_th; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(n:num) = 0` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(n:num) = 1` THENL
   [EXISTS_TAC `(&1:int,&0:int)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[lt_iota; FST; SND; int_of_num_th] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; MULT_EQ_1; DE_MORGAN_THM]) THEN
  SUBGOAL_THEN `(m:num) < p * m /\ m DIV p < p * m` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `(k:num) <= m /\ 2 * m <= p * m /\ ~(m = 0)
      ==> m < p * m /\ k < p * m`) THEN
    ASM_SIMP_TAC[DIV_LE; LE_MULT_RCANCEL; PRIME_GE_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
   `a + b * c:complex = d ==> a = d - b * c`)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  EXISTS_TAC `(&0:int,&0:int)` THEN
  REWRITE_TAC[lt_iota; FST; SND; int_of_num_th] THEN
  CONV_TAC COMPLEX_RING);;

let LTWF_ZS_EIGEN = prove
 (`!(e:num->complex) (d:num->complex) (ez:num->int#int) (cz:num->int#int).
     formal_hecke_eigensystem complex_ring e d /\
     (!n. d n = lt_iota(cz n)) /\ (!l. prime l ==> e l = lt_iota(ez l))
     ==> formal_hecke_eigensystem (zsqrtd_ring(--(&2))) ez cz`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[CONJUNCT1(SPEC `--(&2):int` ZSQRTD_RING); IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM LTWA_IOTA_INJ] THEN
  REWRITE_TAC[LT_IOTA_HOMOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `n:num`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC `--(&2):int` ZSQRTD_RING));
              LTWA_IOTA_REAL; int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* LTWF_ZSQRTD_COEFFICIENTS is the part of the proof of                      *)
(* WEIGHT_ONE_CUSP_FORM_OF_IS_CUSP_GENERAL after its use of                  *)
(* WEIGHT_ONE_EIGENFORM_OF_REALIZATION, as a statement of its own. Its       *)
(* hypotheses are what W1_ENGINE concludes (a form g of level M with         *)
(* character chi_-3 whose q-coefficients c are a normalized formal Hecke     *)
(* eigensystem with c p = a p at the primes p not dividing 3 M; the two      *)
(* conjuncts cusp_form 1 (congruence_subgroup_1 M) g and c 0 = 0 of that     *)
(* conclusion are not needed) and: a l is in lt_iota(Z[sqrt -2]) at the      *)
(* primes l outside a finite set t all of whose nonzero elements divide M.   *)
(* Then the form deprived of the primes dividing M has coefficients          *)
(* lt_iota(c' j) for a formal Hecke eigensystem c' over Z[sqrt -2]. In the   *)
(* original the eigenvalues are lt_iota(a P) at every prime; here the primes *)
(* of t divide M, so they do not occur among the l with coprime(l,M). With   *)
(* W1_ENGINE this gives LTWF_ZSQRTD_FORM_OF_WEIGHT_ONE_FORM, the counterpart *)
(* of LTWA_WEIGHT_ONE_FORM_OF_REALIZATION (FLT/ltwt1assembly.ml) for a       *)
(* classical form.                                                           *)
(* ------------------------------------------------------------------------- *)

let LTWF_ZSQRTD_COEFFICIENTS = prove
 (`!M (g:complex->complex) (c:num->complex) (a:num->complex) (t:num->bool).
        ~(M = 0) /\ 3 divides M /\
        (!l. l IN t /\ ~(l = 0) ==> l divides M) /\
        cusp_form_char 1 M (\j. Cx(real_of_int(chi_neg_three j))) g /\
        (!j. qcoefficient (&1) g j = c j) /\
        formal_hecke_eigensystem complex_ring
          (\l. if l divides M then Cx(&0)
               else Cx(real_of_int(chi_neg_three l))) c /\
        (!p. prime p /\ ~(p divides 3 * M) ==> c p = a p) /\
        (!l. prime l /\ ~(l IN t) ==> ?x. a l = lt_iota x)
        ==> ?M' g' c'.
              ~(M' = 0) /\ 3 divides M' /\
              (!l. l IN t /\ ~(l = 0) ==> l divides M') /\
              cusp_form 1 (congruence_subgroup_1 M') g' /\
              cusp_form_char 1 M' (\j. Cx(real_of_int(chi_neg_three j))) g' /\
              (!j. qcoefficient (&1) g' j = lt_iota(c' j)) /\
              c' 0 = (&0:int,&0:int) /\
              formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
                (\l. if l divides M' then (&0:int,&0:int)
                     else (chi_neg_three l,&0:int)) c' /\
              !p. prime p /\ ~(p divides 3 * M') ==> lt_iota(c' p) = a p`,
  let Z0 = REWRITE_RULE[int_of_num_th] (SPEC `&0:int` LTWA_IOTA_REAL) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{q:num | prime q /\ q divides (M:num)}`; `1:num`; `M:num`;
                 `g:complex->complex`] LTWF_CHI3_DEPRIVE_SET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; LE_REFL] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{q:num | q <= M}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[DIVIDES_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M':num` (X_CHOOSE_THEN `g':complex->complex`
    STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN `!l. prime l ==> (l divides M' <=> l divides (M:num))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (?q. (prime q /\ q divides M) /\ q divides n) <=>
        ~coprime(n,M:num)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_PRIME_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~coprime(0,M:num)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `3 divides (M:num)` THEN ASM_REWRITE_TAC[DIVIDES_ONE] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\l. if l divides (M:num) then Cx(&0)
         else Cx(real_of_int(chi_neg_three l))`;
    `\n. if coprime(n,M:num) then (c:num->complex) n else Cx(&0)`]
   LTWF_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LTWF_DEPLETE_EIGEN] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [EXISTS_TAC `(&0:int,&0:int)` THEN REWRITE_TAC[Z0];
        EXISTS_TAC `(chi_neg_three l,&0:int)` THEN
        REWRITE_TAC[LTWA_IOTA_REAL]];
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `(c:num->complex) l = a l` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_COPRIME_EQ;
                        DIVIDES_PRIME_PRIME; PRIME_3];
          ALL_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `coprime(l,M:num)` THEN
        ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_IMP_NZ];
        EXISTS_TAC `(&0:int,&0:int)` THEN REWRITE_TAC[Z0]];
      EXISTS_TAC `(&0:int,&0:int)` THEN ASM_REWRITE_TAC[Z0]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cz:num->int#int` (LABEL_TAC "sk")) THEN
  SUBGOAL_THEN `3 divides (M':num)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`M':num`; `g':complex->complex`; `cz:num->int#int`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `M:num` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`1:num`; `M':num`; `g':complex->complex`]
      LTWF_CHI3_BASICS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN ASM_REWRITE_TAC[COND_SWAP];
    USE_THEN "sk" (MP_TAC o SPEC `0:num`) THEN
    UNDISCH_TAC `~coprime(0,M:num)` THEN SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM Z0; LTWA_IOTA_INJ] THEN MESON_TAC[];
    MATCH_MP_TAC LTWF_ZS_EIGEN THEN
    MAP_EVERY EXISTS_TAC
     [`\l. if l divides (M:num) then Cx(&0)
           else Cx(real_of_int(chi_neg_three l))`;
      `\n. if coprime(n,M:num) then (c:num->complex) n else Cx(&0)`] THEN
    ASM_SIMP_TAC[LTWF_DEPLETE_EIGEN] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[Z0; LTWA_IOTA_REAL];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((p:num) divides M)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((p:num) divides 3 * M')` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((p:num) divides 3 * M) /\ coprime(p,M:num)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((p:num) divides 3 * M')` THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_COPRIME_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "sk" (MP_TAC o SPEC `p:num`) THEN
    UNDISCH_TAC `coprime(p,M:num)` THEN SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);;

let LTWF_ZSQRTD_FORM_OF_WEIGHT_ONE_FORM = prove
 (`!N (f:complex->complex) B (a:num->complex) (t:num->bool).
        ~(N = 0) /\ 3 divides N /\
        cusp_form_char 1 N (\n. Cx(real_of_int(chi_neg_three n))) f /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\ FINITE B /\
        (!p n. prime p /\ ~(p IN B) /\ ~(p divides N)
               ==> qcoefficient (&1) f (p * n) +
                   Cx(real_of_int(chi_neg_three p)) *
                   (if p divides n then qcoefficient (&1) f (n DIV p)
                    else Cx(&0)) =
                   a p * qcoefficient (&1) f n) /\
        FINITE t /\
        (!l. prime l /\ ~(l IN t) ==> ?x. a l = lt_iota x)
        ==> ?M g c. ~(M = 0) /\ 3 divides M /\
                    (!l. l IN t /\ ~(l = 0) ==> l divides M) /\
                    cusp_form 1 (congruence_subgroup_1 M) g /\
                    cusp_form_char 1 M
                      (\j. Cx(real_of_int(chi_neg_three j))) g /\
                    (!j. qcoefficient (&1) g j = lt_iota(c j)) /\
                    c 0 = (&0:int,&0:int) /\
                    formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
                      (\l. if l divides M then (&0:int,&0:int)
                           else (chi_neg_three l,&0:int)) c /\
                    !p. prime p /\ ~(p divides 3 * M)
                        ==> lt_iota(c p) = a p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `f:complex->complex`; `B:num->bool`; `a:num->complex`;
    `t:num->bool`] W1_ENGINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `g:complex->complex`
    (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC LTWF_ZSQRTD_COEFFICIENTS THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `g:complex->complex`; `c:num->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classical pair. lt_weight_one_form_pair L e is lt_descent_pair L e of *)
(* FLT/lthltreduction.ml with the two holomorphic realizations over Qr       *)
(* replaced by classical forms: for c = 1 and for c = chi_-3 a nonzero form  *)
(* of weight one with character chi_-3 that satisfies the Hecke relations    *)
(* with the eigenvalues c p * a(lt_rat_prime L p) at almost all primes p     *)
(* (the hypotheses of W1_ENGINE).                                            *)
(* ------------------------------------------------------------------------- *)

let lt_weight_one_form_pair = new_definition
 `lt_weight_one_form_pair (L:A ring) (e:(A->A)->int^2^2) <=>
        let Q0 = subfield_generated L {} in
        let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
        ?N a b.
          hecke_eigensystem Q0 complex_ring (N,a,b) /\
          agrees_away_from_finite K6
            (formal_base_change (Q0,K6) I complex_ring (N,a,b))
            (eigensystem_map lt_iota
               (lt_lift_trace_seed L e (lt_quat_h L e))) /\
          (?s. FINITE s /\
               !p. prime p /\ ~(p IN s)
                   ==> b(lt_rat_prime L p) =
                       Cx(real_of_int(chi_neg_three p))) /\
          (!c. c = (\p:num. Cx(&1)) \/
               c = (\p. Cx(real_of_int(chi_neg_three p)))
               ==> ?M f B.
                     ~(M = 0) /\ 3 divides M /\
                     cusp_form_char 1 M
                       (\n. Cx(real_of_int(chi_neg_three n))) f /\
                     ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                         FINITE B /\
                     !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                           ==> qcoefficient (&1) f (p * n) +
                               Cx(real_of_int(chi_neg_three p)) *
                               (if p divides
                                n then qcoefficient (&1) f (n DIV p)
                                else Cx(&0)) =
                               (c p * a(lt_rat_prime L p)) *
                               qcoefficient (&1) f n)`;;

(* ------------------------------------------------------------------------- *)
(* The central character theorem with the Rankin estimate assumed only where *)
(* it is used. LTWF_CC_MAIN and LT_CENTRAL_CHARACTER_OF_CONDITIONAL_RANKIN   *)
(* are LTCC_MAIN and LT_CENTRAL_CHARACTER_OF_RANKIN of FLT/ltcentralchar.ml  *)
(* with the hypothesis (P4) (the bound for the sums of |a(p)|^2 p^-x)        *)
(* replaced by "if b(p) = 1 at almost all primes p then (P4)". The proof of  *)
(* LTCC_MAIN uses (P4) only in the second case of LTCC_CHARACTER_DICHOTOMY,  *)
(* where b = 1 at the primes outside s4 UNION s3; there the new hypothesis   *)
(* gives C and s, and the proof goes on as before. The last two theorems     *)
(* derive the statements of LTCC_MAIN and LT_CENTRAL_CHARACTER_OF_RANKIN     *)
(* from the variants (so the variants are the stronger theorems).            *)
(* ------------------------------------------------------------------------- *)

let LTWF_CC_MAIN = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) a b.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     (?t. FINITE t /\
          !l Q. prime l /\ ~(l IN t) /\
                prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
                ==> frobenius_element(subfield_generated L {},L) I
                      (ring_of_integers L) Q IN
                    group_carrier
                     (galois_group(subfield_generated L {},L) I) /\
                    ring_matrix_det (integer_mod_ring 3)
                     (e(frobenius_element
                         (subfield_generated L {},L) I
                         (ring_of_integers L) Q)) =
                    ring_of_num (integer_mod_ring 3) l /\
                    satake_pow complex_ring
                     (lt_rel_deg
                       (galois_group(subfield_generated L {},L) I)
                       (lt_quat_h L e)
                       (frobenius_element
                         (subfield_generated L {},L) I
                         (ring_of_integers L) Q))
                     (a(lt_rat_prime L l)) (b(lt_rat_prime L l)) =
                    lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                     (lt_lift_of(e(group_pow
                       (galois_group(subfield_generated L {},L) I)
                       (frobenius_element
                         (subfield_generated L {},L) I
                         (ring_of_integers L) Q)
                       (lt_rel_deg
                         (galois_group
                           (subfield_generated L {},L) I)
                         (lt_quat_h L e)
                         (frobenius_element
                           (subfield_generated L {},L) I
                           (ring_of_integers L) Q)))))) /\
                    ring_pow complex_ring (b(lt_rat_prime L l))
                     (lt_rel_deg
                       (galois_group(subfield_generated L {},L) I)
                       (lt_quat_h L e)
                       (frobenius_element
                         (subfield_generated L {},L) I
                         (ring_of_integers L) Q)) =
                    lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
                     (lt_lift_of(e(group_pow
                       (galois_group(subfield_generated L {},L) I)
                       (frobenius_element
                         (subfield_generated L {},L) I
                         (ring_of_integers L) Q)
                       (lt_rel_deg
                         (galois_group
                           (subfield_generated L {},L) I)
                         (lt_quat_h L e)
                         (frobenius_element
                           (subfield_generated L {},L) I
                           (ring_of_integers L) Q))))))) /\
     (?d omega s. dirichlet_character d omega /\ FINITE s /\
                  !p. prime p /\ ~(p IN s)
                      ==> b(lt_rat_prime L p) = omega p) /\
     ((?s. FINITE s /\
           !p. prime p /\ ~(p IN s) ==> b(lt_rat_prime L p) = Cx(&1))
      ==> ?C s. FINITE s /\
                !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(a(lt_rat_prime L p)) pow 2 *
                               &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(a(lt_rat_prime L p)) pow 2 *
                               &p rpow (--x))
                        <= log(&1 / (x - &1)) + C)
     ==> ?s. FINITE s /\
             !p. prime p /\ ~(p IN s)
                 ==> b(lt_rat_prime L p) = Cx(real_of_int(chi_neg_three p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t0:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "rel")))
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `omega:num->complex`
         (X_CHOOSE_THEN `s3:num->bool` STRIP_ASSUME_TAC)))
       (LABEL_TAC "rankin0")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`d:num`; `omega:num->complex`; `t0 UNION s3:num->bool`]
    LTCC_CHARACTER_DICHOTOMY) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(omega:num->complex) p = b(lt_rat_prime (L:B ring) p)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
      CONJUNCT2) THEN
    USE_THEN "rel" (MP_TAC o SPECL [`p:num`; `Q:B->bool`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    MP_TAC(ISPECL
     [`L:B ring`; `e:(B->B)->int^2^2`;
      `(a:(B->bool)->complex)(lt_rat_prime L p)`;
      `(b:(B->bool)->complex)(lt_rat_prime L p)`;
      `frobenius_element(subfield_generated (L:B ring) {},L) I
         (ring_of_integers L) Q`;
      `p:num`] LTCC_PRIME_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `s4:num->bool`
    STRIP_ASSUME_TAC)) THENL
   [EXISTS_TAC `s4 UNION s3:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN s4) /\ ~(p IN s3)
        ==> (b:(B->bool)->complex)(lt_rat_prime L p) = Cx(&1)`
  (LABEL_TAC "one") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "rankin0" MP_TAC THEN ANTS_TAC THENL
   [EXISTS_TAC `s4 UNION s3:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM];
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `s:num->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rankin"))))] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LTCC_REFLECTION_EXISTS) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP LTCC_GL2F3_ISOMORPHIC_SIZE) THEN
  MP_TAC(ISPECL [`L:B ring`; `a0:B->B`; `12`] LTCC_FROBENIUS_DENSITY_RAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTCC_REFLECTION_DIVISION_CARD THEN
    EXISTS_TAC `e:(B->B)->int^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `dr:num->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "dr") (LABEL_TAC "densr")))) THEN
  MP_TAC(ISPECL [`L:B ring`; `I:B->B`; `1`] LTCC_FROBENIUS_DENSITY_RAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GALOIS_GROUP_I] THEN
    MP_TAC(ISPEC
     `galois_group(subfield_generated (L:B ring) {},L) I`
     LTCC_IDENTITY_DIVISION_CARD) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `di:num->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "di") (LABEL_TAC "densi")))) THEN
  SUBGOAL_THEN
   `!m. ~(m IN t0) /\ ~(m IN s4) /\ ~(m IN s3)
        ==> (m IN dr
             ==> norm((a:(B->bool)->complex)(lt_rat_prime L m)) pow 2 = &4 /\
                 m MOD 3 = 2) /\
            (m IN di
             ==> norm((a:(B->bool)->complex)(lt_rat_prime L m)) pow 2 = &4 /\
                 m MOD 3 = 1)`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "dr" (MP_TAC o SPEC `m:num`);
      USE_THEN "di" (MP_TAC o SPEC `m:num`)] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Q:B->bool`
     (X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC))) THEN
    USE_THEN "rel" (MP_TAC o SPECL [`m:num`; `Q:B->bool`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    USE_THEN "one" (MP_TAC o SPEC `m:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
    MP_TAC(ISPECL
     [`L:B ring`; `e:(B->B)->int^2^2`; `a0:B->B`;
      `(a:(B->bool)->complex)(lt_rat_prime L m)`;
      `(b:(B->bool)->complex)(lt_rat_prime L m)`;
      `frobenius_element(subfield_generated (L:B ring) {},L) I
         (ring_of_integers L) Q`;
      `m:num`; `g:B->B`] LTCC_DIVISION_PRIME_VALUES) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m. norm((a:(B->bool)->complex)(lt_rat_prime L m)) pow 2`;
    `s:num->bool`; `t0 UNION s4 UNION s3 UNION s:num->bool`;
    `dr:num->bool`; `di:num->bool`; `C:real`; `C1:real`; `C2:real`]
   LTCC_SECOND_MOMENT_BOUND) THEN
  ASM_REWRITE_TAC[FINITE_UNION; REAL_LE_POW_2; IN_UNION; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o SPEC `m:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_CASES_TAC `(m:num) IN di` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[] THEN ARITH_TAC;
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o SPEC `m:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[]]);;

let LT_CENTRAL_CHARACTER_OF_CONDITIONAL_RANKIN = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     let Q0 = subfield_generated L {} in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism
       (galois_group(Q0,L) I,general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     hecke_eigensystem Q0 complex_ring (N,a,b) /\
     agrees_away_from_finite K6
       (formal_base_change (Q0,K6) I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e))) /\
     (?d omega s. dirichlet_character d omega /\ FINITE s /\
                  !p. prime p /\ ~(p IN s)
                      ==> b(lt_rat_prime L p) = omega p) /\
     ((?s. FINITE s /\
           !p. prime p /\ ~(p IN s) ==> b(lt_rat_prime L p) = Cx(&1))
      ==> ?C s. FINITE s /\
                !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(a(lt_rat_prime L p)) pow 2 *
                               &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(a(lt_rat_prime L p)) pow 2 *
                               &p rpow (--x))
                        <= log(&1 / (x - &1)) + C)
     ==> ?s. FINITE s /\
             !p. prime p /\ ~(p IN s)
                 ==> b(lt_rat_prime L p) = Cx(real_of_int(chi_neg_three p))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC LTWF_CC_MAIN THEN
  MAP_EVERY EXISTS_TAC
   [`e:(B->B)->int^2^2`; `a:(B->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LTCC_RELATIONS THEN EXISTS_TAC `N:B->bool` THEN
  ASM_REWRITE_TAC[]);;

the_interface := ltweightoneform_saved_interface;;
