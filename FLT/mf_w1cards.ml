(* ========================================================================= *)
(* The other weight-one theorems. The constant term of eis1chi               *)
(* (mf_eis1chi.ml) is -B_(1,chi)/2,                                          *)
(*                                                                           *)
(*   a_0 = -(sum_(a < N) a chi(a)) / (2 N)       (EIS1CHICOEFF_0),           *)
(*                                                                           *)
(* so WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD holds with every q-coefficient     *)
(* (WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL). The theorems                  *)
(* PRIMITIVE_FORM_OF_NEBENTYPUS_EIGEN (every weight k >= 1),                 *)
(* WEIGHT_ONE_NEWFORM_OF_EIGEN and WEIGHT_ONE_FUNCTIONAL_EQUATION_FRICKE are *)
(* readings of the newform theory with characters (mf_newchar.ml) and of the *)
(* functional equation under the Fricke involution (mf_lfunchar.ml) with the *)
(* Gamma1 nebentypus forms of mf_nebentypus.ml.                              *)
(*                                                                           *)
(*   VSUM_LINEAR_POW_W1C, VSUM_LINEAR_ROOT_W1C, COT_ROOTU_W1C,               *)
(*   EIS1CHICOEFF_0, WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL.               *)
(*                                                                           *)
(*   PRIMITIVE_FORM_OF_NEBENTYPUS_EIGEN, WEIGHT_ONE_NEWFORM_OF_EIGEN.        *)
(*                                                                           *)
(*   WEIGHT_ONE_FUNCTIONAL_EQUATION_FRICKE.                                  *)
(*                                                                           *)
(* Proofs. The constant term: pi cot(pi b/N) = pi i (1 + 2/(zeta^b - 1)),    *)
(* 1/(w - 1) = (1/N) sum_(a < N) a w^a for w^N = 1, and the Gauss sums of    *)
(* conj chi. The rest from NEWFORM_OF_EIGEN_CHAR, HECKEW_EIGENVALUE,         *)
(* GAMMA1_HAS_NEBENTYPUS_IFF_CHAR and LAMBDA0_FUNCTIONAL_EQUATION_CHAR.      *)
(* ========================================================================= *)

needs "FLT/mf_eis1chi.ml";;
needs "FLT/mf_nebentypus.ml";;
let mf_w1cards_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The constant term of the weight-one Eisenstein series with an odd         *)
(* primitive character. For w^N = 1 and w /= 1, sum_(a < N) a w^a = N/(w -   *)
(* 1) (VSUM_LINEAR_ROOT_W1C, from the telescoping identity                   *)
(* VSUM_LINEAR_POW_W1C), and pi cot(pi b/N) = pi i (1 + 2/(zeta^b - 1)) for  *)
(* N not dividing b (COT_ROOTU_W1C). With the Gauss sums of conj chi this    *)
(* gives a_0 = -(sum_(a < N) a chi(a))/(2 N) = -B_(1,chi)/2                  *)
(* (EIS1CHICOEFF_0), so WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD holds with every *)
(* q-coefficient (WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL).                 *)
(* ------------------------------------------------------------------------- *)

let VSUM_LINEAR_POW_W1C = prove
 (`!w n. (w - Cx(&1)) * vsum(0..n) (\a. Cx(&a) * w pow a) =
         Cx(&(SUC n)) * w pow (SUC n) - w * vsum(0..n) (\a. w pow a)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_LZERO;
                GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    POP_ASSUM MP_TAC THEN
    ONCE_REWRITE_TAC[CONJUNCT2 VSUM_CLAUSES_NUMSEG] THEN
    REWRITE_TAC[LE_0; complex_pow; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    CONV_TAC COMPLEX_RING]);;

let VSUM_LINEAR_ROOT_W1C = prove
 (`!w N. ~(N = 0) /\ w pow N = Cx(&1) /\ ~(w = Cx(&1))
         ==> vsum {a | a < N} (\a. Cx(&a) * w pow a) =
             Cx(&N) / (w - Cx(&1))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[NUMSEG_LT] THEN
  MP_TAC(SPECL [`w:complex`; `N - 1`] VSUM_LINEAR_POW_W1C) THEN
  MP_TAC(SPECL [`w:complex`; `N - 1`] VSUM_GP_BASIC) THEN
  SUBGOAL_THEN `SUC(N - 1) = N` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN
  SPEC_TAC(`vsum(0..N - 1) (\a. Cx(&a) * w pow a)`, `t:complex`) THEN
  SPEC_TAC(`vsum(0..N - 1) (\a. (w:complex) pow a)`, `s:complex`) THEN
  REPEAT GEN_TAC THEN UNDISCH_TAC `~(w = Cx(&1))` THEN
  CONV_TAC COMPLEX_FIELD);;

let COT_ROOTU_W1C = prove
 (`!N b. ~(N = 0) /\ ~(N divides b)
         ==> Cx pi * ccos(Cx pi * Cx(&b / &N)) / csin(Cx pi * Cx(&b / &N)) =
             Cx pi * ii * (Cx(&1) + Cx(&2) / (rootu N pow b - Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(rootu N pow b = Cx(&1))` MP_TAC THENL
   [ASM_MESON_TAC[ROOTU_POW_EQ_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rootu N pow b = cexp(ii * (Cx pi * Cx(&b / &N))) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[ROOTU_POW; GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_DIV] THEN UNDISCH_TAC `~(N = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ccos; csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
  MP_TAC(SPEC `ii * (Cx pi * Cx(&b / &N))` CEXP_NZ) THEN
  MP_TAC II_NZ THEN
  SPEC_TAC(`cexp(ii * (Cx pi * Cx(&b / &N)))`, `e:complex`) THEN
  GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let EIS1CHICOEFF_0 = prove
 (`!N chi. primchar N chi /\ chi(N - 1) = --Cx(&1)
           ==> eis1chicoeff N chi 0 =
               --(vsum {a | a < N} (\a. Cx(&a) * chi a)) / Cx(&(2 * N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eis1chicoeff] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`] PRIMCHAR_ODD_GE2_E1C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `primchar N (\n. cnj((chi:num->complex) n))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIMCHAR_CNJ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(gsum N (\n. cnj((chi:num->complex) n)) 1 = Cx(&0))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GSUM_CNJ_NONZERO]; ALL_TAC] THEN
  ABBREV_TAC `gt1 = gsum N (\n. cnj((chi:num->complex) n)) 1` THEN
  SUBGOAL_THEN
   `!m. gsum N (\n. cnj((chi:num->complex) n)) m = chi m * gt1`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "gt1" THEN
    MP_TAC(ISPECL [`N:num`; `\n. cnj((chi:num->complex) n)`; `m:num`]
      GSUM_PRIMITIVE) THEN
    ASM_REWRITE_TAC[CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:num->complex) 0 = Cx(&0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
     DIRICHLET_CHARACTER_EQ_0 th]) THEN
    REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vsum {b | b < N} (\b. cnj((chi:num->complex) b)) = Cx(&0)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (is_forall o concl)) THEN
    REWRITE_TAC[gsum; MULT_CLAUSES; complex_pow; COMPLEX_MUL_RID] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b < N
        ==> cnj((chi:num->complex) b) * eis1gzc N b 0 =
            Cx pi * ii * cnj(chi b) +
            Cx(&2) * Cx pi * ii / Cx(&N) *
            vsum {a | a < N}
              (\a. Cx(&a) * (cnj(chi b) * rootu N pow (b * a)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(chi:num->complex) b = Cx(&0)` THENL
     [ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(N divides (b:num))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `b:num` o
        MATCH_MP DIRICHLET_CHARACTER_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(SPECL [`b:num`; `N:num`]
       (NUMBER_RULE `!b N. coprime(b,N) /\ N divides b ==> N = 1`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(rootu N pow b = Cx(&1))` ASSUME_TAC THENL
     [ASM_MESON_TAC[ROOTU_POW_EQ_1]; ALL_TAC] THEN
    SUBGOAL_THEN `(rootu N pow b) pow N = Cx(&1)` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      ASM_SIMP_TAC[ROOTU_POW_R; COMPLEX_POW_ONE];
      ALL_TAC] THEN
    REWRITE_TAC[eis1gzc] THEN ASM_SIMP_TAC[COT_ROOTU_W1C] THEN
    SUBGOAL_THEN
     `!a. Cx(&a) * (cnj((chi:num->complex) b) * rootu N pow (b * a)) =
          cnj(chi b) * Cx(&a) * (rootu N pow b) pow a`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[COMPLEX_POW_POW] THEN REWRITE_TAC[COMPLEX_MUL_AC];
      ALL_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MP_TAC(SPECL [`rootu N pow b`; `N:num`] VSUM_LINEAR_ROOT_W1C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(rootu N pow b = Cx(&1))` THEN UNDISCH_TAC `~(N = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    SPEC_TAC(`rootu N pow b`, `w:complex`) THEN
    GEN_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum {b | b < N} (\b. cnj((chi:num->complex) b) * eis1gzc N b 0) =
    vsum {b | b < N}
     (\b. Cx pi * ii * cnj(chi b) +
          Cx(&2) * Cx pi * ii / Cx(&N) *
          vsum {a | a < N}
            (\a. Cx(&a) * (cnj(chi b) * rootu N pow (b * a))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum {b | b < N}
     (\b. vsum {a | a < N}
           (\a. Cx(&a) * (cnj((chi:num->complex) b) * rootu N pow (b * a)))) =
    vsum {a | a < N} (\a. Cx(&a) * chi a) * gt1`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    ASM_REWRITE_TAC[GSUM_VSUM_E1C] THEN
    SIMP_TAC[COMPLEX_MUL_ASSOC; VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`vsum {a | a < N} (\a. Cx(&a) * (chi:num->complex) a)`,
           `s:complex`) THEN
  GEN_TAC THEN MP_TAC PI_NZ THEN MP_TAC II_NZ THEN
  UNDISCH_TAC `~(gt1 = Cx(&0))` THEN UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ; GSYM REAL_OF_NUM_MUL;
              CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL = prove
 (`!N chi. primchar N chi /\ chi(N - 1) = --Cx(&1)
           ==> ?f. modular_form_char 1 N chi f /\
                   qcoefficient (&1) f 0 =
                   --(vsum {a | a < N} (\a. Cx(&a) * chi a)) / Cx(&(2 * N)) /\
                   !n. 1 <= n
                       ==> qcoefficient (&1) f n = vsum {d | d divides n} chi`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `eis1chi N chi` THEN
  ASM_SIMP_TAC[EIS1CHI_MODULAR_FORM; EIS1CHI_QCOEFF; EIS1CHICOEFF_0] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[eis1chicoeff] THEN
  SUBGOAL_THEN `~(n = 0)` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Primitive forms of eigenforms with nebentypus. A nonzero cusp form for    *)
(* Gamma1(N) with nebentypus chi which is an eigenform of the T_n with (n,N) *)
(* = 1 has the eigenvalues of a primitive form of some level M dividing N    *)
(* (NEWFORM_OF_EIGEN_CHAR and GAMMA1_HAS_NEBENTYPUS_IFF_CHAR), and when a_1  *)
(* = 1 the same q-coefficients at n prime to N (HECKEW_EIGENVALUE): the      *)
(* theorem for every weight k >= 1 and the weight-one theorem.               *)
(* ------------------------------------------------------------------------- *)

let PRIMITIVE_FORM_OF_NEBENTYPUS_EIGEN = prove
 (`!N k chi g.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        gamma1_has_nebentypus N k chi g /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!n. ~(n = 0) /\ coprime(n,N)
             ==> ?c. !z. z IN upper_halfplane ==> heckew chi n k g z = c * g z)
        ==> ?M h. M divides N /\ charlev M N chi /\
                  normnew_char M k (liftchar M N chi) h /\
                  (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
                         ==> heckew chi n k g z = qcoefficient (&1) h n * g z)
                             /\
                  (qcoefficient (&1) g 1 = Cx(&1)
                   ==> !n. ~(n = 0) /\ coprime(n,N)
                           ==> qcoefficient (&1) g n = qcoefficient (&1) h n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi g` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]; ALL_TAC] THEN
  MP_TAC(SPEC `k:num` NEWFORM_OF_EIGEN_CHAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `chi:num->complex`;
    `g:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `h:complex->complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `h:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKEW_EIGENVALUE THEN
  MAP_EVERY EXISTS_TAC [`chi:num->complex`; `k:num`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QEXP1_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]]);;

let WEIGHT_ONE_NEWFORM_OF_EIGEN = prove
 (`!N chi g.
        ~(N = 0) /\ dirichlet_character N chi /\
        gamma1_has_nebentypus N 1 chi g /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!n. ~(n = 0) /\ coprime(n,N)
             ==> ?c. !z. z IN upper_halfplane ==> heckew chi n 1 g z = c * g z)
        ==> ?M h. M divides N /\ charlev M N chi /\
                  normnew_char M 1 (liftchar M N chi) h /\
                  (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
                         ==> heckew chi n 1 g z = qcoefficient (&1) h n * g z)
                             /\
                  (qcoefficient (&1) g 1 = Cx(&1)
                   ==> !n. ~(n = 0) /\ coprime(n,N)
                           ==> qcoefficient (&1) g n = qcoefficient (&1) h n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIMITIVE_FORM_OF_NEBENTYPUS_EIGEN THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation in weight one: for f in S_1(Gamma0(N), chi), f |  *)
(* W_N is in S_1(Gamma0(N), conj chi), and the completed L-functions         *)
(* Lambda(s) = Gamma(s) (2 pi/sqrt N)^(-s) L(f,s) of f and f | W_N continue  *)
(* to entire functions with Lambda_f(s) = i Lambda_(f | W_N)(1 - s)          *)
(* (LAMBDA0_FUNCTIONAL_EQUATION_CHAR at k = 1).                              *)
(* ------------------------------------------------------------------------- *)

let WEIGHT_ONE_FUNCTIONAL_EQUATION_FRICKE = prove
 (`!N chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char 1 N chi f
        ==> cusp_form_char 1 N (\n. cnj(chi n)) (fricke_involution N (&1) f) /\
            ?L LW. L holomorphic_on (:complex) /\
                   LW holomorphic_on (:complex) /\
                   (!s. &1 / &2 + &1 < Re s
                        ==> L s = cgamma s / Cx(&2 * pi / sqrt(&N)) cpow s *
                                  lseries f s /\
                            LW s = cgamma s / Cx(&2 * pi / sqrt(&N)) cpow s *
                                   lseries (fricke_involution N (&1) f) s) /\
                   (!s. L s = ii * LW (Cx(&1) - s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char 1 N (\n. cnj(chi n))
      (fricke_involution N (&1) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WFRICKE_CUSP_FORM_CHAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
  [`hlambda0 N 1 f`; `hlambda0 N 1 (fricke_involution N (&1) f)`] THEN
  SUBGOAL_THEN `dirichlet_character N (\n. cnj((chi:num->complex) n))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LAMBDA0_HOLOMORPHIC_CHAR THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LAMBDA0_HOLOMORPHIC_CHAR THEN
    EXISTS_TAC `\n. cnj((chi:num->complex) n)` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAMBDA0_MELLIN_CHAR THENL
     [EXISTS_TAC `chi:num->complex`; EXISTS_TAC `\n.
       cnj((chi:num->complex) n)`] THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN
    MP_TAC(ISPECL [`N:num`; `1`; `chi:num->complex`; `f:complex->complex`;
                   `s:complex`] LAMBDA0_FUNCTIONAL_EQUATION_CHAR) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_1]]);;
the_interface := mf_w1cards_saved_interface;;
