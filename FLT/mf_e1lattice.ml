(* ========================================================================= *)
(* The E1(chi_-3) lattice step of the weight-one to weight-two lift.         *)
(*                                                                           *)
(* lattice_realized: integer sequences a whose E1(chi_-3)-twisted bridge     *)
(* product is congruent mod 3 to the q-expansion of a weight-two cusp form   *)
(* on Gamma0(N) with integer coefficients.                                   *)
(* MF_E1_LATTICE: for 3 | M, a formal Hecke eigensystem b over Z[sqrt(-2)]   *)
(* realized by a weight-one cusp form g on Gamma1(M) gives, when             *)
(* S_2(Gamma0(M)) has an integral structure, an integer eigensystem a with   *)
(* the same reduction mod 3 that is lattice-realized.                        *)
(* Proof: g has nebentypus chi_-3                                            *)
(* (CUSP_FORM_SLASH_EQ_DIRICHLET_SMUL_OF_QCOEFF_HECKE_EIGEN), so g * E1 is a *)
(* weight-two cusp form on Gamma0(M) (E1_CHI3_IS_MODULAR); the real-linear   *)
(* map z -> Re z - Im z / Im(iota(sqrt(-2))) of its coefficients stays in    *)
(* S_2(Gamma0(M)) and gives the integer coefficients of the bridge product   *)
(* of FST - SND of b; a is the integer eigensystem with those prime values.  *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 17 theorems of this file are kept.   *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/primitive.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/ringtheory.ml";;
needs "100/dirichlet.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/ltlift.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_nebeneigen.ml";;
needs "FLT/mf_heckemaxthree.ml";;
needs "FLT/mf_e1chi3.ml";;

let mf_e1lattice_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* chi_-3 lifted to a modulus M with 3 | M is a Dirichlet character          *)
(* (general).                                                                *)
(* ------------------------------------------------------------------------- *)
let DIRICHLET_CHARACTER_CHI_NEG_THREE_MULTIPLE = prove
 (`!M. 3 divides M
       ==> dirichlet_character M
             (\n. if coprime(n,M) then Cx(real_of_int(chi_neg_three n))
                  else Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `coprime(n + 3 * q,3 * q) <=> coprime(n:num,3 * q)`
    SUBST1_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[chi_neg_three] THEN
    SUBGOAL_THEN `(n + 3 * q) MOD 3 = (n:num) MOD 3` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      REWRITE_TAC[MOD_MULT_ADD];
      REFL_TAC];
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    REWRITE_TAC[chi_neg_three] THEN
    SUBGOAL_THEN `~((n:num) MOD 3 = 0)` MP_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_MOD] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(3:num) divides 1` MP_TAC THENL
       [REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[COPRIME_RMUL] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN SIMP_TAC[PRIME_COPRIME_EQ; PRIME_3];
        REWRITE_TAC[DIVIDES_ONE] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(n:num) MOD 3 < 3` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`(n:num) MOD 3`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    REWRITE_TAC[COPRIME_LMUL] THEN
    MAP_EVERY ASM_CASES_TAC
     [`coprime(m:num,3 * q)`; `coprime(n:num,3 * q)`] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[CHI_NEG_THREE_MUL; int_mul_th; CX_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* An element of Gamma0(3) or its negative lies in Gamma1(3)                 *)
(* (general).                                                                *)
(* ------------------------------------------------------------------------- *)
let GAMMA0_THREE_CASES = prove
 (`!A. A IN congruence_subgroup_0 3
       ==> (A$2$2 rem &3 = &1 /\ A IN congruence_subgroup_1 3) \/
           (A$2$2 rem &3 = &2 /\ mat2_neg A IN congruence_subgroup_1 3)`,
  REWRITE_TAC[FORALL_MAT2; CONGRUENCE_SUBGROUP_0_ALT;
              CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM; MODULAR_GROUP_CARRIER;
              INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT; mat2_neg] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(&3:int) divides c` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  MP_TAC(SPECL [`d:int`; `&3:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
  ABBREV_TAC `r = d rem &3` THEN ABBREV_TAC `q = d div &3` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(r:int) = &0 \/ r = &1 \/ r = &2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(r:int) < &3`; `&0 <= (r:int)`] THEN
    SPEC_TAC(`r:int`,`r:int`) THEN
    REWRITE_TAC[GSYM INT_FORALL_POS; INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    SUBGOAL_THEN `(&3:int) divides &1` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `a * q - b * k:int` THEN
      MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`; `c:int = &3 * k`;
        `d:int = q * &3 + r`; `r:int = &0`] THEN CONV_TAC INT_RING;
      REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[int_congruent] THEN CONJ_TAC THENL
     [EXISTS_TAC `b * k - a * q:int`; EXISTS_TAC `q:int`] THEN
    MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`; `c:int = &3 * k`;
      `d:int = q * &3 + &1`] THEN CONV_TAC INT_RING;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[int_congruent; int_divides] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`] THEN CONV_TAC INT_RING;
      EXISTS_TAC `--k:int`;
      EXISTS_TAC `b * k - a * (q + &1):int`;
      EXISTS_TAC `--q - &1:int`] THEN
    MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`; `c:int = &3 * k`;
      `d:int = q * &3 + &2`] THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Weight-k forms on Gamma1(3) have nebentypus chi_-3(d)^k on                *)
(* Gamma0(3) (general).                                                      *)
(* ------------------------------------------------------------------------- *)
let MODULAR_FORM_GAMMA1_THREE_SLASH_GAMMA0 = prove
 (`!k f A z.
        modular_form k (congruence_subgroup_1 3) f /\
            A IN congruence_subgroup_0 3 /\ z IN upper_halfplane
        ==> modular_slash (&k) A f z =
            Cx(real_of_int(chi_neg_three(num_of_int(A$2$2 rem &3)))) pow k *
            f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `modular_form k (congruence_subgroup_1 3) f` THEN
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP GAMMA0_THREE_CASES) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; CHI_NEG_THREE_VALUES; int_neg_th;
              int_of_num_th; CX_NEG; COMPLEX_POW_ONE; COMPLEX_MUL_LID] THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LID];
    FIRST_X_ASSUM(MP_TAC o SPECL [`mat2_neg A`; `z:complex`]) THEN
    ASM_REWRITE_TAC[SLASH_NEG; COMPLEX_MUL_LID] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\w:complex. (--Cx(&1)) pow k * w`) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG;
                COMPLEX_MUL_LID; COMPLEX_POW_ONE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lifted chi_-3 at the d-entry of A in Gamma0(M), 3 | M                 *)
(* (general).                                                                *)
(* ------------------------------------------------------------------------- *)
let ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0 = prove
 (`!M A. ~(M = 0) /\ 3 divides M /\ A IN congruence_subgroup_0 M
         ==>
         (if coprime((num_of_int ((A$2$2) rem &M)),M) then
          Cx(real_of_int(chi_neg_three (num_of_int ((A$2$2) rem &M))))
                          else Cx(&0)) =
             Cx(real_of_int(chi_neg_three(num_of_int(A$2$2 rem &3))))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[FORALL_MAT2; CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM;
              MODULAR_GROUP_CARRIER; INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= d rem &(3 * q) /\ &0 <= d rem &3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(num_of_int(d rem &(3 * q)),3 * q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT] THEN
    REWRITE_TAC[INT_COPRIME_LREM] THEN
    MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `&(3 * q) divides (c:int)`] THEN
    SPEC_TAC(`&(3 * q):int`,`m:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[chi_neg_three] THEN
  SUBGOAL_THEN `num_of_int(d rem &(3 * q)) MOD 3 = num_of_int(d rem &3) MOD 3`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL; INT_REM_REM]);;

(* ------------------------------------------------------------------------- *)
(* The realizing weight-1 form has nebentypus chi_-3 on Gamma0(M).           *)
(* ------------------------------------------------------------------------- *)
let WEIGHT_ONE_CHI3_REALIZED_SLASH_GAMMA0 = prove
 (`!M (b:num->int#int) (iota:int#int->complex) g.
        ~(M = 0) /\ 3 divides M /\
        formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
          (\l. if l divides M then (&0,&0) else (chi_neg_three l,&0)) b /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        cusp_form 1 (congruence_subgroup_1 M) g /\
            (!n. qcoefficient (&1) g n = iota(b n))
        ==> !A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
                  ==> modular_slash (&1) A g z =
                      Cx(real_of_int
                         (chi_neg_three(num_of_int(A$2$2 rem &3)))) *
                      g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `1:num`; `g:complex->complex`;
     `\n. if coprime(n,M) then Cx(real_of_int(chi_neg_three n)) else Cx(&0)`]
     CUSP_FORM_SLASH_EQ_DIRICHLET_SMUL_OF_QCOEFF_HECKE_EIGEN) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_NEG_THREE_MULTIPLE; LE_REFL] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0 THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  EXISTS_TAC `(iota:int#int->complex)(b(p:num))` THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `coprime(p:num,M)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  REWRITE_TAC[SUB_REFL; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
      (\l. if l divides M then (&0,&0) else (chi_neg_three l,&0)) b` THEN
  REWRITE_TAC[formal_hecke_eigensystem] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:num`; `n:num`] o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `iota:int#int->complex`) THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
             MATCH_MP RING_HOMOMORPHISM_MUL th;
             IN_ZSQRTD_RING; COMPLEX_RING_CLAUSES]) THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; ZSQRTD_RING] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN REWRITE_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A weight-one chi_-3 eigensystem gives a lattice-realized integer          *)
(* eigensystem with the same reduction mod 3                                 *)
(* ------------------------------------------------------------------------- *)

the_interface := mf_e1lattice_saved_interface;;
