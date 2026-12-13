(* ========================================================================= *)
(* Hecke operators with character: T_n on M_k(N,chi) for (n,N) = 1, its      *)
(* q-expansion and Hecke algebra, and T_n on M_k(Gamma1(N)) with the diamond *)
(* operators.                                                                *)
(*                                                                           *)
(* The weighted operator                                                     *)
(*   heckew wt n k f =                                                       *)
(*     n^(k-1) sum_{[a b; 0 d] in hecke_matrices n} wt(a) f|[a b; 0 d]       *)
(* has the q-expansion with coefficients                                     *)
(*   heckewcoeff wt n k c N = sum_{a | (n,N)} wt(a) a^(k-1) c(nN/a^2)        *)
(* (HECKEW_QEXPANSION_SERIES, from the per-row computation                   *)
(* HECKE_ROW_QEXPANSION). For wt = 1 it is T_n (HECKEW_ONE).                 *)
(*                                                                           *)
(* For a Dirichlet character chi mod N and (n,N) = 1 take wt = chi. If M A = *)
(* h R with M, R in hecke_matrices n and h in Gamma0(N), then a_M h_22 ==    *)
(* a_22(A) a_R (mod N) (HNF_CHAR_CONG). Hence chi(a_M) f|M|A = chi(a_22(A))  *)
(* chi(a_R) f|R for f in M_k(N,chi) (HECKEW_CHAR_TERM), and T_n preserves    *)
(* M_k(N,chi) and S_k(N,chi) (HECKEW_MODULAR_FORM_CHAR). The coefficients    *)
(* are a_m(T_p f) = a_(pm) + chi(p) p^(k-1) a_(m/p) (HECKEWCOEFF_PRIME,      *)
(* HECKEW_QCOEFF_CHAR).                                                      *)
(*                                                                           *)
(* The Hecke algebra of mf_heckealg.ml carries over to any completely        *)
(* multiplicative weight (HECKEWCOEFF_MUL_COPRIME, HECKEWCOEFF_PRIME_POWER,  *)
(* HECKEWCOEFF_COMMUTE). On M_k(N,chi) this gives T_m T_n = T_n T_m, T_m T_n *)
(* = T_mn for (m,n) = 1, and T_p T_{p^r} = T_{p^(r+1)} + chi(p) p^(k-1)      *)
(* T_{p^(r-1)} (HECKEW_CHAR_ALGEBRA).                                        *)
(*                                                                           *)
(* On M_k(Gamma1(N)), heckeg1 N n k f = sum_chi T_n^chi (charproj N k chi f) *)
(* preserves the space (HECKEG1_MODULAR_FORM). It restricts to T_n^chi on    *)
(* M_k(N,chi) (HECKEG1_CHAR) and commutes with the diamond operators         *)
(* (DIAMOND_HECKEG1). The Hecke algebra is commutative and multiplicative,   *)
(* with T_p T_{p^r} = T_{p^(r+1)} + p^(k-1) <p> T_{p^(r-1)} for p not        *)
(* dividing N (HECKEG1_ALGEBRA).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 51 theorems of this file are kept.  *)

needs "FLT/mf_character.ml";;
needs "FLT/mf_heckealg.ml";;
let mf_heckechar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hecke operators weighted by the upper-left entry: q-expansions.          *)
(* ------------------------------------------------------------------------- *)

let HECKE_ROW_QEXPANSION = prove
 (`!n k f c a z.
        ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane ==> ((\m. c m * nome (&1) w pow m) sums f w)
          (from 0)) /\
        a divides n /\ z IN upper_halfplane
        ==> ((\N. if a divides N
                  then Cx(&a) pow (k - 1) * c((n DIV a) * (N DIV a)) *
                       nome (&1) z pow N
                  else vec 0)
             sums (Cx(&n) pow (k - 1) *
                   vsum {b | b < n DIV a}
                        (\b. modular_slash (&k)
                         (ring_mat2 (&a) (&b) (&0) (&(n DIV a))) f z)))
            (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(n DIV a = 0) /\ a * n DIV a = n`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a divides n` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    UNDISCH_TAC `~(n = 0)` THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `n DIV a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num`; `n DIV a`; `f:complex->complex`; `c:num->complex`;
                 `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&n) pow (k - 1) * inv(Cx(&(n DIV a)) pow k)` o
             MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[GSYM SLASH_HNF_APPLY] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\j. Cx(&a) pow (k - 1) * c(n DIV a * j) * nome (&1) z pow (a * j)`;
    `Cx(&n) pow (k - 1) *
     vsum {b | b < n DIV a}
          (\b. modular_slash (&k) (ring_mat2 (&a) (&b) (&0) (&(n DIV a)):mat2)
           f
           z)`;
    `a:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `Cx(&n) pow (k - 1) * inv(Cx(&(n DIV a)) pow k) * Cx(&(n DIV a)) =
      Cx(&a) pow (k - 1)`
    MP_TAC THENL
     [SUBGOAL_THEN `Cx(&n) = Cx(&a) * Cx(&(n DIV a))` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL; REAL_OF_NUM_MUL; CX_INJ; REAL_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `k = (k - 1) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB; COMPLEX_POW_ADD; COMPLEX_POW_1;
        COMPLEX_POW_MUL] THEN
      SUBGOAL_THEN
       `~(Cx(&(n DIV a)) = Cx(&0)) /\
        ~(Cx(&(n DIV a)) pow (k - 1) = Cx(&0))`
      MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
         ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      CONV_TAC COMPLEX_RING];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DIVIDES_DIV_MULT]) THEN
    DISCH_THEN(SUBST1_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
    REWRITE_TAC[]]);;

let heckew = new_definition
 `heckew (wt:num->complex) n k f z =
    Cx(&n) pow (k - 1) *
    vsum (hecke_matrices n)
        (\M. wt(num_of_int(M$1$1)) * modular_slash (&k) M f z)`;;

let heckewcoeff = new_definition
 `heckewcoeff (wt:num->complex) n k (c:num->complex) N =
    vsum {a | a divides n /\ a divides N}
         (\a. wt a * Cx(&a) pow (k - 1) * c((n DIV a) * (N DIV a)))`;;

let HECKEW_QEXPANSION_SERIES = prove
 (`!wt n k f c.
        ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\N. heckewcoeff wt n k c N * nome (&1) z pow N)
                     sums heckew wt n k f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[heckew] THEN ASM_SIMP_TAC[VSUM_HECKE_MATRICES] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS; ASSUME `~(n = 0)`] THEN
  SUBGOAL_THEN
   `!N. heckewcoeff wt n k c N * nome (&1) z pow N =
        vsum {a | a divides n}
             (\a. wt a *
                  (if a divides N
                   then Cx(&a) pow (k - 1) * c((n DIV a) * (N DIV a)) *
                        nome (&1) z pow N
                   else vec 0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[heckewcoeff] THEN
    ASM_SIMP_TAC[FINITE_COMMON_DIVISORS; GSYM VSUM_COMPLEX_RMUL] THEN
    REWRITE_TAC[COND_RAND; COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    SIMP_TAC[GSYM VSUM_RESTRICT_SET; FINITE_DIVISORS; ASSUME `~(n = 0)`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_VSUM_FAMILY THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `f:complex->complex`; `c:num->complex`;
                `a:num`; `z:complex`] HECKE_ROW_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(wt:num->complex) a` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKEW_ONE = prove
 (`!n k f. heckew (\a. Cx(&1)) n k f = hecke n k f`,
  REWRITE_TAC[FUN_EQ_THM; heckew; hecke; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* With wt = chi, T_n preserves M_k(N,chi) and S_k(N,chi) for (n,N) = 1.     *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_CONG_INT = prove
 (`!N (chi:num->complex) x y. (x == y) (mod &N)
  ==> chi (num_of_int (x rem &N)) = chi (num_of_int (y rem &N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[INT_REM_EQ]);;

let HNF_CHAR_CONG = prove
 (`!N u v w u' v' w' A h.
        A IN congruence_subgroup_0 N /\ h IN congruence_subgroup_0 N /\
        ring_matrix_mul integer_ring (ring_mat2 (&u) (&v) (&0) (&w)) A =
        ring_matrix_mul integer_ring h (ring_mat2 (&u') (&v') (&0) (&w'))
        ==> (&u * h$2$2 == A$2$2 * &u') (mod &N)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`h:mat2`; `A:mat2`] THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let HECKEW_CHAR_TERM = prove
 (`!N chi n k f A M z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N) /\
        modular_form_char k N chi f /\ A IN congruence_subgroup_0 N /\
            M IN hecke_matrices n /\
        z IN upper_halfplane
        ==> chi(num_of_int(M$1$1)) *
            modular_slash (&k) A (modular_slash (&k) M f) z =
            chi (num_of_int ((A$2$2) rem &N)) *
            (chi(num_of_int((hact n A M)$1$1)) *
             modular_slash (&k) (hact n A M) f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M:mat2`] HACT) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `A:mat2`; `M:mat2`] HACT_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact n A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (A:mat2) /\
       &0 < ring_matrix_det integer_ring (M:mat2) /\
           &0 < ring_matrix_det integer_ring (h:mat2) /\
        &0 < ring_matrix_det integer_ring (R:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SL2Z_DET_POS; HNF_DET_POS; GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
  SUBGOAL_THEN
   `modular_slash (&k) R (modular_slash (&k) h f) z =
    modular_slash (&k) R (\w. chi (num_of_int ((h$2$2) rem &N)) * f w) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `modular_form_char k N chi f` THEN
    REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`h:mat2`; `w:complex`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `R IN hecke_matrices n` THEN
  UNDISCH_TAC `M IN hecke_matrices n` THEN
  REWRITE_TAC[IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `v:num`; `w:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`u':num`; `v':num`; `w':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `(chi:num->complex) u = chi (num_of_int (&u rem &N)) /\
    chi u' = chi (num_of_int (&u' rem &N))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[ZCHAR_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
  MATCH_MP_TAC ZCHAR_CONG_INT THEN
  MATCH_MP_TAC HNF_CHAR_CONG THEN
  MAP_EVERY EXISTS_TAC [`v:num`; `w:num`; `v':num`; `w':num`] THEN
  ASM_REWRITE_TAC[]);;

let SLASH_HECKEW = prove
 (`!wt n k A f.
        ~(n = 0)
        ==> modular_slash (&k) A (heckew wt n k f) =
            \z. Cx(&n) pow (k - 1) *
                vsum (hecke_matrices n)
                     (\M. wt(num_of_int(M$1$1)) *
                          modular_slash (&k) A (modular_slash (&k) M f) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[SLASH_APPLY; heckew] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
  CONV_TAC COMPLEX_RING);;

let HECKEW_INVARIANT_CHAR = prove
 (`!N chi n k f A z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N) /\
        modular_form_char k N chi f /\ A IN congruence_subgroup_0 N /\
            z IN upper_halfplane
        ==> modular_slash (&k) A (heckew chi n k f) z =
            chi (num_of_int ((A$2$2) rem &N)) * heckew chi n k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_HECKEW] THEN REWRITE_TAC[heckew] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `Cx(&n) pow (k - 1) *
    vsum (hecke_matrices n)
      (\M. chi (num_of_int ((A$2$2) rem &N)) *
           (\R. chi(num_of_int(R$1$1)) * modular_slash (&k) R f z)
               (hact n A M))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC HECKEW_CHAR_TERM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  MP_TAC(ISPECL [`hact n A`; `\R. (chi:num->complex)(num_of_int(R$1$1)) *
                                  modular_slash (&k) R f z`; `hecke_matrices
                                      n`] VSUM_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES; HACT_PERMUTES] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[HACT_INJ]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let HECKEW_MODULAR_FORM_CHAR = prove
 (`!N chi n k f.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N)
        ==> (modular_form_char k N chi f
             ==> modular_form_char k N chi (heckew chi n k f)) /\
            (cusp_form_char k N chi f
             ==> cusp_form_char k N chi (heckew chi n k f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!M. M IN hecke_matrices n
      ==> &0 < ring_matrix_det integer_ring M` ASSUME_TAC THENL
   [ASM_MESON_TAC[HNF_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f holomorphic_on upper_halfplane
       ==> heckew chi n k f holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `heckew chi n k f =
      \z. Cx(&n) pow (k - 1) *
          vsum (hecke_matrices n)
              (\M. chi(num_of_int(M$1$1)) * modular_slash (&k) M f z)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; heckew]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `modular_form_char k N chi f` ASSUME_TAC THENL
     [ASM_MESON_TAC[CUSP_FORM_CHAR_MULT; MODULAR_FORM_CHAR_MULT;
                    CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[MODULAR_FORM_CHAR_MULT; modular_form_mult]) THEN
    REWRITE_TAC[MODULAR_FORM_CHAR_MULT; CUSP_FORM_CHAR_MULT; modular_form_mult;
                cusp_form_mult] THEN
    ASM_SIMP_TAC[] THEN
    (CONJ_TAC THENL
      [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKEW_INVARIANT_CHAR THEN
       ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_HECKEW] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN X_GEN_TAC `M:mat2` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `modular_form_char k N chi f` ASSUME_TAC THENL
     [ASM_MESON_TAC[CUSP_FORM_CHAR_MULT; MODULAR_FORM_CHAR_MULT;
                    CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[MODULAR_FORM_CHAR_MULT; modular_form_mult]) THEN
    REWRITE_TAC[MODULAR_FORM_CHAR_MULT; CUSP_FORM_CHAR_MULT; modular_form_mult;
                cusp_form_mult] THEN
    ASM_SIMP_TAC[] THEN
    (CONJ_TAC THENL
      [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKEW_INVARIANT_CHAR THEN
       ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_HECKEW] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN X_GEN_TAC `M:mat2` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    UNDISCH_TAC `cusp_form_char k N chi f` THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult]]);;

let HECKEW_QCOEFF_CHAR = prove
 (`!N chi n k f.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ 1 <= k /\
        modular_form_char k N chi f
        ==> qcoefficient (&1) (heckew chi n k f) =
            heckewcoeff chi n k (qcoefficient (&1) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC HECKEW_QEXPANSION_SERIES THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_CHAR_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
  ASM_REWRITE_TAC[]);;

let HECKEWCOEFF_PRIME = prove
 (`!wt p k c m.
        prime p /\ wt 1 = Cx(&1)
        ==> heckewcoeff wt p k c m =
            c(p * m) +
            (if p divides m then wt p * Cx(&p) pow (k - 1) * c(m DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckewcoeff] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a divides p /\ a divides m} =
    if p divides m then {1,p} else {1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL] THEN
    ASM_MESON_TAC[prime];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; VSUM_SING; ARITH_RULE `~(p = 1) ==>
                 ~(1 = p)`] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL; COMPLEX_POW_ONE; COMPLEX_MUL_LID;
               COMPLEX_ADD_RID; COMPLEX_VEC_0; MULT_CLAUSES] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `p divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The weighted Hecke algebra on coefficient sequences, for a completely     *)
(* multiplicative weight wt (in particular a Dirichlet character).           *)
(* ------------------------------------------------------------------------- *)

let HECKEWCOEFF_ONE_N = prove
 (`!wt k c N. wt 1 = Cx(&1) ==> heckewcoeff wt 1 k c N = c N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckewcoeff] THEN
  SUBGOAL_THEN `{a | a divides 1 /\ a divides N} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    ASM_REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_POW_ONE;
                    COMPLEX_MUL_LID]]);;

let HECKEWCOEFF_LINEAR = prove
 (`!wt n k a b x y N.
        ~(n = 0)
        ==> heckewcoeff wt n k (\M. a * x M + b * y M) N =
            a * heckewcoeff wt n k x N + b * heckewcoeff wt n k y N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckewcoeff] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
               FINITE_COMMON_DIVISORS] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let HECKEWCOEFF_SUB_LINEAR = prove
 (`!wt n k a x y N.
        ~(n = 0)
        ==> heckewcoeff wt n k (\M. x M - a * y M) N =
            heckewcoeff wt n k x N - a * heckewcoeff wt n k y N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`wt:num->complex`; `n:num`; `k:num`; `Cx(&1)`; `--a:complex`;
                `x:num->complex`; `y:num->complex`; `N:num`]
    HECKEWCOEFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\M:num. Cx(&1) * x M + --a * y M) = (\M. x M - a * y M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

let HECKEWCOEFF_PRIME_SPLIT = prove
 (`!wt p j k c N.
        prime p /\ 1 <= j /\ wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b)
        ==> heckewcoeff wt (p EXP j) k c N =
            c(p EXP j * N) +
            (if p divides N
             then wt p * Cx(&p) pow (k - 1) *
                  heckewcoeff wt (p EXP (j - 1)) k c (N DIV p)
             else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "wm")))) THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; SUC_SUB1] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[heckewcoeff] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `{a | a divides p EXP SUC i /\ a divides N} = {1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `a:num` THEN
      EQ_TAC THENL [ALL_TAC; SIMP_TAC[DIVIDES_1]] THEN
      ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `e = 0` THEN
      ASM_REWRITE_TAC[EXP] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(p divides N)` THEN MATCH_MP_TAC(TAUT `p ==> ~p
        ==> q`) THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p EXP e` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP e = p * p EXP (e - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[NUMBER_RULE `!p x:num. p divides p * x`]];
      ASM_REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_POW_ONE; COMPLEX_MUL_LID;
                      COMPLEX_ADD_RID]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN
   `{a | a divides p EXP SUC i /\ a divides p * M} =
    1 INSERT IMAGE (\b. p * b) {b | b divides p EXP i /\ b divides M}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `a:num` THEN EQ_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `e = 0` THEN
      ASM_REWRITE_TAC[EXP] THEN
      SUBGOAL_THEN `p EXP e = p * p EXP (e - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN DISCH_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `p EXP (e - 1)` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `e - 1` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; EXP] THEN
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {b | b divides p EXP i /\ b divides M}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_COMMON_DIVISORS THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(1 IN IMAGE (\b. p * b) {b | b divides p EXP i /\ b divides M})`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    REWRITE_TAC[MULT_EQ_1] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE] THEN
  ASM_REWRITE_TAC[DIV_1; COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides p EXP i` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP; DIV_MULT2] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_POW_MUL] THEN
  USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC COMPLEX_RING);;

let HECKEWCOEFF_PRIME_POWER = prove
 (`!wt p r k c N.
        prime p /\ 1 <= r /\ wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b)
        ==> heckewcoeff wt p k (heckewcoeff wt (p EXP r) k c) N =
            heckewcoeff wt (p EXP (r + 1)) k c N +
            wt p * Cx(&p) pow (k - 1) * heckewcoeff wt (p EXP (r - 1)) k c N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`wt:num->complex`; `p:num`; `1`; `k:num`;
                `heckewcoeff wt (p EXP r) k c`; `N:num`]
    HECKEWCOEFF_PRIME_SPLIT) THEN
  MP_TAC(SPECL [`wt:num->complex`; `p:num`; `r + 1`; `k:num`;
                `c:num->complex`; `N:num`] HECKEWCOEFF_PRIME_SPLIT) THEN
  MP_TAC(SPECL [`wt:num->complex`; `p:num`; `r:num`; `k:num`;
                `c:num->complex`; `p * N:num`] HECKEWCOEFF_PRIME_SPLIT) THEN
  ASM_SIMP_TAC[EXP_1; SUB_REFL; EXP; HECKEWCOEFF_ONE_N; LE_REFL; ADD_SUB;
               ARITH_RULE `1 <= r + 1`; DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT;
               ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM ADD1; EXP; MULT_AC] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

let HECKEW_MUL_FWD = prove
 (`!wt m n N a b k (c:num->complex).
        (!a b. wt(a * b) = wt a * wt b) /\
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        (a divides m /\ a divides N) /\
        (b divides n /\ b divides (m DIV a) * (N DIV a))
        ==> (a * b divides m * n /\ a * b divides N) /\
            gcd(a * b,m) = a /\ (a * b) DIV gcd(a * b,m) = b /\
            wt(a * b) * Cx(&(a * b)) pow (k - 1) *
            c((m * n) DIV (a * b) * N DIV (a * b)) =
            wt a * Cx(&a) pow (k - 1) *
            wt b * Cx(&b) pow (k - 1) *
            c(n DIV b * ((m DIV a) * (N DIV a)) DIV b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HECKE_MUL_FWD) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `c:num->complex`]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `c:num->complex`)) (concl th))) THEN
  CONV_TAC COMPLEX_RING);;

let HECKEWCOEFF_MUL_COPRIME = prove
 (`!wt m n k c N.
        (!a b. wt(a * b) = wt a * wt b) /\
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
        ==> heckewcoeff wt m k (heckewcoeff wt n k c) N =
            heckewcoeff wt (m * n) k c N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckewcoeff] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_VSUM_PRODUCT o lhs o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMMON_DIVISORS; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\(a:num,b:num). a * b` THEN
  EXISTS_TAC `\e:num. gcd(e,m),e DIV gcd(e,m)` THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HECKE_MUL_BWD THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM CONJ_ASSOC] HECKEW_MUL_FWD) THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Commutativity of the weighted operators.                                  *)
(* ------------------------------------------------------------------------- *)

let HECKEWCOEFF_ONE_FUN = prove
 (`!wt k. wt 1 = Cx(&1) ==> heckewcoeff wt 1 k = I`,
  SIMP_TAC[FUN_EQ_THM; I_THM; HECKEWCOEFF_ONE_N]);;

let HECKEWCOEFF_MUL_COPRIME_O = prove
 (`!wt m n k. (!a b. wt(a * b) = wt a * wt b) /\
             ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
             ==> heckewcoeff wt m k o heckewcoeff wt n k =
                 heckewcoeff wt (m * n) k`,
  SIMP_TAC[FUN_EQ_THM; o_THM; HECKEWCOEFF_MUL_COPRIME]);;

let HECKEWCOEFF_COPRIME_COMMUTE = prove
 (`!wt m n k. (!a b. wt(a * b) = wt a * wt b) /\
             ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
             ==> heckewcoeff wt m k o heckewcoeff wt n k =
                 heckewcoeff wt n k o heckewcoeff wt m k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`wt:num->complex`; `m:num`; `n:num`; `k:num`]
    HECKEWCOEFF_MUL_COPRIME_O) THEN
  MP_TAC(SPECL [`wt:num->complex`; `n:num`; `m:num`; `k:num`]
    HECKEWCOEFF_MUL_COPRIME_O) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  REWRITE_TAC[MULT_SYM] THEN MESON_TAC[]);;

let HECKEWCOEFF_PRIME_RECURSION = prove
 (`!wt p r k.
        prime p /\ wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b)
        ==> heckewcoeff wt (p EXP (r + 2)) k =
            \c N. heckewcoeff wt p k (heckewcoeff wt (p EXP (r + 1)) k c) N -
                  (wt p * Cx(&p) pow (k - 1)) * heckewcoeff wt
                    (p EXP r) k c N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `N:num`] THEN
  MP_TAC(SPECL [`wt:num->complex`; `p:num`; `r + 1`; `k:num`;
                `c:num->complex`; `N:num`] HECKEWCOEFF_PRIME_POWER) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ADD_SUB;
                  ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
  CONV_TAC COMPLEX_RING);;

let HECKEWCOEFF_COMMUTE_PRIME = prove
 (`!wt p r k.
        prime p /\ wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b)
        ==> heckewcoeff wt p k o heckewcoeff wt (p EXP r) k =
            heckewcoeff wt (p EXP r) k o heckewcoeff wt p k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. heckewcoeff wt p k o heckewcoeff wt (p EXP r) k =
        heckewcoeff wt (p EXP r) k o heckewcoeff wt p k /\
        heckewcoeff wt p k o heckewcoeff wt (p EXP (r + 1)) k =
        heckewcoeff wt (p EXP (r + 1)) k o heckewcoeff wt p k`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; ADD_CLAUSES; EXP_1; HECKEWCOEFF_ONE_FUN; I_O_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "r1")) THEN
  ASM_REWRITE_TAC[ADD1] THEN
  REWRITE_TAC[ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
  ASM_SIMP_TAC[HECKEWCOEFF_PRIME_RECURSION] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `N:num`] THEN
  ASM_SIMP_TAC[HECKEWCOEFF_SUB_LINEAR; ETA_AX] THEN
  REMOVE_THEN "r1" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]) THEN
  REMOVE_THEN "r0" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]));;

let HECKEWCOEFF_COMMUTE_PRIME_POWERS = prove
 (`!wt p a b k.
        prime p /\ wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b)
             ==> heckewcoeff wt (p EXP a) k o heckewcoeff wt (p EXP b) k =
                 heckewcoeff wt (p EXP b) k o heckewcoeff wt (p EXP a) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. heckewcoeff wt (p EXP a) k o heckewcoeff wt (p EXP b) k =
        heckewcoeff wt (p EXP b) k o heckewcoeff wt (p EXP a) k /\
        heckewcoeff wt (p EXP a) k o heckewcoeff wt (p EXP (b + 1)) k =
        heckewcoeff wt (p EXP (b + 1)) k o heckewcoeff wt (p EXP a) k`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; ADD_CLAUSES; EXP_1; HECKEWCOEFF_ONE_FUN; I_O_ID] THEN
    MATCH_MP_TAC(GSYM HECKEWCOEFF_COMMUTE_PRIME) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "b1")) THEN
  ASM_REWRITE_TAC[ADD1] THEN
  REWRITE_TAC[ARITH_RULE `(b + 1) + 1 = b + 2`] THEN
  ASM_SIMP_TAC[HECKEWCOEFF_PRIME_RECURSION] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `N:num`] THEN
  ASM_SIMP_TAC[HECKEWCOEFF_SUB_LINEAR; ETA_AX] THEN
  MP_TAC(SPECL [`wt:num->complex`; `p:num`; `a:num`; `k:num`]
    HECKEWCOEFF_COMMUTE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
    (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]) THEN
  REMOVE_THEN "b1" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]) THEN
  REMOVE_THEN "b0" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]));;

let HECKEWCOEFF_COMMUTE = prove
 (`!wt m n k. wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b) /\
             ~(m = 0) /\ ~(n = 0)
           ==> heckewcoeff wt m k o heckewcoeff wt n k =
               heckewcoeff wt n k o heckewcoeff wt m k`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_SIMP_TAC[HECKEWCOEFF_ONE_FUN; I_O_ID]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  ABBREV_TAC `a = index p m` THEN ABBREV_TAC `b = index p n` THEN
  MP_TAC(SPECL [`m:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0) /\ ~(p EXP b = 0) /\ 1 < p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m' = 0) /\ ~(n' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `p divides p EXP a * m'` THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN DISCH_TAC THEN
    SUBGOAL_THEN `p = 1` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!p m:num. coprime(p,m) /\ p divides m ==> p = 1`) THEN
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m' < p EXP a * m'` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m' = 1 * m'`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `a:num` EXP_ONE)] THEN
    ASM_REWRITE_TAC[EXP_MONO_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m':num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n':num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[o_THM] o
    ONCE_REWRITE_RULE[FUN_EQ_THM] o SPEC `k:num`) THEN
  SUBGOAL_THEN `coprime(m',p EXP b) /\ coprime(p EXP a,n') /\
                coprime(p EXP a,m') /\ coprime(p EXP b,n')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP] THEN
    ASM_MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `heckewcoeff wt (p EXP a * m') k =
    heckewcoeff wt (p EXP a) k o heckewcoeff wt m' k /\
    heckewcoeff wt (p EXP b * n') k =
    heckewcoeff wt (p EXP b) k o heckewcoeff wt n' k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[HECKEWCOEFF_MUL_COPRIME_O]; ALL_TAC] THEN
  MP_TAC(SPECL [`wt:num->complex`; `m':num`; `p EXP b`; `k:num`]
    HECKEWCOEFF_COPRIME_COMMUTE) THEN
  MP_TAC(SPECL [`wt:num->complex`; `p EXP a`; `n':num`; `k:num`]
    HECKEWCOEFF_COPRIME_COMMUTE) THEN
  MP_TAC(SPECL [`wt:num->complex`; `p:num`; `a:num`; `b:num`; `k:num`]
    HECKEWCOEFF_COMMUTE_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o REWRITE_RULE[o_THM] o
    ONCE_REWRITE_RULE[FUN_EQ_THM])) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operators, and the Hecke algebra of M_k(N,chi).                       *)
(* ------------------------------------------------------------------------- *)

let HECKEW_HECKEW_QEXPANSION = prove
 (`!wt m n k f c.
        ~(m = 0) /\ ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\N. heckewcoeff wt m k (heckewcoeff wt n k c) N *
                          nome (&1) z pow N)
                     sums heckew wt m k (heckew wt n k f) z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKEW_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HECKEW_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[]);;

let HECKEW_COMMUTE = prove
 (`!wt m n k f c.
        wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b) /\
        ~(m = 0) /\ ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> heckew wt m k (heckew wt n k f) z =
                    heckew wt n k (heckew wt m k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\N. heckewcoeff wt m k (heckewcoeff wt n k c) N * nome (&1) z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`wt:num->complex`; `m:num`; `n:num`; `k:num`;
                  `f:complex->complex`; `c:num->complex`]
      HECKEW_HECKEW_QEXPANSION) THEN
    ASM_SIMP_TAC[];
    MP_TAC(SPECL [`wt:num->complex`; `n:num`; `m:num`; `k:num`;
                  `f:complex->complex`; `c:num->complex`]
      HECKEW_HECKEW_QEXPANSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`wt:num->complex`; `m:num`; `n:num`; `k:num`]
      HECKEWCOEFF_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[FUN_EQ_THM; o_THM] th])]);;

let HECKEW_MUL_COPRIME = prove
 (`!wt m n k f c.
        (!a b. wt(a * b) = wt a * wt b) /\
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> heckew wt m k (heckew wt n k f) z =
                    heckew wt (m * n) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\N. heckewcoeff wt m k (heckewcoeff wt n k c) N * nome (&1) z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`wt:num->complex`; `m:num`; `n:num`; `k:num`;
                  `f:complex->complex`; `c:num->complex`]
      HECKEW_HECKEW_QEXPANSION) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[HECKEWCOEFF_MUL_COPRIME] THEN
    MP_TAC(SPECL [`wt:num->complex`; `m * n:num`; `k:num`;
                  `f:complex->complex`; `c:num->complex`]
      HECKEW_QEXPANSION_SERIES) THEN
    ASM_SIMP_TAC[MULT_EQ_0]]);;

let HECKEW_PRIME_POWER = prove
 (`!wt p r k f c.
        wt 1 = Cx(&1) /\ (!a b. wt(a * b) = wt a * wt b) /\
        prime p /\ 1 <= r /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> heckew wt p k (heckew wt (p EXP r) k f) z =
                    heckew wt (p EXP (r + 1)) k f z +
                    wt p * Cx(&p) pow (k - 1) *
                    heckew wt (p EXP (r - 1)) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\N. heckewcoeff wt p k (heckewcoeff wt (p EXP r) k c) N *
        nome (&1) z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`wt:num->complex`; `p:num`; `p EXP r`; `k:num`;
                  `f:complex->complex`; `c:num->complex`]
      HECKEW_HECKEW_QEXPANSION) THEN
    ASM_SIMP_TAC[EXP_EQ_0];
    ASM_SIMP_TAC[HECKEWCOEFF_PRIME_POWER] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKEW_QEXPANSION_SERIES) THEN
    ASM_REWRITE_TAC[EXP_EQ_0]]);;

let DIRICHLET_CHARACTER_COMPLETELY_MULTIPLICATIVE = prove
 (`!N chi. dirichlet_character N chi
           ==> chi 1 = Cx(&1) /\ !a b. chi(a * b) = chi a * chi b`,
  MESON_TAC[DIRICHLET_CHARACTER_EQ_1; DIRICHLET_CHARACTER_MUL]);;

let HECKEW_CHAR_ALGEBRA = prove
 (`!N chi k f m n p r.
        ~(N = 0) /\ dirichlet_character N chi /\ 1 <= k /\
        modular_form_char k N chi f
        ==> (~(m = 0) /\ ~(n = 0)
             ==> !z. z IN upper_halfplane
                     ==> heckew chi m k (heckew chi n k f) z =
                         heckew chi n k (heckew chi m k f) z) /\
            (~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
             ==> !z. z IN upper_halfplane
                     ==> heckew chi m k (heckew chi n k f) z =
                         heckew chi (m * n) k f z) /\
            (prime p /\ 1 <= r
             ==> !z. z IN upper_halfplane
                     ==> heckew chi p k (heckew chi (p EXP r) k f) z =
                         heckew chi (p EXP (r + 1)) k f z +
                         chi p * Cx(&p) pow (k - 1) *
                         heckew chi (p EXP (r - 1)) k f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP DIRICHLET_CHARACTER_COMPLETELY_MULTIPLICATIVE) THEN
  MP_TAC(SPECL [`k:num`; `N:num`; `chi:num->complex`; `f:complex->complex`]
    MODULAR_FORM_CHAR_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC HECKEW_COMMUTE; MATCH_MP_TAC HECKEW_MUL_COPRIME;
    MATCH_MP_TAC HECKEW_PRIME_POWER] THEN
  EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T_n on M_k(Gamma1(N)), defined through the character decomposition, and   *)
(* its relations with the diamond operators.                                 *)
(* ------------------------------------------------------------------------- *)

let SLASH_VSUM = prove
 (`!k A s (g:B->complex->complex) z.
        FINITE s
        ==> modular_slash (&k) A (\w. vsum s (\i. g i w)) z =
            vsum s (\i. modular_slash (&k) A (g i) z)`,
  SIMP_TAC[SLASH_APPLY; VSUM_COMPLEX_LMUL]);;

let HECKEW_CMUL = prove
 (`!wt n k c f z. ~(n = 0)
                  ==> heckew wt n k (\w. c * f w) z = c * heckew wt n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew; SLASH_CMUL] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKEW_UHP_EQ = prove
 (`!wt n k f g z.
        ~(n = 0) /\ z IN upper_halfplane /\
            (!w. w IN upper_halfplane ==> f w = g w)
        ==> heckew wt n k f z = heckew wt n k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC SLASH_UHP_EQ THEN
  ASM_MESON_TAC[HNF_DET_POS]);;

let DIAMOND_CHAR = prove
 (`!N k chi g d z.
        ~(N = 0) /\ dirichlet_character N chi /\ modular_form_char k N chi g /\
        coprime(d,N) /\ z IN upper_halfplane
        ==> diamond N k (&d) g z = chi d * g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  MP_TAC(SPECL [`N:num`; `&d:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
  UNDISCH_TAC `modular_form_char k N chi g` THEN
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
  DISCH_THEN(MP_TAC o SPECL [`gamma0d N (&d)`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `(gamma0d N (&d))$2$2`;
                `d:num`] DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let heckeg1 = new_definition
 `heckeg1 N n k f z =
    vsum {chi | dirichlet_character N chi}
         (\chi. heckew chi n k (charproj N k chi f) z)`;;

let DIAMOND_COMMUTE = prove
 (`!N k f d e z.
        modular_form k (congruence_subgroup_1 N) f /\ coprime(d,&N) /\
            coprime(e,&N) /\
        z IN upper_halfplane
        ==> diamond N k d (diamond N k e f) z =
            diamond N k e (diamond N k d f) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `d:int`] GAMMA0D) THEN
  MP_TAC(SPECL [`N:num`; `e:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!d e. diamond N k d (diamond N k e f) z =
          modular_slash (&k) (gamma0d N d) (diamond N k e f) z`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[diamond]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIAMOND_SLASH] THEN MATCH_MP_TAC DIAMOND_CONG THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `((gamma0d N d)$2$2 == d) (mod &N)` THEN
    UNDISCH_TAC `coprime(d:int,&N)` THEN UNDISCH_TAC `coprime(e:int,&N)` THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `((gamma0d N d)$2$2 == d) (mod &N)` THEN
    UNDISCH_TAC `((gamma0d N e)$2$2 == e) (mod &N)` THEN
    CONV_TAC INTEGER_RULE]);;

let CHARPROJ_DIAMOND = prove
 (`!N k chi f d z.
        ~(N = 0) /\ dirichlet_character N chi /\
            modular_form k (congruence_subgroup_1 N) f /\
        coprime(d,N) /\ z IN upper_halfplane
        ==> charproj N k chi (diamond N k (&d) f) z =
            chi d * charproj N k chi f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `&d:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `modular_slash (&k) (gamma0d N (&d)) (charproj N k chi f) z` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CHARPROJ_SLASH] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN ASM_REWRITE_TAC[]]
    THEN
  SUBGOAL_THEN
   `charproj N k chi f =
    \w. inv(Cx(&(phi N))) *
        vsum {e | e < N /\ coprime(e,N)}
             (\e. cnj(chi e) * diamond N k (&e) f w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; charproj]; ALL_TAC] THEN
  SIMP_TAC[SLASH_CMUL_VSUM; FINITE_UNITS_MOD; ETA_AX] THEN
  REWRITE_TAC[charproj] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`N:num`; `&e:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM diamond] THEN MATCH_MP_TAC DIAMOND_COMMUTE THEN
  ASM_REWRITE_TAC[GSYM num_coprime]);;

let HECKEW_ZERO = prove
 (`!wt n k z. heckew wt n k (\w. Cx(&0)) z = Cx(&0)`,
  REWRITE_TAC[heckew; SLASH_0; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

let HECKEG1_CHAR = prove
 (`!N n k chi f z.
        ~(N = 0) /\ ~(n = 0) /\ coprime(n,N) /\ dirichlet_character N chi /\
        modular_form_char k N chi f /\ z IN upper_halfplane
        ==> heckeg1 N n k f z = heckew chi n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckeg1] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {chr | dirichlet_character N chr}
         (\chr. if chr = chi then heckew chi n k f z else vec 0)` THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `chr:num->complex` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC HECKEW_UHP_EQ THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHARPROJ_SELF THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `heckew chr n k (\w. Cx(&0)) z` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[HECKEW_ZERO]] THEN
    MATCH_MP_TAC HECKEW_UHP_EQ THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHARPROJ_OTHER THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_MESON_TAC[]]);;
the_interface := mf_heckechar_saved_interface;;
