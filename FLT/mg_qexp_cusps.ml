(* ========================================================================= *)
(* q-expansions at the cusps of a modular form on Gamma_1(M) whose           *)
(* q-expansion at i oo is integral, or integral up to a power of the level.  *)
(*                                                                           *)
(* The theorems are                                                          *)
(* EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_FRICKE_COEFF,              *)
(* EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_COEFF and                  *)
(* EXISTS_INTEGRAL_QEXP_LEVEL_POW_SMUL_SLASH_OF_MEM_GAMMA0. (Weights are     *)
(* natural numbers. The slash by a matrix of positive determinant is         *)
(* modular_slash of Modular/modular_forms.ml, without a power of the         *)
(* determinant; the Fricke matrix is ring_mat2 (&0) (-- &1) (&N) (&0).       *)
(* Integral means complex_algebraic_integer; integral q-expansions are       *)
(* is_integral_qexp of FLT/modcurve_x1.ml. The second theorem is taken       *)
(* at a matrix of SL2(Z), the third at a matrix of Gamma_0(M).)              *)
(*                                                                           *)
(* Route.                                                                    *)
(* 1. The Fricke slash. EXISTS_NE_ZERO_ISINTEGRAL_MUL_QEXPANSION_SLASH_      *)
(* FRICKE_COEFF (FLT/mf_frickedenom.ml) gives a nonzero integer D that       *)
(* clears the denominators of all coefficients. Each coefficient is          *)
(* integral up to a power of N (level_pow_integers N, a ring):               *)
(* QEXPANSION_SLASH_COEFF_MEM_OF_PEAKED_AUXILIARY (FLT/                      *)
(* mf_peakedaux.ml) for the group gamma1_sconj N = S^-1 Gamma_1(N) S, the    *)
(* form modular_slash (&k) diag(1,N) f, whose slash by S is the Fricke       *)
(* slash, and the peaked form of EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM         *)
(* (FLT/mg_siegel_forms.ml) carried over by S. Then N ^ D clears all         *)
(* denominators (ALGINT_LEVEL_POW_OF_MULTIPLE: a divisor m of a power of N   *)
(* divides N ^ m). For N = 1 the Fricke matrix is S; for N = 2 a form of     *)
(* odd weight vanishes.                                                      *)
(* 2. All cusps. slash_qexp_level_integral M k f Bv: the expansion of width  *)
(* M of modular_slash (&k) Bv f is integral up to a power of M. It holds for *)
(* the identity matrix and passes from Bv to Bv S (the dilation z |-> M z of *)
(* modular_slash (&k) Bv f is a form on Gamma_1(M * M) and the first theorem *)
(* applies to it: SLASH_MUL_S_QCOEFF), to Bv T^j (roots of unity) and to -Bv *)
(* (a sign); then SL2Z_INDUCT.                                               *)
(* 3. Matrices of Gamma_0(M). GAMMA0_SLASH_INTEGRAL_QEXP_CMUL (FLT/          *)
(* mf_ratslash.ml) is the statement with a nonzero integer D in the place    *)
(* of the power of M. By the second theorem the coefficients p1 n / D are    *)
(* algebraic integers up to M ^ a, so D divides M ^ a * p1 n                 *)
(* (INT_DIVIDES_OF_ALGEBRAIC_INTEGER_QUOTIENT, from                          *)
(* INTEGRAL_ELEMENT_PRIME_SUBFIELD of ANT/integral.ml).                      *)
(*                                                                           *)
(* General lemmas: DIVIDES_EXP_SELF_OF_DIVIDES_EXP;                          *)
(* ALGINT_LEVEL_POW_OF_MULTIPLE and                                          *)
(* INT_DIVIDES_OF_ALGEBRAIC_INTEGER_QUOTIENT (FLT/mf_esymmcongr.ml has       *)
(* the second one for integral_element, INT_DIVIDES_OF_CX_EQ_MUL_INTEGRAL);  *)
(* GAMMAN_SL2Z_CONJ_GAMMA1, GAMMA1_FRICKE_CONJ,                              *)
(* GAMMA1_SLASH_SL2Z_MODULAR_FORM, GAMMA1_FRICKE_MODULAR_FORM.               *)
(*                                                                           *)
(* Loading: the order of the needs lines and the calls of prioritize         *)
(* between them are chosen so that in a fresh load every file is read under  *)
(* the order of the numeral priorities that a fresh load of the first of     *)
(* these lines that reads it gives it (FLT/mf_qorder.ml is named for         *)
(* the order only). type_invention_error is off for the needs lines and on   *)
(* for the text, which is read with the complex numbers first; the           *)
(* interface and the flag are restored at the end.                           *)
(* ========================================================================= *)

let mg_qexp_cusps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_siegel_forms.ml";;
type_invention_error := false;;
needs "FLT/mf_level.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qorder.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_peakedaux.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;
type_invention_error := true;;

let mg_qexp_cusps_saved_interface = !the_interface;;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The conjugate of Gamma_1(N) by S: the matrices of SL2(Z) with upper right *)
(* entry divisible by N and diagonal entries congruent to 1. It is a         *)
(* subgroup of finite index, and it contains T^N and S T S^-1.               *)
(* ------------------------------------------------------------------------- *)

let gamma1_sconj = new_definition
 `gamma1_sconj N =
    {Av | Av IN group_carrier modular_group /\ &N divides Av$1$2 /\
          (Av$1$1 == &1) (mod &N) /\ (Av$2$2 == &1) (mod &N)}`;;

let IN_GAMMA1_SCONJ = prove
 (`!N a b c d.
        ring_mat2 a b c d IN gamma1_sconj N <=>
        a * d - b * c = &1 /\ &N divides b /\
        (a == &1) (mod &N) /\ (d == &1) (mod &N)`,
  REWRITE_TAC[gamma1_sconj; IN_ELIM_THM; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT]);;

let GAMMA1_SCONJ_SUBGROUP = prove
 (`!N. gamma1_sconj N subgroup_of modular_group`,
  GEN_TAC THEN REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET] THEN
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_1_MAT2; mat2_adj;
              INTEGER_MATRIX_MUL_MAT2; IN_GAMMA1_SCONJ;
              IN_MODULAR_GROUP_MAT2] THEN
  SPEC_TAC(`&N:int`,`n:int`) THEN GEN_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  (INT_ARITH_TAC ORELSE CONV_TAC INTEGER_RULE ORELSE CONV_TAC INT_RING));;

let GAMMA1_SCONJ_ELEMENTS = prove
 (`!N. ring_mat2 (&1) (&N) (&0) (&1) IN gamma1_sconj N /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s)
       IN gamma1_sconj N`,
  GEN_TAC THEN
  REWRITE_TAC[sl2_s; sl2_t; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
              IN_GAMMA1_SCONJ] THEN
  CONV_TAC INT_REDUCE_CONV THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  GEN_TAC THEN REPEAT CONJ_TAC THEN
  (INT_ARITH_TAC ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SCONJ_CONJ = prove
 (`!N hh. hh IN congruence_subgroup_1 N
          ==> ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring (mat2_adj sl2_s) hh) sl2_s
              IN gamma1_sconj N`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; sl2_s; mat2_adj; INTEGER_MATRIX_MUL_MAT2; IN_GAMMA1;
              IN_GAMMA1_SCONJ] THEN
  SPEC_TAC(`&N:int`,`n:int`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SCONJ_FINITE_COSETS = prove
 (`!N. ~(N = 0) ==> FINITE(group_cosets modular_group (gamma1_sconj N))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\x. right_coset modular_group (gamma1_sconj N)
                (ring_matrix_mul integer_ring (mat2_adj sl2_s)
                 (sl2z_coset_rep (congruence_subgroup_1 N) x)))
          (group_cosets modular_group (congruence_subgroup_1 N))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:mat2->bool` THEN
  REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:mat2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `right_coset modular_group (congruence_subgroup_1 N)
      (ring_matrix_mul integer_ring sl2_s gg)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `ring_matrix_mul integer_ring sl2_s (gg:mat2)` THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
         [`congruence_subgroup_1 N`; `ring_matrix_mul integer_ring sl2_s
          (gg:mat2)`] SL2Z_COSET_REP_COSET) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; MAT2_MUL_IN_SL2Z;
               MAT2_S_IN_SL2Z] THEN
  SPEC_TAC(`sl2z_coset_rep (congruence_subgroup_1 N)
             (right_coset modular_group (congruence_subgroup_1 N)
              (ring_matrix_mul integer_ring sl2_s gg))`,
           `r:mat2`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hh:mat2` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; GAMMA1_SCONJ_SUBGROUP; MAT2_MUL_IN_SL2Z;
               MAT2_ADJ_IN_SL2Z; MAT2_S_IN_SL2Z] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring gg
       (mat2_adj(ring_matrix_mul integer_ring (mat2_adj sl2_s) r)) =
    ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (mat2_adj sl2_s) hh) sl2_s`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix_mul integer_ring sl2_s (gg:mat2) =
      ring_matrix_mul integer_ring (hh:mat2) r`; `r IN
          group_carrier modular_group`] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`hh:mat2`; `r:mat2`; `gg:mat2`] THEN
    REWRITE_TAC[FORALL_MAT2; sl2_s; mat2_adj; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
                IN_MODULAR_GROUP_MAT2] THEN
    CONV_TAC INT_RING;
    MATCH_MP_TAC GAMMA1_SCONJ_CONJ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The complex numbers that a power of N makes integral: a ring.             *)
(* ------------------------------------------------------------------------- *)

let level_pow_integers = new_definition
 `level_pow_integers N =
    {x | ?b. complex_algebraic_integer(Cx(&N) pow b * x)}`;;

let LEVEL_POW_INTEGERS_RING = prove
 (`!N. Cx(&1) IN level_pow_integers N /\
       (!x y. x IN level_pow_integers N /\ y IN level_pow_integers N
              ==> x + y IN level_pow_integers N /\
                  x * y IN level_pow_integers N) /\
       (!x. x IN level_pow_integers N ==> --x IN level_pow_integers N)`,
  GEN_TAC THEN REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LID;
                COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:num`)
     (X_CHOOSE_TAC `b2:num`)) THEN
    CONJ_TAC THEN EXISTS_TAC `b1 + b2:num` THENL
     [REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
      MATCH_MP_TAC(el 2 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
      ASM_SIMP_TAC[ALGINT_POW_ADD];
      REWRITE_TAC[COMPLEX_POW_ADD] THEN
      SUBST1_TAC(COMPLEX_RING
       `(Cx(&N) pow b1 * Cx(&N) pow b2) * x * y =
        (Cx(&N) pow b1 * x) * (Cx(&N) pow b2 * y)`) THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:complex` THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b1:num` THEN REWRITE_TAC[COMPLEX_MUL_RNEG] THEN
    REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_NEG]]);;

let LEVEL_POW_INTEGERS_MUL_ALGINT = prove
 (`!N x y. complex_algebraic_integer x /\ y IN level_pow_integers N
           ==> x * y IN level_pow_integers N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b1:num` THEN DISCH_TAC THEN
  SUBST1_TAC(COMPLEX_RING
   `Cx(&N) pow b1 * x * y = x * (Cx(&N) pow b1 * y)`) THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A divisor m <> 0 of a power of N divides N^m; so if D x and N^b x are     *)
(* algebraic integers (D <> 0), then N^D x is one.                           *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_EXP_SELF_OF_DIVIDES_EXP = prove
 (`!m N b. ~(m = 0) /\ m divides N EXP b ==> m divides N EXP m`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `b:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 1` THENL [ASM_REWRITE_TAC[DIVIDES_1]; ALL_TAC] THEN
  ABBREV_TAC `d = gcd(m,N)` THEN
  SUBGOAL_THEN `d divides m /\ d divides N` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GCD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 1)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM COPRIME_GCD] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `N:num`; `b:num`] COPRIME_REXP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[coprime] THEN
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  UNDISCH_TAC `d divides m` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(m1 = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(d * m1 = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m1:num) < d * m1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m1 = 1 * m1:num`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    MAP_EVERY UNDISCH_TAC [`~(d = 0)`; `~(d = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m1:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `b:num`]) THEN ANTS_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `d * m1:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    DISCH_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `N * N EXP m1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
    MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
    UNDISCH_TAC `(m1:num) < d * m1` THEN ARITH_TAC]);;

let ALGINT_LEVEL_POW_OF_MULTIPLE = prove
 (`!N D b x.
     ~(D = 0) /\ complex_algebraic_integer(Cx(&D) * x) /\
     complex_algebraic_integer(Cx(&N) pow b * x)
     ==> complex_algebraic_integer(Cx(&N) pow D * x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m = gcd(D,N EXP b)` THEN
  SUBGOAL_THEN `m divides D /\ m divides N EXP b /\ ~(m = 0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[GCD; GCD_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `?u v:int. &m = &D * u + &(N EXP b) * v`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&D:int`; `&(N EXP b):int`] int_gcd) THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[NUM_GCD] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_algebraic_integer(Cx(&m) * x)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `Cx(&m) * x = Cx(real_of_int u) * (Cx(&D) * x) +
                   Cx(real_of_int v) * (Cx(&N) pow b * x)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&m:int = &D * u + &(N EXP b) * v` THEN
      DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th;
                  GSYM REAL_OF_NUM_POW] THEN
      DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
      REWRITE_TAC[CX_ADD; CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC(el 2 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
      CONJ_TAC THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
      ASM_REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `N:num`; `b:num`]
    DIVIDES_EXP_SELF_OF_DIVIDES_EXP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
  SUBGOAL_THEN `(m:num) <= D` ASSUME_TAC THENL
   [MP_TAC(SPECL [`m:num`; `D:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&N) pow D * x = Cx(&(N EXP (D - m) * q)) * (Cx(&m) * x)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `Cx(&N) pow D = Cx(&(N EXP (D - m) * q)) * Cx(&m)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_ASSOC]) THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_POW; CX_INJ; REAL_OF_NUM_POW;
                REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(a * q) * m = a * (m * q):num`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM EXP_ADD] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `(m:num) <= D` THEN ARITH_TAC;
    MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    ASM_REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* Matrix computations: the conjugations that carry gamma1_sconj N into      *)
(* Gamma_1(N), and the translation of the conditions on a cusp.              *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_SCONJ_DIAG_CONJ = prove
 (`!N Av. Av IN gamma1_sconj N
          ==> ?Bv. Bv IN congruence_subgroup_1 N /\
                   ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&N))
                       Av =
                   ring_matrix_mul integer_ring Bv
                       (ring_mat2 (&1) (&0) (&0) (&N))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_GAMMA1_SCONJ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b0:int` SUBST_ALL_TAC) STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(ring_mat2 a b0 (c * &N) d:mat2)` THEN
  REWRITE_TAC[IN_GAMMA1; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SCONJ_S_CONJ = prove
 (`!N Av. Av IN gamma1_sconj N
          ==> ?Bv. Bv IN congruence_subgroup_1 N /\
                   ring_matrix_mul integer_ring sl2_s Av =
                       ring_matrix_mul integer_ring Bv sl2_s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_GAMMA1_SCONJ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN EXISTS_TAC `(ring_mat2 d (--c) (--b) a:mat2)` THEN
  REWRITE_TAC[IN_GAMMA1; INTEGER_MATRIX_MUL_MAT2; sl2_s; MAT2_EQ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SCONJ_CUSP_TRANSLATE = prove
 (`!N b. b IN group_carrier modular_group
         ==> (ring_matrix_mul integer_ring sl2_s b IN congruence_subgroup_1 N
              ==> mat2_neg(ring_matrix_mul integer_ring b (mat2_adj sl2_s))
                  IN gamma1_sconj N) /\
             (mat2_neg(ring_matrix_mul integer_ring sl2_s b) IN
              congruence_subgroup_1 N
              ==> ring_matrix_mul integer_ring b (mat2_adj sl2_s) IN
                  gamma1_sconj N) /\
             (!j. ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring sl2_s b)
                   (ring_mat2 (&1) j (&0) (&1)))
                           (mat2_adj sl2_s) IN congruence_subgroup_1 N
                  ==> ring_matrix_mul integer_ring b
                      (ring_mat2 (&1) j (&0) (&1)) IN gamma1_sconj N) /\
             (!j.
              mat2_neg(ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring
                        (ring_matrix_mul integer_ring sl2_s b)
                                              (ring_mat2 (&1) j (&0) (&1)))
                                    (mat2_adj sl2_s)) IN
                                        congruence_subgroup_1 N
                  ==>
                  mat2_neg(ring_matrix_mul integer_ring b
                           (ring_mat2 (&1) j (&0) (&1)))
                      IN gamma1_sconj N)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; sl2_s; mat2_adj; INTEGER_MATRIX_MUL_MAT2; mat2_neg; 
              IN_GAMMA1; IN_GAMMA1_SCONJ; IN_MODULAR_GROUP_MAT2] THEN
  SPEC_TAC(`&N:int`,`n:int`) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SCONJ_SUBSET_SL2Z = prove
 (`!N. gamma1_sconj N SUBSET group_carrier modular_group`,
  REWRITE_TAC[gamma1_sconj; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let GAMMA1_SCONJ_S_MODULAR_FORM = prove
 (`!N w th. modular_form w (congruence_subgroup_1 N) th
            ==> modular_form w (gamma1_sconj N) (modular_slash (&w) sl2_s th)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`w:num`; `congruence_subgroup_1 N`; `gamma1_sconj N`; `sl2_s`;
    `th:complex->complex`]
   MODULAR_FORM_SLASH_CONJ) THEN
  REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GAMMA1_SCONJ_SUBSET_SL2Z;
              GAMMA1_SCONJ_S_CONJ] THEN
  REWRITE_TAC[sl2_s; INTEGER_MATRIX_DET_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[]);;

let GAMMA1_SCONJ_DIAG_MODULAR_FORM = prove
 (`!N k f. ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f
           ==> modular_form k (gamma1_sconj N)
                (modular_slash (&k) (ring_mat2 (&1) (&0) (&0) (&N)) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num`; `congruence_subgroup_1 N`; `gamma1_sconj N`;
    `(ring_mat2 (&1) (&0) (&0) (&N):mat2)`;
    `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GAMMA1_SCONJ_SUBSET_SL2Z;
                  GAMMA1_SCONJ_DIAG_CONJ] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_LID; INT_MUL_LZERO;
              INT_SUB_RZERO;
              INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The slash by diag(1,N) of a form on Gamma_1(N): its expansion of width N  *)
(* has the coefficients of the form divided by N^k; the slash by the Fricke  *)
(* matrix is the slash by S of it. The slash by S twice is the sign (-1)^w.  *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_DIAG_SLASH_QCOEFF = prove
 (`!N k f. ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f
           ==> qcoefficient (&N)
               (modular_slash (&k) (ring_mat2 (&1) (&0) (&0) (&N)) f) =
               \n. inv(Cx(&N) pow k) * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID;
              COMPLEX_ADD_RID; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MP_TAC(ISPECL [`k:num`; `congruence_subgroup_1 N`; `f:complex->complex`; `1`]
    MODULAR_FORM_QEXPANSION_WIDTH) THEN
  ASM_REWRITE_TAC[LE_REFL; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
  DISCH_THEN(MP_TAC o SPEC `z / Cx(&N)`) THEN
  REWRITE_TAC[nome; COMPLEX_DIV_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX] THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]);;

let FRICKE_SLASH_AS_S_SLASH = prove
 (`!N k f z.
      ~(N = 0) /\ z IN upper_halfplane
      ==> modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0)) f z =
          modular_slash (&k) sl2_s
              (modular_slash (&k) (ring_mat2 (&1) (&0) (&0) (&N)) f) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `(ring_mat2 (&1) (&0) (&0) (&N):mat2)`; `sl2_s`;
                 `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[sl2_s; INTEGER_MATRIX_DET_MAT2; INT_MUL_LID; INT_MUL_LZERO;
                    INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[sl2_s; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN INT_ARITH_TAC]);;

let QCOEFF_SLASH_S_SLASH_S = prove
 (`!N w th. modular_form w (congruence_subgroup_1 N) th
            ==> qcoefficient (&1)
                (modular_slash (&w) sl2_s (modular_slash (&w) sl2_s th)) =
                \n. (--Cx(&1)) pow w * qcoefficient (&1) th n`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1) (\z. (--Cx(&1)) pow w * (th:complex->complex) z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:num`; `sl2_s`; `sl2_s`; `th:complex->complex`;
                   `z:complex`] SLASH_MUL_SL2Z) THEN
    ASM_REWRITE_TAC[MAT2_S_IN_SL2Z] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MAT2_S_SQUARED; SLASH_NEG; SLASH_ID];
    MATCH_MP_TAC QCOEFF_CMUL THEN REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 N`] THEN
    ASM_REWRITE_TAC[LE_REFL; CONGRUENCE_SUBGROUP_1_TRANSLATION]]);;

let SLASH_S_PEAKED_DECAY = prove
 (`!N w th m0 dl.
     (!b. b IN group_carrier modular_group /\
          ~(b IN congruence_subgroup_1 N) /\
              ~(mat2_neg b IN congruence_subgroup_1 N) /\
          (!j.
           ~(ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring b (ring_mat2 (&1) j (&0) (&1)))
                          (mat2_adj sl2_s) IN congruence_subgroup_1 N) /\
               ~(mat2_neg(ring_matrix_mul integer_ring
                          (ring_matrix_mul integer_ring b
                           (ring_mat2 (&1) j (&0) (&1)))
                                   (mat2_adj sl2_s))
                 IN congruence_subgroup_1 N))
          ==> ?M c. !z. c <= Im z
                        ==> norm(modular_slash (&w) b th z) <=
                            M * exp(--(&2 * pi * (&m0 + dl)) * Im z))
     ==> !b. b IN group_carrier modular_group /\
             (!j.
              ~(ring_matrix_mul integer_ring b (ring_mat2 (&1) j (&0) (&1)) IN
                gamma1_sconj N) /\
                  ~(mat2_neg
                    (ring_matrix_mul integer_ring b
                     (ring_mat2 (&1) j (&0) (&1)))
                    IN gamma1_sconj N)) /\
             ~(ring_matrix_mul integer_ring b (mat2_adj sl2_s) IN
               gamma1_sconj N) /\
             ~(mat2_neg (ring_matrix_mul integer_ring b (mat2_adj sl2_s)) IN
               gamma1_sconj N)
             ==> ?M c. !z. c <= Im z
                           ==>
                           norm(modular_slash (&w) b
                                (modular_slash (&w) sl2_s th) z) <=
                               M * exp(--(&2 * pi * (&m0 + dl)) * Im z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `b:mat2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_mul integer_ring sl2_s (b:mat2)`)
  THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z] THEN
    MP_TAC(SPECL [`N:num`; `b:mat2`] GAMMA1_SCONJ_CUSP_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `c:real` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`M:real`; `max c (&1)`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN UNDISCH_TAC `&1 <= Im z` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:num`; `sl2_s`; `b:mat2`; `th:complex->complex`;
                 `z:complex`] SLASH_MUL_SL2Z) THEN
  ASM_REWRITE_TAC[MAT2_S_IN_SL2Z] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients at i oo of the slash by the Fricke matrix are integral   *)
(* up to a power of N depending on the coefficient: the peaked auxiliary     *)
(* form, carried to the conjugate of Gamma_1(N) by S.                        *)
(* ------------------------------------------------------------------------- *)

let FRICKE_SLASH_COEFF_LEVEL_POW_INTEGERS = prove
 (`!N k f a.
      2 <= N /\ (ODD k ==> 3 <= N) /\
          modular_form k (congruence_subgroup_1 N) f /\
      (!n. complex_algebraic_integer(Cx(&N) pow a * qcoefficient (&1) f n))
      ==> !n. qcoefficient (&1)
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0)) f) n
              IN level_pow_integers N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`] EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w:num`; `m0:num`; `a1:num`; `dl:real`; `th:complex->complex`] THEN
  STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
       (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) f)
       =
    qcoefficient (&1)
        (modular_slash (&k) sl2_s
         (modular_slash (&k) (ring_mat2 (&1) (&0) (&0) (&N):mat2) f))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRICKE_SLASH_AS_S_SLASH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_algebraic_integer((--Cx(&1)) pow w)` ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_POW THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_NEG THEN
    REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC QEXPANSION_SLASH_COEFF_MEM_OF_PEAKED_AUXILIARY THEN
  MAP_EVERY EXISTS_TAC
   [`gamma1_sconj N`; `N:num`; `w:num`; `modular_slash (&w) sl2_s th`;
    `m0:num`;
    `dl:real`] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (modular_slash (&w) sl2_s (modular_slash (&w) sl2_s th))
       =
    \n. (--Cx(&1)) pow w * qcoefficient (&1) th n`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFF_SLASH_S_SLASH_S THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GAMMA1_SCONJ_SUBGROUP; GAMMA1_SCONJ_ELEMENTS;
              LEVEL_POW_INTEGERS_RING; GSYM group_cosets] THEN
  ASM_SIMP_TAC[GAMMA1_SCONJ_FINITE_COSETS; LT_NZ;
               GAMMA1_SCONJ_DIAG_MODULAR_FORM; GAMMA1_DIAG_SLASH_QCOEFF;
               GAMMA1_SCONJ_S_MODULAR_FORM; COMPLEX_MUL_RZERO] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
    EXISTS_TAC `a + k:num` THEN
    SUBGOAL_THEN
     `Cx(&N) pow (a + k) * inv(Cx(&N) pow k) * qcoefficient (&1) f i =
      Cx(&N) pow a * qcoefficient (&1) f i`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN
    SUBGOAL_THEN `~(Cx(&N) pow k = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
    EXISTS_TAC `a1:num` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(--Cx(&1)) pow w * inv(qcoefficient (&1) th m0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LEVEL_POW_INTEGERS_MUL_ALGINT THEN
      ASM_REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
      EXISTS_TAC `a1:num` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(--Cx(&1)) pow w * (--Cx(&1)) pow w = Cx(&1)`
      MP_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN
        REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                    COMPLEX_POW_ONE];
        UNDISCH_TAC `~(qcoefficient (&1) th m0 = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD]];
    X_GEN_TAC `i:num` THEN MATCH_MP_TAC LEVEL_POW_INTEGERS_MUL_ALGINT THEN
    ASM_REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
    EXISTS_TAC `a1:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SLASH_S_PEAKED_DECAY THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The slash by the Fricke matrix: integral up to one power of N. A nonzero  *)
(* integer D clears all denominators; so the power N^D does. For N = 1 the   *)
(* Fricke matrix is S; for N = 2 a form of odd weight vanishes.              *)
(* ------------------------------------------------------------------------- *)

let EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_FRICKE_COEFF = prove
 (`!N k (f:complex->complex) a.
      ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f /\
      (!n. complex_algebraic_integer(Cx(&N) pow a * qcoefficient (&1) f n))
      ==> ?b. !n. complex_algebraic_integer
                   (Cx(&N) pow b *
                    qcoefficient (&1)
                        (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0))
                         f) n)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `2 <= N /\ (ODD k ==> 3 <= N)` THENL
   [POP_ASSUM STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `a:num`; `f:complex->complex`]
      EXISTS_NE_ZERO_ISINTEGRAL_MUL_QEXPANSION_SLASH_FRICKE_COEFF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `D:num` THEN X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`; `a:num`]
      FRICKE_SLASH_COEFF_LEVEL_POW_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:num`) THEN
    MATCH_MP_TAC ALGINT_LEVEL_POW_OF_MULTIPLE THEN
    EXISTS_TAC `b1:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `N = 1 \/ N = 2 /\ ODD k` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(2 <= N /\ (ODD k ==> 3 <= N))`; `~(N = 0)`] THEN
    ASM_CASES_TAC `ODD k` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `a:num` THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f) =
         qcoefficient (&1) f`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    UNDISCH_TAC `modular_form k (congruence_subgroup_1 1) f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_GAMMA1] THEN CONV_TAC INTEGER_RULE;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `0` THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC `modular_form k (congruence_subgroup_1 2) f` THEN
      REWRITE_TAC[MODULAR_FORM] THEN
      DISCH_THEN(MP_TAC o SPECL
                 [`mat2_neg (ring_matrix_1 integer_ring)`; `z:complex`] o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[SLASH_NEG; SLASH_ID; COMPLEX_POW_NEG; GSYM NOT_ODD;
                      COMPLEX_POW_ONE] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; mat2_neg; IN_GAMMA1] THEN
        CONV_TAC INTEGER_RULE;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&2) (&0):mat2) f) =
      qcoefficient (&1) (\z:complex. Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[SLASH_APPLY; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN CONV_TAC INT_REDUCE_CONV;
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN
      REWRITE_TAC[COND_ID; COMPLEX_MUL_RZERO;
                  COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]]);;

(* ------------------------------------------------------------------------- *)
(* The slash of a form on Gamma_1(N) by a matrix of SL2(Z) is a form on the  *)
(* principal congruence subgroup; its dilation z -> M z is a form on         *)
(* Gamma_1(M * M); the Fricke matrix normalizes Gamma_1(N).                  *)
(* ------------------------------------------------------------------------- *)

let GAMMAN_SL2Z_CONJ_GAMMA1 = prove
 (`!N Bv Av. Bv IN group_carrier modular_group /\
  Av IN principal_congruence_subgroup N
             ==> ?Cv. Cv IN congruence_subgroup_1 N /\
                 ring_matrix_mul integer_ring Bv Av =
                     ring_matrix_mul integer_ring Cv Bv`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; IN_GAMMAN] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`;
    `a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (ring_mat2 p q r s) (ring_mat2 a b c d))
                       (mat2_adj(ring_mat2 p q r s))` THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_GAMMA1; MAT2_EQ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SQUARE_DIAG_CONJ = prove
 (`!M Av. Av IN congruence_subgroup_1 (M * M)
          ==> ?Bv. Bv IN principal_congruence_subgroup M /\
                   ring_matrix_mul integer_ring (ring_mat2 (&M) (&0) (&0) (&1))
                       Av =
                   ring_matrix_mul integer_ring Bv
                       (ring_mat2 (&M) (&0) (&0) (&1))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_GAMMA1; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c0:int` SUBST_ALL_TAC) STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(ring_mat2 a (&M * b) (&M * c0) d:mat2)` THEN
  REWRITE_TAC[IN_GAMMAN; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&M:int`,`m:int`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_FRICKE_CONJ = prove
 (`!N Av. Av IN congruence_subgroup_1 N
          ==> ?Bv. Bv IN congruence_subgroup_1 N /\
                   ring_matrix_mul integer_ring
                       (ring_mat2 (&0) (-- &1) (&N) (&0)) Av =
                   ring_matrix_mul integer_ring Bv
                       (ring_mat2 (&0) (-- &1) (&N) (&0))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_GAMMA1] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c0:int` SUBST_ALL_TAC) STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(ring_mat2 d (--c0) (--(&N * b)) a:mat2)` THEN
  REWRITE_TAC[IN_GAMMA1; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  (CONV_TAC INT_RING ORELSE CONV_TAC INTEGER_RULE));;

let GAMMA1_SLASH_SL2Z_MODULAR_FORM = prove
 (`!N k f Bv. modular_form k (congruence_subgroup_1 N) f /\
  Bv IN group_carrier modular_group
              ==> modular_form k (principal_congruence_subgroup N)
                  (modular_slash (&k) Bv f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num`; `congruence_subgroup_1 N`; `principal_congruence_subgroup N`;
    `Bv:mat2`; `f:complex->complex`]
   MODULAR_FORM_SLASH_CONJ) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GAMMAN_SUBSET_SL2Z] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `Bv IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAN_SL2Z_CONJ_GAMMA1 THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

let GAMMAN_DILATION_MODULAR_FORM = prove
 (`!M k gf. ~(M = 0) /\ modular_form k (principal_congruence_subgroup M) gf
            ==> modular_form k (congruence_subgroup_1 (M * M))
                 (modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1)) gf)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num`; `principal_congruence_subgroup M`; `congruence_subgroup_1
    (M * M)`; `(ring_mat2 (&M) (&0) (&0) (&1):mat2)`;
    `gf:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GAMMAN_SUBSET_SL2Z;
                  GAMMA1_SQUARE_DIAG_CONJ] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
              INT_SUB_RZERO;
              INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[LT_NZ]);;

let GAMMA1_FRICKE_MODULAR_FORM = prove
 (`!N k f. ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f
           ==> modular_form k (congruence_subgroup_1 N)
                (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0)) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num`; `congruence_subgroup_1 N`; `congruence_subgroup_1 N`;
    `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`;
    `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GAMMA1_FRICKE_CONJ] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_LZERO; INT_MUL_LNEG;
              INT_MUL_LID;
              INT_SUB_LZERO; INT_NEG_NEG; INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The dilation z -> M z of the slash of f by a matrix of SL2(Z): a form on  *)
(* Gamma_1(M * M) whose coefficients of width 1 are those of width M of the  *)
(* slash; and the slash by S through the Fricke slash of the dilation.       *)
(* ------------------------------------------------------------------------- *)

let DILATED_SLASH_MODULAR_FORM = prove
 (`!M k f Bv.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group
     ==> modular_form k (congruence_subgroup_1 (M * M))
          (modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1))
           (modular_slash (&k) Bv f))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAN_DILATION_MODULAR_FORM THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA1_SLASH_SL2Z_MODULAR_FORM THEN
  ASM_REWRITE_TAC[]);;

let DILATION_QCOEFF = prove
 (`!M k f Bv.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group
     ==> qcoefficient (&1)
         (modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1))
          (modular_slash (&k) Bv f)) =
         qcoefficient (&M) (modular_slash (&k) Bv f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `f:complex->complex`; `Bv:mat2`]
    GAMMA1_SLASH_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`modular_slash (&k) Bv f`,`gf:complex->complex`) THEN GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID;
              COMPLEX_DIV_1] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&M) * z`) THEN
  SUBGOAL_THEN `nome (&M) (Cx(&M) * z) = nome (&1) z` SUBST1_TAC THENL
   [REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]]);;

let FRICKE_DILATION_SLASH = prove
 (`!M k (gf:complex->complex) u.
     ~(M = 0) /\ u IN upper_halfplane
     ==> modular_slash (&k) sl2_s gf u =
         Cx(&M) pow k *
         modular_slash (&k) (ring_mat2 (&0) (-- &1) (&(M * M)) (&0))
             (modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1)) gf)
                 (u / Cx(&M))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SLASH_APPLY; sl2_s; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2; int_of_num_th;
              int_neg_th; GSYM REAL_OF_NUM_MUL; CX_MUL; CX_NEG] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID;
              COMPLEX_DIV_1] THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(Cx(&M) * Cx(&M)) * u / Cx(&M) = Cx(&M) * u`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&M) * --Cx(&1) / (Cx(&M) * u) = --Cx(&1) / u`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(u = Cx(&0))` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `Cx(&0) IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_CX; REAL_LT_REFL];
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL] THEN
  SUBGOAL_THEN `~(Cx(&M) pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]);;

let SLASH_MUL_S_QCOEFF = prove
 (`!M k f Bv.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group
     ==> qcoefficient (&M)
         (modular_slash (&k) (ring_matrix_mul integer_ring Bv sl2_s) f) =
         \n. Cx(&M) pow k *
             qcoefficient (&1)
              (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&(M * M)) (&0))
               (modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1))
                (modular_slash (&k) Bv f))) n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z; MAT2_S_IN_SL2Z] THEN
  MP_TAC(ISPECL [`M:num`; `k:num`; `modular_slash (&k) Bv f`; `u:complex`]
    FRICKE_DILATION_SLASH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MP_TAC(ISPECL
   [`k:num`; `congruence_subgroup_1 (M * M)`;
    `modular_slash (&k) (ring_mat2 (&0) (-- &1) (&(M * M)) (&0):mat2)
        (modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1):mat2)
         (modular_slash (&k) Bv f))`; `1`]
   MODULAR_FORM_QEXPANSION_WIDTH) THEN
  REWRITE_TAC[LE_REFL; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN ANTS_TAC THENL
   [MATCH_MP_TAC GAMMA1_FRICKE_MODULAR_FORM THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MATCH_MP_TAC DILATED_SLASH_MODULAR_FORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `u / Cx(&M)`) THEN
  REWRITE_TAC[nome; COMPLEX_DIV_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX] THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]);;

let LEVEL_SQUARE_POW_IDENTITIES = prove
 (`(!M a x. Cx(&(M * M)) pow a * x =
            Cx(&M) pow a * (Cx(&M) pow a * x)) /\
   (!M b k x. Cx(&M) pow (2 * b) * Cx(&M) pow k * x =
              Cx(&M) pow k * (Cx(&(M * M)) pow b * x))`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_POW_MUL; MULT_2;
              COMPLEX_POW_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let SLASH_MUL_S_LEVEL_POW_INTEGRAL = prove
 (`!M k f Bv a.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group /\
     (!n. complex_algebraic_integer
           (Cx(&M) pow a * qcoefficient (&M) (modular_slash (&k) Bv f) n))
     ==> ?b. !n. complex_algebraic_integer
                  (Cx(&M) pow b *
                   qcoefficient (&M)
                       (modular_slash (&k)
                        (ring_matrix_mul integer_ring Bv sl2_s) f) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M * M:num`; `k:num`;
    `modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1):mat2)
        (modular_slash (&k) Bv f)`; `a:num`]
   EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_FRICKE_COEFF) THEN
  ASM_SIMP_TAC[DILATED_SLASH_MODULAR_FORM; DILATION_QCOEFF; MULT_EQ_0] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN
    REWRITE_TAC[CONJUNCT1 LEVEL_SQUARE_POW_IDENTITIES] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    ASM_SIMP_TAC[COMPLEX_ALGEBRAIC_INTEGER_POW;
                 COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN EXISTS_TAC `2 * b` THEN
  ASM_SIMP_TAC[SLASH_MUL_S_QCOEFF] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[CONJUNCT2 LEVEL_SQUARE_POW_IDENTITIES] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_SIMP_TAC[COMPLEX_ALGEBRAIC_INTEGER_POW;
               COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The slash of f by a matrix of SL2(Z) has an expansion of width M that is  *)
(* integral up to a power of M: the property, and its stability when the     *)
(* matrix is multiplied on the right by S, by T^j, or by -1.                 *)
(* ------------------------------------------------------------------------- *)

let slash_qexp_level_integral = new_definition
 `slash_qexp_level_integral M k (f:complex->complex) Bv <=>
    ?a. !n. complex_algebraic_integer
             (Cx(&M) pow a * qcoefficient (&M) (modular_slash (&k) Bv f) n)`;;

let SLASH_QEXP_LEVEL_INTEGRAL_S = prove
 (`!M k f Bv.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group /\
     slash_qexp_level_integral M k f Bv
     ==> slash_qexp_level_integral M k f
         (ring_matrix_mul integer_ring Bv sl2_s)`,
  REWRITE_TAC[slash_qexp_level_integral] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SLASH_MUL_S_LEVEL_POW_INTEGRAL THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[]);;

let SLASH_MUL_TPOW_QCOEFF = prove
 (`!M k f Bv j.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group
     ==> qcoefficient (&M)
         (modular_slash (&k)
          (ring_matrix_mul integer_ring Bv (ring_mat2 (&1) j (&0) (&1))) f) =
         \n. qcoefficient (&M) (modular_slash (&k) Bv f) n *
             cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int j) / Cx(&M)) pow n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z; MODULAR_GROUP_TRANSLATION] THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `f:complex->complex`; `Bv:mat2`]
    GAMMA1_SLASH_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`modular_slash (&k) Bv f`,`gf:complex->complex`) THEN GEN_TAC THEN
  DISCH_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_POW_ONE;
              COMPLEX_INV_1; COMPLEX_MUL_LID; COMPLEX_DIV_1] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(real_of_int j)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_MUL] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[nome; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let SLASH_QEXP_LEVEL_INTEGRAL_TPOW = prove
 (`!M k f Bv j.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group /\
     slash_qexp_level_integral M k f Bv
     ==> slash_qexp_level_integral M k f
         (ring_matrix_mul integer_ring Bv (ring_mat2 (&1) j (&0) (&1)))`,
  REWRITE_TAC[slash_qexp_level_integral] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `a:num` THEN ASM_SIMP_TAC[SLASH_MUL_TPOW_QCOEFF] THEN
  X_GEN_TAC `n:num` THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_POW THEN
  MP_TAC(SPECL [`M:num`; `real_of_int j`] CEXP_ROOT_OF_UNITY_ALGINT) THEN
  ASM_SIMP_TAC[INTEGER_REAL_OF_INT]);;

let SLASH_NEG_QCOEFF = prove
 (`!M k f Bv.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group
     ==> qcoefficient (&M) (modular_slash (&k) (mat2_neg Bv) f) =
         \n. (--Cx(&1)) pow k * qcoefficient (&M) (modular_slash (&k) Bv f) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash (&k) (mat2_neg Bv) f =
       \z. (--Cx(&1)) pow k * modular_slash (&k) Bv f z`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; SLASH_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC QCOEFF_CMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  MATCH_MP_TAC GAMMA1_SLASH_QEXPANSION THEN ASM_REWRITE_TAC[]);;

let SLASH_QEXP_LEVEL_INTEGRAL_NEG = prove
 (`!M k f Bv.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         Bv IN group_carrier modular_group /\
     slash_qexp_level_integral M k f Bv
     ==> slash_qexp_level_integral M k f (mat2_neg Bv)`,
  REWRITE_TAC[slash_qexp_level_integral] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `a:num` THEN ASM_SIMP_TAC[SLASH_NEG_QCOEFF] THEN
  X_GEN_TAC `n:num` THEN
  SUBST1_TAC(COMPLEX_RING
   `Cx(&M) pow a * (--Cx(&1)) pow k *
       qcoefficient (&M) (modular_slash (&k) Bv f) n =
    (--Cx(&1)) pow k *
        (Cx(&M) pow a * qcoefficient (&M) (modular_slash (&k) Bv f) n)`) THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_POW THEN
  MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_NEG THEN
  REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

let SLASH_QEXP_LEVEL_INTEGRAL_ID = prove
 (`!M k f p.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         is_integral_qexp f p
     ==> slash_qexp_level_integral M k f (ring_matrix_1 integer_ring)`,
  REWRITE_TAC[slash_qexp_level_integral; SLASH_ID] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `f:complex->complex`]
    MODULAR_FORM_GAMMA1_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`f:complex->complex`; `M:num`; `n:num`]
    QCOEFF_WIDTH_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
  UNDISCH_TAC `is_integral_qexp f p` THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* Induction over SL2(Z), generated by S and T: the property passes from a   *)
(* matrix Bv to Bv Av and to Bv Av^-1, for every Av of SL2(Z).               *)
(* ------------------------------------------------------------------------- *)

let SLASH_QEXP_LEVEL_INTEGRAL_SL2Z = prove
 (`!M k f.
     ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f
     ==> !Av. Av IN group_carrier modular_group
              ==> !Bv. Bv IN group_carrier modular_group /\
                  slash_qexp_level_integral M k f Bv
                       ==> slash_qexp_level_integral M k f
                            (ring_matrix_mul integer_ring Bv Av) /\
                           slash_qexp_level_integral M k f
                            (ring_matrix_mul integer_ring Bv (mat2_adj Av))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SL2Z_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `Bv:mat2` THEN STRIP_TAC THEN
    REWRITE_TAC[MAT2_ADJ_S; MAT2_NEG_MUL_RIGHT] THEN
    SUBGOAL_THEN `slash_qexp_level_integral M k f
        (ring_matrix_mul integer_ring Bv sl2_s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SLASH_QEXP_LEVEL_INTEGRAL_S THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SLASH_QEXP_LEVEL_INTEGRAL_NEG THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z];
    X_GEN_TAC `Bv:mat2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `mat2_adj sl2_t =
        (ring_mat2 (&1) (-- &1) (&0) (&1):mat2)` SUBST1_TAC THENL
     [REWRITE_TAC[sl2_t; mat2_adj; MAT2_EQ] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MAT2_TPOW_1] THEN CONJ_TAC THEN
    MATCH_MP_TAC SLASH_QEXP_LEVEL_INTEGRAL_TPOW THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`Av:mat2`; `Cv:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pa") (LABEL_TAC "pc")))) THEN
    X_GEN_TAC `Bv:mat2` THEN STRIP_TAC THEN
    REWRITE_TAC[MAT2_ADJ_MUL; INTEGER_MATRIX_MUL_ASSOC] THEN CONJ_TAC THENL
     [REMOVE_THEN "pa" (MP_TAC o SPEC `Bv:mat2`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "pc"
      (MP_TAC o SPEC `ring_matrix_mul integer_ring (Bv:mat2) (Av:mat2)`) THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z];
      REMOVE_THEN "pc" (MP_TAC o SPEC `Bv:mat2`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "pa"
      (MP_TAC o SPEC `ring_matrix_mul integer_ring (Bv:mat2) (mat2_adj Cv)`)
      THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z]];
    X_GEN_TAC `Av:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pa")) THEN
    X_GEN_TAC `Bv:mat2` THEN STRIP_TAC THEN REWRITE_TAC[MAT2_ADJ_ADJ] THEN
    REMOVE_THEN "pa" (MP_TAC o SPEC `Bv:mat2`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A form on Gamma_1(M) with integral q-expansion: the expansion of width M  *)
(* of its slash by any matrix of SL2(Z) is integral up to a power of M.      *)
(* ------------------------------------------------------------------------- *)

let EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_COEFF = prove
 (`!M w (f:complex->complex) (p:(1->num)->int) gm.
        ~(M = 0) /\ modular_form w (congruence_subgroup_1 M) f /\
            is_integral_qexp f p /\
        gm IN group_carrier modular_group
        ==> ?a. !n. complex_algebraic_integer
                     (Cx(&M) pow a *
                      qcoefficient (&M) (modular_slash (&w) gm f) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `w:num`; `f:complex->complex`]
    SLASH_QEXP_LEVEL_INTEGRAL_SL2Z) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `gm:mat2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
  REWRITE_TAC[MAT2_ID_IN_SL2Z; INTEGER_MATRIX_MUL_LID] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SLASH_QEXP_LEVEL_INTEGRAL_ID THEN
    EXISTS_TAC `p:(1->num)->int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[slash_qexp_level_integral]]);;

(* ------------------------------------------------------------------------- *)
(* If a quotient of two integers is an algebraic integer, the denominator    *)
(* divides the numerator.                                                    *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_OF_ALGEBRAIC_INTEGER_QUOTIENT = prove
 (`!m d. ~(d = &0) /\
         complex_algebraic_integer
          (Cx(real_of_int m) * inv(Cx(real_of_int d)))
         ==> d divides m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `Cx(real_of_int m) * inv(Cx(real_of_int d))`]
   INTEGRAL_ELEMENT_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING;
                  GSYM COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT] THEN
  SIMP_TAC[PRIME_SUBFIELD_CHAR_0; FIELD_COMPLEX_RING;
           RING_CHAR_COMPLEX_RING] THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_OF_INT; ring_div;
              COMPLEX_RING_CLAUSES; COMPLEX_RING_INV] THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`m:int`; `d:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `n:int` THEN
  REWRITE_TAC[int_eq; int_mul_th; GSYM CX_INJ; CX_MUL] THEN
  UNDISCH_TAC
   `Cx(real_of_int m) * inv(Cx(real_of_int d)) = Cx(real_of_int n)` THEN
  SUBGOAL_THEN `~(Cx(real_of_int d) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The slash by a matrix of Gamma_0(M): when an integer multiple D of it is  *)
(* a form f1 with integral q-expansion p1, the coefficients of width M of    *)
(* the slash at the multiples of M are the numbers p1 / D.                   *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_SLASH_QCOEFF_WIDTH = prove
 (`!M w (f:complex->complex) gm D f1 p1.
     ~(M = 0) /\ ~(D = &0) /\ modular_form w (congruence_subgroup_1 M) f1 /\
     is_integral_qexp f1 p1 /\
     (!z. z IN upper_halfplane
      ==> f1 z = Cx(real_of_int D) * modular_slash (&w) gm f z)
     ==> !n. qcoefficient (&M) (modular_slash (&w) gm f) (M * n) =
             inv(Cx(real_of_int D)) * Cx(real_of_int(p1 (\i:1. n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&M) (modular_slash (&w) gm f) =
    \n. inv(Cx(real_of_int D)) * qcoefficient (&M) f1 n`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `qcoefficient (&M)
       (\z. inv(Cx(real_of_int D)) * (f1:complex->complex) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `~(Cx(real_of_int D) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq];
        CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC QCOEFF_CMUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
      MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
      UNDISCH_TAC `~(M = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`w:num`; `M:num`; `f1:complex->complex`]
    MODULAR_FORM_GAMMA1_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f1:complex->complex`; `M:num`; `M * n:num`]
    QCOEFF_WIDTH_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(M:num) divides M * n`] THEN
  UNDISCH_TAC `is_integral_qexp f1 p1` THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The slash by a matrix of Gamma_0(M) of a form on Gamma_1(M) with integral *)
(* q-expansion: a power of M times it is again such a form. An integer       *)
(* multiple is one; the expansions at all cusps are integral up to a power   *)
(* of M; and a rational algebraic integer is an integer.                     *)
(* ------------------------------------------------------------------------- *)

let EXISTS_INTEGRAL_QEXP_LEVEL_POW_SMUL_SLASH_OF_MEM_GAMMA0 = prove
 (`!M w (f:complex->complex) (p:(1->num)->int) gm.
        ~(M = 0) /\ modular_form w (congruence_subgroup_1 M) f /\
            is_integral_qexp f p /\
        gm IN congruence_subgroup_0 M
        ==> ?a f1 (p1:(1->num)->int).
               modular_form w (congruence_subgroup_1 M) f1 /\
                   is_integral_qexp f1 p1 /\
               (!z. z IN upper_halfplane
                ==> f1 z = Cx(&M) pow a * modular_slash (&w) gm f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `w:num`; `f:complex->complex`; `p:(1->num)->int`;
                `gm:mat2`] GAMMA0_SLASH_INTEGRAL_QEXP_CMUL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`D:int`; `f1:complex->complex`; `p1:(1->num)->int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `w:num`; `f:complex->complex`; `p:(1->num)->int`;
                `gm:mat2`]
    EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "ai")) THEN
  SUBGOAL_THEN
   `!n. D divides (&M pow a * (p1:(1->num)->int) (\i. n))`
  (LABEL_TAC "dv") THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC INT_DIVIDES_OF_ALGEBRAIC_INTEGER_QUOTIENT THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ai" (MP_TAC o SPEC `M * n:num`) THEN
    MP_TAC(SPECL [`M:num`; `w:num`; `f:complex->complex`; `gm:mat2`;
                  `D:int`; `f1:complex->complex`; `p1:(1->num)->int`]
      GAMMA0_SLASH_QCOEFF_WIDTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th; CX_MUL; CX_POW] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`a:num`;
    `\z. (Cx(&M) pow a * inv(Cx(real_of_int D))) * (f1:complex->complex) z`;
    `\v:1->num. (&M pow a * (p1:(1->num)->int) v) div D`] THEN
  SUBGOAL_THEN `~(Cx(real_of_int D) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
       (\z. (Cx(&M) pow a * inv(Cx(real_of_int D))) *
            (f1:complex->complex) z) =
      \n. (Cx(&M) pow a * inv(Cx(real_of_int D))) * qcoefficient (&1) f1 n`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFF_CMUL THEN REWRITE_TAC[REAL_LT_01] THEN
      MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
      ASM_REWRITE_TAC[LE_REFL; CONGRUENCE_SUBGROUP_1_TRANSLATION];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
    REMOVE_THEN "dv" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN
    SUBGOAL_THEN
     `(&M pow a * (p1:(1->num)->int) (\i. n)) div D = q`
    SUBST1_TAC THENL [ASM_SIMP_TAC[INT_DIV_MUL]; ALL_TAC] THEN
    UNDISCH_TAC `is_integral_qexp f1 p1` THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    POP_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_MUL; CX_POW] THEN
    UNDISCH_TAC `~(Cx(real_of_int D) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(Cx(real_of_int D) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

the_interface := mg_qexp_cusps_saved_interface;;
type_invention_error := mg_qexp_cusps_saved_tie;;
