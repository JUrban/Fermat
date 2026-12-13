(* ========================================================================= *)
(* The q-parameter and Hecke matrices: the Hecke matrix [1 j; 0 p] and its   *)
(* action z |-> (z + j) / p, the q-expansions of f(l z) and of               *)
(* f((z + b) / l) for a function f with a q-expansion at width 1, and the    *)
(* SL2(Z) invariance of E4^3 / Delta, for the Hecke operators on modular     *)
(* forms.                                                                    *)
(* Part 2: the q-coefficients                                                *)
(* at width N from those at width 1 when sl2_t is in G, and an SL2(Z)        *)
(* invariant function with a q-expansion at width 1 is constant.             *)
(* Part 3: the Laurent                                                       *)
(* q-series of a product, and the level one Sturm bound at width M.          *)
(* Part 4: the q-coefficients of a finite product.                           *)
(* Part 5: a Laurent q-series is fixed by its sums                           *)
(* on the upper half plane, and a Laurent series with a pole of order        *)
(* <= n at q = 0 differs from a polynomial of degree <= n in j(q) by a       *)
(* series with no polar part.                                                *)
(*                                                                           *)
(* The theorems:                                                             *)
(*   HASSUM_QPARAM_HECKE_DIAG_MATRIX_SMUL                                    *)
(*   HASSUM_QPARAM_HECKE_MATRIX_SMUL                                         *)
(*   E4_CUBE_DIV_DISCRIMINANT_SMUL                                           *)
(*   QCOEFF_WIDTH_QEXPAND (coefficient form; the Laurent form is then        *)
(*     coefficientwise LAURENT_QEXPAND, FLT/modcurve_laurent.ml; strict      *)
(*     period 1 = sl2_t IN G)                                                *)
(*   QEXPANSION_SL2_INVARIANT_CONST                                          *)
(*   HASSUM_QPARAM_MUL_LAURENT                                               *)
(*   LAURENT_QPARAM_COEFF_UNIQUE                                             *)
(*   EXISTS_AEVAL_JQ_SUB_HOLOMORPHIC_AT_INFTY (over any field k)             *)
(*   LEVEL_ONE_STURM_WIDTH (weight k:num; the order bound as the             *)
(*     vanishing of the width-M q-coefficients n <= M * (k DIV 12))          *)
(*   QCOEFF_CPRODUCT_LAURENT (a power series is a Laurent series with        *)
(*     coefficients 0 below 0; the analyticity of the cusp function is a     *)
(*     q-expansion on the upper half plane), with the rider                  *)
(*     QCOEFF_CPRODUCT_VANISH                                                *)
(* New constant: hecke_matrix (no p = 0 branch; the statements use p <> 0).  *)
(* Conventions: the q-parameter at width h is nome h                         *)
(* (Multivariate/periodic_holomorphic.ml); its power m for m:int is nome h   *)
(* (Cx(real_of_int m) * z); Laurent series over C are the carrier of         *)
(* laurent_field complex_ring; sums over int are family_sums (:int)          *)
(* (unconditional sums, Multivariate/family_sums.ml); E4 = eisenstein_e 4;   *)
(* the discriminant is modular_discriminant.                                 *)
(*                                                                           *)
(* Proof note: HASSUM_QPARAM_HECKE_DIAG_MATRIX_SMUL rewrites with            *)
(* int_of_num_th and int_mul_th, not REAL_OF_INT_CLAUSES, which in this      *)
(* closure rewrites the wrong way (real &n becomes real_of_int(&n)).         *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 19 theorems of this file are kept.  *)

needs "FLT/mf_leancore.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;

(* ------------------------------------------------------------------------- *)
(* The Hecke matrix hecke_matrix p j = [1 j; 0 p] and its action z |-> (z +  *)
(* j) / p on the upper half plane.                                           *)
(* ------------------------------------------------------------------------- *)

let hecke_matrix = new_definition
 `(hecke_matrix:num->num->mat2) (p:num) (j:num) =
     ring_mat2 (&1) (&j) (&0) (&p)`;;

let MOEBIUS_HECKE_MATRIX = prove
 (`!(p:num) (j:num) (z:complex).
      fractional_linear (hecke_matrix p j) z = (z + Cx(&j)) / Cx(&p)`,
  REWRITE_TAC[hecke_matrix; FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]);;

let UHP_MOEBIUS_HECKE_MATRIX = prove
 (`!(p:num) (j:num) (z:complex).
      ~(p = 0) /\ z IN upper_halfplane
          ==> fractional_linear (hecke_matrix p j) z IN upper_halfplane`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[hecke_matrix; INTEGER_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[INT_MUL_LID; INT_MUL_RZERO; INT_SUB_RZERO; INT_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* q-expansions of f(l z) and of f((z + b) / l).                             *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_HECKE_DIAG_MATRIX_SMUL = prove
 (`!(l:num) A (f:complex->complex).
      ~(l = 0) /\ A IN ring_carrier(laurent_field complex_ring) /\
      (!z:complex.
         z IN upper_halfplane
         ==> ((\m:int. laurent_coeff complex_ring m A *
                       nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
              (:int))
      ==> !z:complex.
            z IN upper_halfplane
            ==> ((\m:int. laurent_coeff complex_ring m
                            (laurent_qexpand complex_ring (l * l) A) *
                          nome (&l) (Cx(real_of_int m) * z))
                 family_sums
                     (f(fractional_linear (ring_mat2 (&l) (&0) (&0) (&1)) z)))
                         (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear
                (ring_mat2 (&l) (&0) (&0) (&1):mat2) z`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_COMPLEX_RING; MULT_EQ_0;
               COMPLEX_RING_CLAUSES] THEN
  W(fun (asl,w) ->
      let gu = rand w in
      let gg = rand(rator(rator gu)) and ll = rand(rator gu) in
      MP_TAC(ISPECL [`\k:int. &((l:num) * l) * k`; `(:int)`; gg; ll]
                    FAMILY_SUMS_REINDEX) THEN
      MP_TAC(ISPECL [`(:int)`; `IMAGE (\k:int. &((l:num) * l) * k) (:int)`;
                     gg; ll] FAMILY_SUMS_SUPERSET)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN
    X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[int_divides; COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV; INT_EQ_MUL_LCANCEL] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; o_THM] THEN X_GEN_TAC `k:int` THEN
  SUBGOAL_THEN `(&((l:num) * l):int) divides &(l * l) * (k:int) /\
                (&(l * l) * k) div &(l * l) = k`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN MESON_TAC[];
      MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
      REWRITE_TAC[INT_ADD_RID; INT_LE_REFL; INT_ABS_NUM; INT_OF_NUM_LT] THEN
      ASM_SIMP_TAC[LT_NZ; MULT_EQ_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[nome; COMPLEX_DIV_1; int_mul_th; int_of_num_th;
              GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `~(Cx(&(l:num)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SPEC_TAC(`ii`,`i:complex`) THEN SPEC_TAC(`Cx pi`,`q:complex`) THEN
  SPEC_TAC(`Cx(real_of_int k)`,`r:complex`) THEN
  SPEC_TAC(`Cx(&(l:num))`,`c:complex`) THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let HASSUM_QPARAM_HECKE_MATRIX_SMUL = prove
 (`!(l:num) (b:num) A (f:complex->complex).
      ~(l = 0) /\
      (!z:complex.
         z IN upper_halfplane
         ==> ((\m:int. laurent_coeff complex_ring m A *
                       nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
              (:int))
      ==> !z:complex.
            z IN upper_halfplane
            ==> ((\m:int. (cexp(Cx(&2) * Cx pi * ii * Cx(&b) *
                                Cx(real_of_int m) / Cx(&l)) *
                           laurent_coeff complex_ring m A) *
                          nome (&l) (Cx(real_of_int m) * z))
                 family_sums (f(fractional_linear (hecke_matrix l b) z)))
                     (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear (hecke_matrix l b) z`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[UHP_MOEBIUS_HECKE_MATRIX]; ALL_TAC] THEN
  REWRITE_TAC[MOEBIUS_HECKE_MATRIX] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; nome; COMPLEX_DIV_1] THEN X_GEN_TAC `m:int` THEN
  MATCH_MP_TAC(prove
   (`!c x y w:complex. x = y + w ==> c * cexp x = (cexp y * c) * cexp w`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CEXP_ADD; COMPLEX_MUL_AC])) THEN
  SUBGOAL_THEN `~(Cx(&(l:num)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let HASSUM_QPARAM_MUL_LAURENT = prove
 (`!h A B (f:complex->complex) g.
        &0 < h /\
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m A *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m B *
                           nome h (Cx(real_of_int m) * z)) family_sums (g z))
                  (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\m:int. laurent_coeff complex_ring m
                                (ring_mul (laurent_field complex_ring) A B) *
                              nome h (Cx(real_of_int m) * z))
                     family_sums (f z * g z)) (:int)`,
  let qnome_add = prove
   (`!h z (m:int) n.
          nome h (Cx(real_of_int(m + &n)) * z) =
          nome h (Cx(real_of_int m) * z) * nome h z pow n`,
    REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD; int_add_th; int_of_num_th;
                CX_ADD] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN
    CONV_TAC COMPLEX_RING) in
  let qnome_pow = prove
   (`!h z n. nome h (Cx(&n) * z) = nome h z pow n`,
    REWRITE_TAC[nome; GSYM CEXP_N] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING) in
  let lshift = prove
   (`!h z (c:int->complex) n l.
          (!j. j < --(&n) ==> c j = Cx(&0)) /\
          ((\m. c m * nome h (Cx(real_of_int m) * z)) family_sums l) (:int)
          ==> ((\i. c(&i - &n) * nome h z pow i) sums (nome h z pow n * l))
              (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FROM_0] THEN
    MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\i:num. nome h z pow n *
                        (c(&i - &n:int) *
                         nome h (Cx(real_of_int(&i - &n)) * z))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `z:complex`; `&i - &n:int`; `n:num`]
                    qnome_add) THEN
      REWRITE_TAC[INT_SUB_ADD; int_of_num_th; qnome_pow] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL] THEN
    MP_TAC(ISPECL [`(:int)`; `IMAGE (\i:num. &i - &n:int) (:num)`;
                   `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                   `l:complex`] FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN X_GEN_TAC `m:int` THEN
      ASM_CASES_TAC `m < --(&n:int)` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `num_of_int(m + &n)`) THEN
      SUBGOAL_THEN `&(num_of_int(m + &n)) = m + &n` (fun th -> REWRITE_TAC[th])
      THENL [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
             REWRITE_TAC[INT_ARITH `(m + n) - n:int = m`]];
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`\i:num. &i - &n:int`; `(:num)`;
                   `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                   `l:complex`] FAMILY_SUMS_REINDEX) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNIV; INT_ARITH `x - n:int = y - n <=> x = y`;
                  INT_OF_NUM_EQ];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]) in
  let lunshift = prove
   (`!h (c:int->complex) n g.
          &0 < h /\
          (!j. j < --(&n) ==> c j = Cx(&0)) /\
          (!z. z IN upper_halfplane
               ==> ((\i. c(&i - &n) * nome h z pow i) sums
                    (nome h z pow n * g z)) (from 0))
          ==> !z. z IN upper_halfplane
                  ==> ((\m. c m * nome h (Cx(real_of_int m) * z))
                       family_sums (g z)) (:int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(nome h z pow n = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(:int)`; `IMAGE (\i:num. &i - &n:int) (:num)`;
                   `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                   `(g:complex->complex) z`] FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN X_GEN_TAC `m:int` THEN
      ASM_CASES_TAC `m < --(&n:int)` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `num_of_int(m + &n)`) THEN
      SUBGOAL_THEN `&(num_of_int(m + &n)) = m + &n` (fun th -> REWRITE_TAC[th])
      THENL [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
             REWRITE_TAC[INT_ARITH `(m + n) - n:int = m`]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\i:num. &i - &n:int`; `(:num)`;
                   `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                   `(g:complex->complex) z`] FAMILY_SUMS_REINDEX) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNIV; INT_ARITH `x - n:int = y - n <=> x = y`;
                  INT_OF_NUM_EQ];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
    SUBGOAL_THEN
     `((\i. c(&i - &n:int) * nome h z pow i)
       family_sums (nome h z pow n * g z)) (:num)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `\z. nome h z pow n * (g:complex->complex) z`;
                     `\i. (c:int->complex)(&i - &n)`; `z:complex`]
                    QEXPANSION_ABSCONV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `family_summable (:num)
          (\i. c(&i - &n:int) * nome h z pow i)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
        EXISTS_TAC `\i. norm(c(&i - &n:int) * nome h z pow i)` THEN
        ASM_REWRITE_TAC[REAL_SUMMABLE; o_DEF; GSYM FROM_0; REAL_LE_REFL];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC SERIES_UNIQUE THEN
      EXISTS_TAC `\i. c(&i - &n:int) * nome h z pow i` THEN
      EXISTS_TAC `from 0` THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[FROM_0] THEN
      MATCH_MP_TAC FAMILY_SUMS_SERIES THEN ASM_SIMP_TAC[USUMS_USUM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(nome h z pow n)` o
               MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`h:real`; `z:complex`; `&i - &n:int`; `n:num`]
                    qnome_add) THEN
      REWRITE_TAC[INT_SUB_ADD; int_of_num_th; qnome_pow] THEN
      UNDISCH_TAC `~(nome h z pow n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      UNDISCH_TAC `~(nome h z pow n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]) in
  let lmulcoeff = prove
   (`!A B n.
          A IN ring_carrier(laurent_field complex_ring) /\
          B IN ring_carrier(laurent_field complex_ring) /\
          (!j. j < --(&n) ==> laurent_coeff complex_ring j A = Cx(&0)) /\
          (!j. j < --(&n) ==> laurent_coeff complex_ring j B = Cx(&0))
          ==> (!m. m < --(&2 * &n)
                   ==> laurent_coeff complex_ring m
                         (ring_mul (laurent_field complex_ring) A B) =
                       Cx(&0)) /\
              (!i. laurent_coeff complex_ring (&i - &2 * &n)
                     (ring_mul (laurent_field complex_ring) A B) =
                   vsum(0..i)
                    (\j. laurent_coeff complex_ring (&j - &n) A *
                         laurent_coeff complex_ring (&(i - j) - &n) B))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `A:(((1->num)->real^2)#((1->num)->real^2)->bool)`;
                   `B:(((1->num)->real^2)#((1->num)->real^2)->bool)`; `n:num`]
                  LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_INT_SEG] THEN DISCH_THEN(K ALL_TAC) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{j:int | --(&n) <= j /\ j <= m + &n} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        GEN_TAC THEN ASM_INT_ARITH_TAC;
        REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]];
      X_GEN_TAC `i:num`] THEN
    SUBGOAL_THEN `{j:int | --(&n) <= j /\ j <= (&i - &2 * &n) + &n} =
                  IMAGE (\j. &j - &n) (0..i)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
      X_GEN_TAC `j:int` THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `num_of_int(j + &n)` THEN
        SUBGOAL_THEN `&(num_of_int(j + &n)) = j + &n` ASSUME_TAC THENL
         [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
          ASM_REWRITE_TAC[LE_0; GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC];
        STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_binary "<=" o concl))) THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
        INT_ARITH_TAC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; INT_ARITH `x - n:int = y - n <=> x = y`;
                  INT_OF_NUM_EQ] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. (!j. j < --(&n) ==> laurent_coeff complex_ring j A = Cx(&0)) /\
        (!j. j < --(&n) ==> laurent_coeff complex_ring j B = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`;
                   `A:(((1->num)->real^2)#((1->num)->real^2)->bool)`]
                  LAURENT_COEFF_BOUNDED) THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `B:(((1->num)->real^2)#((1->num)->real^2)->bool)`]
                  LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
    EXISTS_TAC `num_of_int(abs b1 + abs b2)` THEN
    SUBGOAL_THEN `&(num_of_int(abs b1 + abs b2)):int = abs b1 + abs b2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:(((1->num)->real^2)#((1->num)->real^2)->bool)`;
                 `B:(((1->num)->real^2)#((1->num)->real^2)->bool)`; `n:num`]
                lmulcoeff) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`;
    `\m. laurent_coeff complex_ring m
           (ring_mul (laurent_field complex_ring)
              (A:(((1->num)->real^2)#((1->num)->real^2)->bool)) B)`;
    `2 * n`; `\z. (f:complex->complex) z * (g:complex->complex) z`]
   lunshift) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. nome h z pow n * (f:complex->complex) z`;
    `\z. nome h z pow n * (g:complex->complex) z`;
    `\i. laurent_coeff complex_ring (&i - &n)
           (A:(((1->num)->real^2)#((1->num)->real^2)->bool))`;
    `\i. laurent_coeff complex_ring (&i - &n)
           (B:(((1->num)->real^2)#((1->num)->real^2)->bool))`]
   QEXPANSION_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `w:complex`;
                     `\j. laurent_coeff complex_ring j
                     (A:(((1->num)->real^2)#((1->num)->real^2)->bool))`;
                     `n:num`; `(f:complex->complex) w`] lshift);
      MP_TAC(ISPECL [`h:real`; `w:complex`;
                     `\j. laurent_coeff complex_ring j
                     (B:(((1->num)->real^2)#((1->num)->real^2)->bool))`;
                     `n:num`; `(g:complex->complex) w`] lshift)] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MULT_2; COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING]);;

let LAURENT_QPARAM_COEFF_UNIQUE =
  let qnome_add = prove
   (`!h z (m:int) n.
          nome h (Cx(real_of_int(m + &n)) * z) =
          nome h (Cx(real_of_int m) * z) * nome h z pow n`,
    REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD; int_add_th; int_of_num_th;
                CX_ADD] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN
    CONV_TAC COMPLEX_RING) in
  let qnome_pow = prove
   (`!h z n. nome h (Cx(&n) * z) = nome h z pow n`,
    REWRITE_TAC[nome; GSYM CEXP_N] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING) in
  let lshift = prove
   (`!h z (c:int->complex) n l.
          (!j. j < --(&n) ==> c j = Cx(&0)) /\
          ((\m. c m * nome h (Cx(real_of_int m) * z)) family_sums l) (:int)
          ==> ((\i. c(&i - &n) * nome h z pow i) sums (nome h z pow n * l))
              (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FROM_0] THEN
    MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\i:num. nome h z pow n *
                        (c(&i - &n:int) *
                         nome h (Cx(real_of_int(&i - &n)) * z))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `z:complex`; `&i - &n:int`; `n:num`]
                    qnome_add) THEN
      REWRITE_TAC[INT_SUB_ADD; int_of_num_th; qnome_pow] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL] THEN
    MP_TAC(ISPECL [`(:int)`; `IMAGE (\i:num. &i - &n:int) (:num)`;
                   `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                   `l:complex`] FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN X_GEN_TAC `m:int` THEN
      ASM_CASES_TAC `m < --(&n:int)` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `num_of_int(m + &n)`) THEN
      SUBGOAL_THEN `&(num_of_int(m + &n)) = m + &n` (fun th -> REWRITE_TAC[th])
      THENL [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
             REWRITE_TAC[INT_ARITH `(m + n) - n:int = m`]];
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`\i:num. &i - &n:int`; `(:num)`;
                   `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                   `l:complex`] FAMILY_SUMS_REINDEX) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNIV; INT_ARITH `x - n:int = y - n <=> x = y`;
                  INT_OF_NUM_EQ];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]) in
  prove
   (`!h A B (f:complex->complex).
        &0 < h /\
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m A *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m B *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int))
        ==> A = B`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?n:num. (!j. j < --(&n) ==> laurent_coeff complex_ring j A = Cx(&0)) /\
              (!j. j < --(&n) ==> laurent_coeff complex_ring j B = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `complex_ring` LAURENT_COEFF_BOUNDED) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN(fun th ->
        MP_TAC(MATCH_MP th
          (ASSUME `A IN ring_carrier(laurent_field complex_ring)`)) THEN
        MP_TAC(MATCH_MP th
          (ASSUME `B IN ring_carrier(laurent_field complex_ring)`))) THEN
      DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
      DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
      EXISTS_TAC `num_of_int(abs a + abs b)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0:int <= abs a + abs b`] THEN
      CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    MP_TAC(ISPECL
     [`h:real`; `\z. nome h z pow n * (f:complex->complex) z`;
      `\i:num. laurent_coeff complex_ring (&i - &n) A`;
      `\i:num. laurent_coeff complex_ring (&i - &n) B`] QEXPANSION_UNIQUE) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
       [MP_TAC(ISPECL [`h:real`; `z:complex`;
                       `\j. laurent_coeff complex_ring j A`; `n:num`;
                       `(f:complex->complex) z`] lshift);
        MP_TAC(ISPECL [`h:real`; `z:complex`;
                       `\j. laurent_coeff complex_ring j B`; `n:num`;
                       `(f:complex->complex) z`] lshift)] THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    DISCH_TAC THEN X_GEN_TAC `i:int` THEN
    ASM_CASES_TAC `i < --(&n:int)` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(i + &n)`) THEN
    SUBGOAL_THEN `&(num_of_int(i + &n)) = i + &n` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[INT_ARITH `(i + n) - n:int = i`]]);;

(* Over any field k.                                                         *)
let EXISTS_AEVAL_JQ_SUB_HOLOMORPHIC_AT_INFTY =
  let jq_step = prove
   (`!(k:A ring) n f.
          field k /\
          f IN ring_carrier(laurent_field k) /\
          (!i:int. i < --(&(SUC n)) ==> laurent_coeff k i f = ring_0 k)
          ==> !i:int. i < --(&n)
                      ==> laurent_coeff k i
                            (ring_sub (laurent_field k) f
                               (ring_mul (laurent_field k)
                                  (laurent_const k
                                     (laurent_coeff k (--(&(SUC n))) f))
                                  (ring_pow (laurent_field k) (modular_jq k)
                                     (SUC n)))) =
                          ring_0 k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
     (SPEC `i:int` INT_IMAGE) THENL
     [ASM_MESON_TAC[INT_ARITH `!m n. ~((&m:int) < --(&n))`]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_LT_NEG2; INT_OF_NUM_LT]) THEN
    SUBGOAL_THEN `laurent_coeff (k:A ring) (--(&(SUC n))) f IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k)
        (laurent_const (k:A ring) (laurent_coeff k (--(&(SUC n))) f))
        (ring_pow (laurent_field k) (modular_jq k) (SUC n)) IN
      ring_carrier(laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_sub; LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG] THEN
    ASM_SIMP_TAC[MC_JQ_TERM_COEFF; LE_SUC_LT] THEN
    ASM_CASES_TAC `SUC n = m` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_ADD_RNEG; LAURENT_COEFF_IN_CARRIER];
      SUBGOAL_THEN `laurent_coeff (k:A ring) (--(&m)) f = ring_0 k`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
        SIMP_TAC[RING_NEG_0; RING_ADD_LZERO; RING_0]]]) in
  prove
   (`!(k:A ring) n f.
        field k /\
        f IN ring_carrier(laurent_field k) /\
        (!i:int. i < --(&n) ==> laurent_coeff k i f = ring_0 k)
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                poly_deg k p <= n /\
                !i:int. i < &0
                        ==> laurent_coeff k i
                              (ring_sub (laurent_field k) f
                                 (poly_extend (k,laurent_field k)
                                    (laurent_const k) (\v. modular_jq k) p)) =
                            ring_0 k`,
    GEN_TAC THEN ASM_CASES_TAC `field(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (poly_ring (k:A ring) (:1),laurent_field k)
                    (poly_extend (k,laurent_field k) (laurent_const k) (\v:1.
                        modular_jq k))` (LABEL_TAC "hE") THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[IN_UNIV];
      ALL_TAC] THEN
    INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_0(poly_ring (k:A ring) (:1))` THEN
    USE_THEN "hE" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0; LE_REFL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_NEG_0]) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(laurent_coeff (k:A ring) (--(&(SUC n))) f) IN ring_carrier k`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mul (laurent_field (k:A ring)) (laurent_const k
        (laurent_coeff (k:A ring) (--(&(SUC n))) f))
         (ring_pow (laurent_field k) (modular_jq k) (SUC n))) IN
             ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ring_sub (laurent_field (k:A ring)) f
        (ring_mul (laurent_field (k:A ring)) (laurent_const k (laurent_coeff
            (k:A ring) (--(&(SUC n))) f))
         (ring_pow (laurent_field k) (modular_jq k) (SUC n))))`) THEN ANTS_TAC
             THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUB];
        MATCH_MP_TAC jq_step THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_const (k:A ring) (laurent_coeff (k:A ring) (--(&(SUC n)))
        f) IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow (poly_ring (k:A ring) (:1)) (poly_var k one) (SUC n)
                  IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mul (poly_ring (k:A ring) (:1)) (poly_const k
        (laurent_coeff (k:A ring) (--(&(SUC n))) f))
         (ring_pow (poly_ring k (:1)) (poly_var k one) (SUC n))) IN
             ring_carrier(poly_ring k (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    EXISTS_TAC `ring_add (poly_ring (k:A ring) (:1)) q (ring_mul (poly_ring (k:A
        ring) (:1)) (poly_const k (laurent_coeff (k:A ring) (--(&(SUC n))) f))
         (ring_pow (poly_ring k (:1)) (poly_var k one) (SUC n)))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD];
      RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; GSYM POLY_POW_ALT;
                                 IN_ELIM_THM]) THEN
      REWRITE_TAC[POLY_RING_CLAUSES; GSYM POLY_POW_ALT] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD_LE o lhand o snd) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `(laurent_coeff (k:A ring) (--(&(SUC n))) f)`;
          `one`; `SUC n`]
        POLY_DEG_CONST_VARPOW_LE) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
      ASM_ARITH_TAC;
      USE_THEN "hE" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
        MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th])
            THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR] THEN
      SUBGOAL_THEN `(poly_extend (k,laurent_field k) (laurent_const k) (\v:1.
          modular_jq k)) q IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC
      THENL
       [USE_THEN "hE" (MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
                                             FORALL_IN_IMAGE]) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_sub r x (ring_add r y z) = ring_sub r (ring_sub r x z) (y:B)`]]]);;

(* Power series are Laurent series with coefficients 0 below 0.              *)
let QCOEFF_CPRODUCT_LAURENT = prove
 (`!h (f:A->complex->complex) s.
        &0 < h /\ FINITE s /\
        (!i. i IN s
             ==> ?a. !z. z IN upper_halfplane
                         ==> ((\n. a n * nome h z pow n) sums f i z)
                             (from 0))
        ==> laurent_of complex_ring
              (\m. if &0 <= m
                   then qcoefficient h (\z. cproduct s (\i. f i z))
                       (num_of_int m)
                   else Cx(&0)) =
            ring_product (laurent_field complex_ring) s
              (\i. laurent_of complex_ring
                     (\m. if &0 <= m then qcoefficient h (f i) (num_of_int m)
                          else Cx(&0)))`,
  let lof = prove
   (`!c:num->complex.
          laurent_of complex_ring
            (\m. if &0 <= m then c(num_of_int m) else Cx(&0))
          IN ring_carrier(laurent_field complex_ring) /\
          !i. laurent_coeff complex_ring i
                (laurent_of complex_ring
                  (\m. if &0 <= m then c(num_of_int m) else Cx(&0))) =
              if &0 <= i then c(num_of_int i) else Cx(&0)`,
    GEN_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `\m. if &0 <= m then (c:num->complex)(num_of_int m)
                        else Cx(&0)`;
                   `&0:int`] LAURENT_OF) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[GSYM INT_NOT_LT]) in
  let lbin = prove
   (`!a b:num->complex.
          laurent_of complex_ring
            (\m. if &0 <= m
                 then vsum(0..num_of_int m) (\i. a i * b(num_of_int m - i))
                 else Cx(&0)) =
          ring_mul (laurent_field complex_ring)
            (laurent_of complex_ring
               (\m. if &0 <= m then a(num_of_int m) else Cx(&0)))
            (laurent_of complex_ring
               (\m. if &0 <= m then b(num_of_int m) else Cx(&0)))`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `\n. vsum(0..n) (\i. (a:num->complex) i * b(n - i))`
                 lof) THEN
    MP_TAC(ISPEC `b:num->complex` lof) THEN
    MP_TAC(ISPEC `a:num->complex` lof) THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_MUL] THEN X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `laurent_of complex_ring
         (\m. if &0 <= m then (a:num->complex)(num_of_int m) else Cx(&0))`;
      `laurent_of complex_ring
         (\m. if &0 <= m then (b:num->complex)(num_of_int m) else Cx(&0))`;
      `0`; `i:int`] LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; INT_NEG_0;
                    INT_ADD_RID] THEN
    ANTS_TAC THENL [SIMP_TAC[GSYM INT_NOT_LT]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_INT_SEG] THEN
    ASM_CASES_TAC `&0:int <= i` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      SUBGOAL_THEN `{j:int | &0 <= j /\ j <= i} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        ASM_INT_ARITH_TAC;
        REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]]] THEN
    SUBGOAL_THEN `?n. i:int = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [EXISTS_TAC `num_of_int i` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      REWRITE_TAC[NUM_OF_INT_OF_NUM]] THEN
    SUBGOAL_THEN `{j:int | &0 <= j /\ j <= &n} = IMAGE (\k. &k) (0..n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:int` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `num_of_int j` THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LE];
        STRIP_TAC THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LE]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; INT_OF_NUM_EQ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[o_DEF; INT_POS; NUM_OF_INT_OF_NUM; INT_OF_NUM_SUB]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> (!i. i IN s
                 ==> ?a. !z. z IN upper_halfplane
                             ==> ((\n. a n * nome h z pow n) sums
                                  (f:A->complex->complex) i z) (from 0))
        ==> (?b. !z. z IN upper_halfplane
                     ==> ((\n. b n * nome h z pow n) sums
                          cproduct s (\i. f i z)) (from 0)) /\
            laurent_of complex_ring
              (\m. if &0 <= m
                   then qcoefficient h (\z. cproduct s (\i. f i z))
                       (num_of_int m)
                   else Cx(&0)) =
            ring_product (laurent_field complex_ring) s
              (\i. laurent_of complex_ring
                     (\m. if &0 <= m then qcoefficient h (f i) (num_of_int m)
                          else Cx(&0)))`
   (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th) THEN
              ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; RING_PRODUCT_CLAUSES] THEN CONJ_TAC THENL
     [EXISTS_TAC `\n. if n = 0 then Cx(&1) else Cx(&0)` THEN BETA_TAC THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\n. (if n = 0 then Cx(&1) else Cx(&0)) *
                          nome h z pow n`;
                     `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
      SUBGOAL_THEN `{0} INTER from 0 = {0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; complex_pow;
                  COMPLEX_MUL_RID] THEN
      ANTS_TAC THENL
       [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; REWRITE_TAC[]];
      MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; lof; RING_1] THEN
      SIMP_TAC[GSYM LAURENT_CONST_1; FIELD_COMPLEX_RING; LAURENT_CONST;
               COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      ASM_SIMP_TAC[QCOEFF_CONST] THEN X_GEN_TAC `i:int` THEN
      ASM_CASES_TAC `i:int = &0` THEN
      ASM_REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_OF_NUM_OF_INT]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `t:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "hx") THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num->complex`)
                             (LABEL_TAC "eq")) THEN
  REMOVE_THEN "hx" (MP_TAC o SPEC `x:A`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; RING_PRODUCT_CLAUSES; lof] THEN
  MP_TAC(ISPECL [`h:real`; `(f:A->complex->complex) x`;
                 `\z. cproduct t (\i. (f:A->complex->complex) i z)`;
                 `a:num->complex`; `b:num->complex`] QCOEFF_MUL) THEN
  MP_TAC(ISPECL [`h:real`; `(f:A->complex->complex) x`;
                 `\z. cproduct t (\i. (f:A->complex->complex) i z)`;
                 `a:num->complex`; `b:num->complex`] QEXPANSION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [EXISTS_TAC `\n. vsum(0..n) (\i. (a:num->complex) i * b(n - i))` THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `qcoefficient h ((f:A->complex->complex) x) = a /\
    qcoefficient h (\z. cproduct t (\i. (f:A->complex->complex) i z)) = b`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[];
    BETA_TAC THEN REWRITE_TAC[lbin]]);;

(* ------------------------------------------------------------------------- *)
(* q-coefficients at width N from those at width 1 when sl2_t is in G,       *)
(* and SL2(Z) invariant functions with a q-expansion at width 1 are          *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_WIDTH_QEXPAND = prove
 (`!k G f (N:num) (m:num).
        modular_form k G f /\ sl2_t IN G /\ ~(N = 0)
        ==> qcoefficient (&N) f m =
            if N divides m then qcoefficient (&1) f (m DIV N) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULAR_FORM]) THEN
  MP_TAC(ISPECL [`&1:real`; `f:complex->complex`] QEXPANSION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
      REWRITE_TAC[SLASH_T] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `bounded_at_infinity
           (modular_slash (&(k:num)) (ring_matrix_1 integer_ring)
            (f:complex->complex))`
       MP_TAC THENL [ASM_SIMP_TAC[MAT2_ID_IN_SL2Z]; REWRITE_TAC[SLASH_ID]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
  SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = (a:num->complex)`
   SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&N) (f:complex->complex) =
    (\j. if (N:num) divides j then (a:num->complex)(j DIV N) else Cx(&0))`
   SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  MATCH_MP_TAC QCOEFF_UNIQUE THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP QNOME_1_POW th]) THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n * (nome (&N) z pow N) pow n`;
                 `(f:complex->complex) z`; `N:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_POW_POW] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
  SIMP_TAC[MULT_SYM]);;

(* LIQ_CSUBFIELD: closure facts of a subfield K of the complex field (0, 1,
   +, --, -, *, inv and vsum over 1..n); a helper of the two linear
   independence lemmas below. *)
let LIQ_CSUBFIELD = prove
 (`!K. K subfield_of complex_ring
       ==> Cx(&0) IN K /\ Cx(&1) IN K /\
           (!x y. x IN K /\ y IN K ==> x + y IN K) /\
           (!x. x IN K ==> --x IN K) /\
           (!x y. x IN K /\ y IN K ==> x - y IN K) /\
           (!x y. x IN K /\ y IN K ==> x * y IN K) /\
           (!x. x IN K /\ ~(x = Cx(&0)) ==> inv x IN K) /\
           (!n f. (!i. i IN 1..n ==> f i IN K) ==> vsum (1..n) f IN K)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_0) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_1) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_ADD) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_NEG) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBRING_MUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`] IN_SUBFIELD_LINV) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[complex_sub] THEN NO_TAC) THENL
   [X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv complex_ring x IN K /\ x * ring_inv complex_ring x = Cx(&1)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `inv x = ring_inv complex_ring x` SUBST1_TAC THENL
     [ASM_MESON_TAC[COMPLEX_FIELD
       `!x y. ~(x = Cx(&0)) /\ x * y = Cx(&1) ==> inv x = y`];
      ASM_REWRITE_TAC[]];
    INDUCT_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `~(1 = 0)`; COMPLEX_VEC_0]
       THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:num->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
      SUBGOAL_THEN `vsum (1..n) (f:num->complex) IN K` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
        ASM_MESON_TAC[IN_NUMSEG; ARITH_RULE `i <= n ==> i <= SUC n`];
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:num->complex) (SUC n) IN K` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
        ASM_SIMP_TAC[]]]]);;

let QEXPANSION_SL2_INVARIANT_CONST = prove
 (`!f c (m:num).
        (!z. z IN upper_halfplane
         ==> ((\n. c n * nome (&1) z pow n) sums f z) (from 0)) /\
        (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
         ==> f(fractional_linear A z) = f z) /\
        ~(m = 0)
        ==> c m = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_form 0 (group_carrier modular_group)
      (f:complex->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_LEVEL_ONE; SLASH_APPLY; complex_pow;
                COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXPANSION_HOLOMORPHIC; MATCH_MP_TAC QEXPANSION_BOUNDED] THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c0:complex` o
    MATCH_MP LEVEL_ONE_WEIGHT_ZERO_CONST) THEN
  SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = (c:num->complex)`
   MP_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (f:complex->complex) =
       qcoefficient (&1) (\z:complex. (c0:complex))`
   SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E4^3 / Delta is invariant under SL2(Z).                                   *)
(* ------------------------------------------------------------------------- *)

let E4_CUBE_DIV_DISCRIMINANT_SMUL = prove
 (`!(A:mat2) (z:complex).
      A IN group_carrier modular_group /\ z IN upper_halfplane
      ==> eisenstein_e 4 (fractional_linear A z) pow 3 /
          modular_discriminant (fractional_linear A z) =
          eisenstein_e 4 z pow 3 / modular_discriminant z`,
  REWRITE_TAC[GSYM klein_j] THEN MATCH_ACCEPT_TAC KLEIN_J_FRACTIONAL_LINEAR);;
