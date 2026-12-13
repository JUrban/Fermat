(* ========================================================================= *)
(* The level one Hauptmodul package: a level one modular function h with a   *)
(* pole of order at most m at the cusp (h holomorphic on the upper half      *)
(* plane, SL2(Z) invariant, h * Delta^m bounded at infinity) is a polynomial *)
(* of degree <= m in j = E4^3 / Delta, with coefficients in a subfield K of  *)
(* the complex field when the q-coefficients of h * Delta^m at a width N are *)
(* in K; j maps the upper half plane onto the complex plane; and the         *)
(* coefficients c i (i <= m) of the sum of c i * E4^(3 i) * Delta^(m - i)    *)
(* lie in K (are rational) when all its q-coefficients do                    *)
(* (LEVELONE_HAUPTMODUL_PACKAGE).                                            *)
(*                                                                           *)
(* LEVELONE_HAUPTMODUL_PACKAGE (five conjuncts): a polynomial P of degree <= *)
(* m is a coefficient function c summed over 0..m; the coefficient           *)
(* conclusions are for i <= m; part 2 omits the N-periodicity of h *         *)
(* Delta^m, which follows from the invariance.                               *)
(*                                                                           *)
(* The helpers are local lets of the package theorem. LHP_CSUBFIELD is a     *)
(* local copy of LIQ_CSUBFIELD (FLT/modcurve_qparam.ml).                     *)
(* ========================================================================= *)

needs "FLT/modcurve_qparam.ml";;
needs "FLT/mf_jpoly.ml";;

let LEVELONE_HAUPTMODUL_PACKAGE =
  let LHP_CSUBFIELD = prove
   (`!K. K subfield_of complex_ring
         ==> Cx(&0) IN K /\ Cx(&1) IN K /\
             (!x y. x IN K /\ y IN K ==> x + y IN K) /\
             (!x. x IN K ==> --x IN K) /\
             (!x y. x IN K /\ y IN K ==> x - y IN K) /\
             (!x y. x IN K /\ y IN K ==> x * y IN K) /\
             (!x. x IN K /\ ~(x = Cx(&0)) ==> inv x IN K) /\
             (!n f. (!i. i IN 1..n ==> f i IN K) ==> vsum (1..n) f IN K)`,
    (* FLT/modcurve_qparam.ml *)
    ACCEPT_TAC LIQ_CSUBFIELD) in
  let LHP_INT_IN_K = prove
   (`!K x. K subfield_of complex_ring /\ integer x ==> Cx x IN K`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LHP_CSUBFIELD)
      MP_TAC) THEN
    SUBGOAL_THEN `!n. Cx(&n) IN K` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CX_NEG]) in
  let LHP_JINV_SURJ = prove
   (`!w:complex. ?z. z IN upper_halfplane /\ klein_j z = w`,
    (* FLT/mf_structure.ml *)
    ACCEPT_TAC KLEIN_J_SURJECTIVE) in
  let LHP_MODFORM = prove
   (`!m (h:complex->complex).
       h holomorphic_on upper_halfplane /\
       (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> h(fractional_linear A z) = h z) /\
       bounded_at_infinity (\z. h z * modular_discriminant z pow m)
       ==> modular_form (12 * m) (group_carrier modular_group)
           (\z. h z * modular_discriminant z pow m)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\z. modular_discriminant z pow m) holomorphic_on upper_halfplane /\
      (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
             ==> modular_slash (&(12 * m)) A (\z. modular_discriminant z pow m)
                 z =
                 modular_discriminant z pow m)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
             [`12`; `group_carrier modular_group`; `modular_discriminant`;
              `m:num`]
             MODULAR_FORM_POW) THEN
      REWRITE_TAC[MODULAR_FORM_DELTA; MODULAR_FORM_LEVEL_ONE;
                  ARITH_RULE `m * 12 = 12 * m`] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN
      ONCE_REWRITE_TAC[ARITH_RULE `12 * m = 0 + 12 * m`] THEN
      REWRITE_TAC[SLASH_PRODUCT] THEN REWRITE_TAC[ADD_CLAUSES] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[SLASH_APPLY; complex_pow; COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
      ASM_SIMP_TAC[]]) in
  let LHP_POLY_J = prove
   (`!m (h:complex->complex).
       h holomorphic_on upper_halfplane /\
       (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> h(fractional_linear A z) = h z) /\
       bounded_at_infinity (\z. h z * modular_discriminant z pow m)
       ==> ?c. !z. z IN upper_halfplane
           ==> h z = vsum (0..m) (\i. c i * klein_j z pow i)`,
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LHP_MODFORM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP LEVEL_ONE_MODFUN_POLY_J) THEN MESON_TAC[]) in
  let LHP_DIV_DELTA_K = prove
   (`!K k f. K subfield_of complex_ring /\
    cusp_form k (group_carrier modular_group) f /\ 12 <= k /\
             (!n. qcoefficient (&1) f n IN K)
             ==> !n. qcoefficient (&1) (\z. f z / modular_discriminant z) n IN
                 K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `modular_form (k - 12) (group_carrier modular_group)
        (\z. f z / modular_discriminant z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_DIV_DELTA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f =
      \n. vsum(0..n)
          (\i. rtau i *
           qcoefficient (&1) (\z. f z / modular_discriminant z) (n - i))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `qcoefficient (&1) f =
           qcoefficient (&1)
               (\z. modular_discriminant z *
                (\z. f z / modular_discriminant z) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`12`; `k - 12`; `modular_discriminant`;
                     `\z. (f:complex->complex) z / modular_discriminant z`]
             QCOEFF_LEVEL_ONE_MUL) THEN
      ASM_REWRITE_TAC[MODULAR_FORM_DELTA] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[rtau];
      ALL_TAC] THEN
    ABBREV_TAC `g =
        qcoefficient (&1)
            (\z. (f:complex->complex) z / modular_discriminant z)` THEN
    SUBGOAL_THEN `!n. vsum(0..n) (\i. rtau i * (g:num->complex)(n - i)) IN K`
    (LABEL_TAC "S") THENL
     [UNDISCH_TAC `!n. qcoefficient (&1) (f:complex->complex) n IN K` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LHP_CSUBFIELD) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["K0";"K1";"Kadd";"Kneg";"Ksub";"Kmul";"Kinv";"Ksum"]
           (CONJUNCTS th))) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REMOVE_THEN "S" (MP_TAC o SPEC `SUC n`) THEN
    SUBGOAL_THEN
     `vsum(0..SUC n) (\i. rtau i * (g:num->complex)(SUC n - i)) =
      g n + vsum(1..n) (\i. rtau(i + 1) * g(n - i))`
    SUBST1_TAC THENL
     [SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH_RULE `0 + 1 = (1:num)`] THEN
      SIMP_TAC[VSUM_CLAUSES_LEFT; ARITH_RULE `1 <= SUC n`] THEN
      REWRITE_TAC[ARITH_RULE `SUC n = n + 1`; VSUM_OFFSET] THEN
      REWRITE_TAC[RTAU_0_1; COMPLEX_MUL_LZERO; COMPLEX_MUL_LID;
                  COMPLEX_ADD_LID; ADD_SUB;
                  GSYM ADD1; SUB_SUC; SUC_SUB1; SUB_0];
      DISCH_TAC] THEN
    SUBGOAL_THEN `vsum(1..n) (\i. rtau(i + 1) * (g:num->complex)(n - i)) IN K`
    ASSUME_TAC THENL
     [USE_THEN "Ksum" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      USE_THEN "Kmul" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC `i + 1` RTAU_INTEGER) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LHP_INT_IN_K THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:num->complex) n =
      (g n + vsum(1..n) (\i. rtau(i + 1) * g(n - i))) -
      vsum(1..n) (\i. rtau(i + 1) * g(n - i))`
    SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING;
      USE_THEN "Ksub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let LHP_POLY_J_K = prove
   (`!K m f. K subfield_of complex_ring /\
             modular_form (12 * m) (group_carrier modular_group)
                 (\z. f z * modular_discriminant z pow m) /\
             (!n. qcoefficient (&1) (\z. f z * modular_discriminant z pow m) n
              IN K)
             ==> ?c. (!i. c i IN K) /\
                     !z. z IN upper_halfplane
                         ==> f z = vsum (0..m) (\i. c i * klein_j z pow i)`,
    GEN_TAC THEN
    ASM_CASES_TAC `(K:complex->bool) subfield_of complex_ring` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LHP_CSUBFIELD) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["K0";"K1";"Kadd";"Kneg";"Ksub";"Kmul";"Kinv";"Ksum"]
           (CONJUNCTS th))) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; complex_pow; COMPLEX_MUL_RID; ETA_AX] THEN
      GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0:num`) THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `a:complex` o
        MATCH_MP LEVEL_ONE_WEIGHT_ZERO_CONST) THEN
      SUBGOAL_THEN `qcoefficient (&1) f = qcoefficient (&1) (\z:complex. a)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN DISCH_TAC THEN
      EXISTS_TAC `\i:num. (a:complex)` THEN
      ASM_SIMP_TAC[NUMSEG_SING; VSUM_SING; complex_pow; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN
    ABBREV_TAC `x =
        qcoefficient (&1) (\z. f z * modular_discriminant z pow SUC m) 0` THEN
    SUBGOAL_THEN `(x:complex) IN K` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`m:num`; `f:complex->complex`; `x:complex`]
      LEVEL_ONE_MODFUN_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_form (12 * SUC m) (group_carrier modular_group)
         (\z. eisenstein_e 4 z pow (3 * SUC m))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `12 * SUC m = (3 * SUC m) * 4` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MODULAR_FORM_POW THEN
      SIMP_TAC[ETA_AX; EISNORM_MODULAR_FORM; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. qcoefficient (&1) (\z. eisenstein_e 4 z pow (3 * SUC m))
        n IN K`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `zqexp (\z. eisenstein_e 4 z pow (3 * SUC m))` MP_TAC THENL
       [MATCH_MP_TAC ZQEXP_POW THEN REWRITE_TAC[ETA_AX; ZQEXP_EISNORM_4];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP ZQEXP_QCOEFF) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LHP_INT_IN_K THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `\z. (f:complex->complex) z - x * klein_j z pow SUC m`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN
       `qcoefficient (&1)
           (\z. (f z - x * klein_j z pow SUC m) * modular_discriminant z pow m)
               =
        qcoefficient (&1) (\z. (f z * modular_discriminant z pow SUC m -
                          x * eisenstein_e 4 z pow (3 * SUC m)) /
                              modular_discriminant z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`K:complex->bool`; `12 * SUC m`;
        `\z. (f:complex->complex) z * modular_discriminant z pow SUC m -
             x * eisenstein_e 4 z pow (3 * SUC m)`] LHP_DIV_DELTA_K) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `12 <= 12 * SUC m`] THEN
        MP_TAC(ISPECL [`12 * SUC m`;
          `\z. (f:complex->complex) z * modular_discriminant z pow SUC m`;
          `\z. (x:complex) * eisenstein_e 4 z pow (3 * SUC m)`]
          QCOEFF_LEVEL_ONE_SUB) THEN
        BETA_TAC THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`12 * SUC m`; `x:complex`;
          `\z. eisenstein_e 4 z pow (3 * SUC m)`] QCOEFF_LEVEL_ONE_CMUL) THEN
        ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
        X_GEN_TAC `n:num` THEN BETA_TAC THEN
        USE_THEN "Ksub" MATCH_MP_TAC THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          USE_THEN "Kmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. if i = SUC m then x else (c:num->complex) i` THEN
    CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum (0..m) (\i. (if i = SUC m then x else (c:num->complex) i) *
                       klein_j z pow i) =
      vsum (0..m) (\i. c i * klein_j z pow i)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
      SIMP_TAC[ARITH_RULE `i <= m ==> ~(i = SUC m)`];
      CONV_TAC COMPLEX_RING]) in
  let LHP_POLY_J_WIDTH = prove
   (`!K N m (h:complex->complex).
       K subfield_of complex_ring /\ ~(N = 0) /\
       h holomorphic_on upper_halfplane /\
       (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> h(fractional_linear A z) = h z) /\
       bounded_at_infinity (\z. h z * modular_discriminant z pow m) /\
       (!n. qcoefficient (&N) (\z. h z * modular_discriminant z pow m) n IN K)
       ==> ?c. (!i. c i IN K) /\
               !z. z IN upper_halfplane
                   ==> h z = vsum (0..m) (\i. c i * klein_j z pow i)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `h:complex->complex`] LHP_MODFORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC LHP_POLY_J_K THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(N:num) * (n:num)`) THEN
    MP_TAC(ISPECL [`12 * (m:num)`; `group_carrier modular_group`;
                   `\z. (h:complex->complex) z * modular_discriminant z pow m`;
                   `N:num`; `(N:num) * (n:num)`] QCOEFF_WIDTH_QEXPAND) THEN
    ASM_REWRITE_TAC[MAT2_T_IN_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NUMBER_RULE `(N:num) divides N * (n:num)`] THEN
    ASM_SIMP_TAC[DIV_MULT]) in
  let LHP_RATIONAL_CSUBFIELD = prove
   (`{Cx r | rational r} subfield_of complex_ring`,
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; subring_of; COMPLEX_RING_CLAUSES;
                COMPLEX_RING_INV; SUBSET_UNIV] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CX_NEG; GSYM CX_ADD; GSYM CX_MUL;
                GSYM CX_INV; CX_INJ] THEN
    MESON_TAC[RATIONAL_CLOSED]) in
  let LHP_COEFF_K = prove
   (`!K m (c:num->complex).
       K subfield_of complex_ring /\
       (!n. qcoefficient (&1)
        (\z. vsum (0..m) (\i. c i * eisenstein_e 4 z pow (3 * i) *
                                            modular_discriminant z pow
                                                (m - i))) n IN K)
       ==> !i. i <= m ==> c i IN K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K:complex->bool`; `m:num`;
                   `\z. vsum (0..m)
                       (\i. (c:num->complex) i * klein_j z pow i)`]
                  LHP_POLY_J_K) THEN
    ASM_REWRITE_TAC[JINV_POLY_MODULAR_FORM] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (\z. vsum (0..m) (\i. (c:num->complex) i * klein_j z pow i) *
                       modular_discriminant z pow m) =
      qcoefficient (&1)
          (\z. vsum (0..m) (\i. c i * eisenstein_e 4 z pow (3 * i) *
                                        modular_discriminant z pow (m - i)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
      REWRITE_TAC[ADD_SUB2; COMPLEX_POW_ADD; klein_j; COMPLEX_POW_DIV;
                  GSYM COMPLEX_POW_POW] THEN
      SUBGOAL_THEN `~(modular_discriminant z pow i = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; CONV_TAC
        COMPLEX_FIELD];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`m:num`; `c:num->complex`; `d:num->complex`]
                  JINV_POLY_UNIQUE) THEN
    ASM_SIMP_TAC[]) in
  let LHP_COEFF_Q = prove
   (`!m (c:num->complex).
       (!n. ?r. rational r /\
                qcoefficient (&1)
                    (\z. vsum (0..m) (\i. c i * eisenstein_e 4 z pow (3 * i)
                  *
                                                 modular_discriminant z pow
                                                     (m - i))) n =
                Cx r)
       ==> !i. i <= m ==> ?r. rational r /\ c i = Cx r`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{Cx r | rational r}`; `m:num`; `c:num->complex`]
                  LHP_COEFF_K) THEN
    ASM_REWRITE_TAC[LHP_RATIONAL_CSUBFIELD; IN_ELIM_THM]) in
  prove
   (`(!m (h:complex->complex).
        h holomorphic_on upper_halfplane /\
        (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
         ==> h(fractional_linear A z) = h z) /\
        bounded_at_infinity (\z. h z * modular_discriminant z pow m)
        ==> ?c. !z. z IN upper_halfplane
            ==> h z = vsum (0..m) (\i. c i * klein_j z pow i)) /\
     (!K (N:num) m (h:complex->complex).
        K subfield_of complex_ring /\ ~(N = 0) /\
        h holomorphic_on upper_halfplane /\
        (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
         ==> h(fractional_linear A z) = h z) /\
        bounded_at_infinity (\z. h z * modular_discriminant z pow m) /\
        (!n. qcoefficient (&N) (\z. h z * modular_discriminant z pow m) n IN K)
        ==> ?c. (!i. c i IN K) /\
                !z. z IN upper_halfplane
                    ==> h z = vsum (0..m) (\i. c i * klein_j z pow i)) /\
     (!w:complex. ?z. z IN upper_halfplane /\ klein_j z = w) /\
     (!m (c:num->complex).
        (!n. ?r. rational r /\
                 qcoefficient (&1)
                     (\z. vsum (0..m) (\i. c i * eisenstein_e 4 z pow (3 * i)
                   *
                                                  modular_discriminant z pow
                                                      (m - i))) n =
                 Cx r)
        ==> !i. i <= m ==> ?r. rational r /\ c i = Cx r) /\
     (!K m (c:num->complex).
        K subfield_of complex_ring /\
        (!n. qcoefficient (&1)
         (\z. vsum (0..m) (\i. c i * eisenstein_e 4 z pow (3 * i) *
                                             modular_discriminant z pow
                                                 (m - i))) n IN K)
        ==> !i. i <= m ==> c i IN K)`,
    REWRITE_TAC[LHP_POLY_J; LHP_POLY_J_WIDTH; LHP_JINV_SURJ; LHP_COEFF_Q;
                LHP_COEFF_K]);;
