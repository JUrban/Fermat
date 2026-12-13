(* ========================================================================= *)
(* The hexagonal theta series and its Fricke law.                            *)
(* For s in the upper half plane let H(s) be the sum over (a,b) in Z x Z of  *)
(* cexp(2 pi i s (a^2 + a b + b^2)). The family is absolutely summable       *)
(* (family_summable) and H(-1/(3 s)) = -i sqrt(3) s H(s).                    *)
(*                                                                           *)
(* Route: |term| = exp(-2 pi Im s Q(a,b)) with Q >= (a^2 + b^2)/2 gives the  *)
(* summability from the theta3 bound. Splitting b even and odd and shifting  *)
(* a gives H(s) = theta3(2s) theta3(6s) + theta2(2s) theta2(6s) (Q(a-b,2b) = *)
(* a^2 + 3 b^2, Q(a-b,2b+1) = (a+1/2)^2 + 3 (b+1/2)^2). With theta3(w/4) =   *)
(* theta3(w) + theta2(w) and theta4(w) = 2 theta3(4w) - theta3(w) this gives *)
(* theta3(s/2) theta3(3s/2) + theta4(s/2) theta4(3s/2) = 2 H(s). On the      *)
(* imaginary axis s = i t the Poisson laws theta3(i/u) = sqrt(u) theta3(i u) *)
(* and theta2(i/u) = sqrt(u) theta4(i u) turn H(i/(3t)) into                 *)
(* sqrt(3) t H(i t);                                                         *)
(* both sides are holomorphic on the upper half plane, so they agree there   *)
(* (ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX of                           *)
(* Modular/modular_group.ml).                                                *)
(* ========================================================================= *)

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
needs "FLT/mf_theta.ml";;

(* ------------------------------------------------------------------------- *)
(* SUMMABLE_THETATERM_AND_TSUM_NEG_INV_THREE_MUL: summability and the sum    *)
(* over Z x Z are family_summable and family_sum over (:int#int); the theta  *)
(* term at (a,b) is cexp(2 pi i s (a^2 + a b + b^2)) and the upper half      *)
(* plane is &0 < Im s. The helpers QHA_ are local lets.                      *)
(* ------------------------------------------------------------------------- *)

let SUMMABLE_THETATERM_AND_TSUM_NEG_INV_THREE_MUL =
  let QHA_NORM = prove
   (`!z:complex a b:real.
       norm(cexp(Cx(&2) * Cx pi * ii * z * (Cx a pow 2 + Cx a * Cx b + Cx b pow
           2))) =
       exp(--(pi * (&2 * (a pow 2 + a * b + b pow 2)) * Im z))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `Cx(&2) * Cx pi * ii * z * (Cx a pow 2 + Cx a * Cx b + Cx b
        pow 2) =
                  Cx pi * ii * Cx(&2 * (a pow 2 + a * b + b pow 2)) * z`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_ADD; CX_POW] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[NORM_CEXP_PI_II]]) in
  let QHA_SUM = prove
   (`!z. z IN upper_halfplane
         ==> family_summable (:int#int)
               (\p. cexp(Cx(&2) * Cx pi * ii * z *
                         (Cx(real_of_int(FST p)) pow 2 +
                          Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                          Cx(real_of_int(SND p)) pow 2)))`,
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(SPEC `z:complex` (CONJUNCT1 THETA3)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real` o
      REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV; NORM_CEXP_PI_II]) THEN
    SUBGOAL_THEN `&0 <= (B:real)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `{}:int->bool`) THEN
      REWRITE_TAC[SUM_CLAUSES; FINITE_EMPTY]; ALL_TAC] THEN
    REWRITE_TAC[GSYM CROSS_UNIV] THEN MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
    MAP_EVERY EXISTS_TAC
     [`\i:int. exp(--(pi * real_of_int i pow 2 * Im z)) * B`; `B * B:real`] THEN
    REWRITE_TAC[QHA_NORM; FST; SND] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:int`; `u:int->bool`] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum u (\j:int. exp(--(pi * real_of_int i pow 2 * Im z)) *
                                 exp(--(pi * real_of_int j pow 2 * Im z)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `j:int` THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
        SUBGOAL_THEN `&0 <= pi * Im z * (real_of_int i + real_of_int j) pow 2`
        MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[PI_POS_LE] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
          ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[REAL_EXP_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `J:int->bool` THEN STRIP_TAC THEN REWRITE_TAC[SUM_RMUL] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let QHA_SHIFT = prove
   (`!(f:int->complex) b. family_sum (:int) f =
    family_sum (:int) (\a. f(a - b))`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\a:int. a - b`; `(:int)`; `f:int->complex`]
           FAMILY_SUM_REINDEX)
        THEN
    REWRITE_TAC[IN_UNIV; o_DEF] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])]
        THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV]
        THEN
    X_GEN_TAC `y:int` THEN EXISTS_TAC `y + b:int` THEN INT_ARITH_TAC) in
  let QHA_INNER_EVEN = prove
   (`!z b:int.
       z IN upper_halfplane
       ==> family_sum (:int)
             (\i. cexp(Cx(&2) * Cx pi * ii * z *
                       (Cx(real_of_int i) pow 2 +
                        Cx(real_of_int i) * Cx(real_of_int(&2 * b)) +
                        Cx(real_of_int(&2 * b)) pow 2))) =
           cexp(Cx pi * ii * Cx(real_of_int b pow 2) * (Cx(&6) * z)) *
           theta3(Cx(&2) * z)`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [SPEC_ALL QHA_SHIFT] THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `!a:int. cexp(Cx(&2) * Cx pi * ii * z *
                   (Cx(real_of_int(a - b)) pow 2 +
                    Cx(real_of_int(a - b)) * Cx(real_of_int(&2 * b)) +
                    Cx(real_of_int(&2 * b)) pow 2)) =
              cexp(Cx pi * ii * Cx(real_of_int b pow 2) * (Cx(&6) * z)) *
              cexp(Cx pi * ii * Cx(real_of_int a pow 2) * (Cx(&2) * z))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL;
          CX_POW] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[theta3] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN MATCH_MP_TAC USUMS_USUM THEN
      MATCH_MP_TAC(CONJUNCT1 THETA3) THEN MATCH_MP_TAC UHP_CMUL THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]) in
  let QHA_INNER_ODD = prove
   (`!z b:int.
       z IN upper_halfplane
       ==> family_sum (:int)
             (\i. cexp(Cx(&2) * Cx pi * ii * z *
                       (Cx(real_of_int i) pow 2 +
                        Cx(real_of_int i) * Cx(real_of_int(&2 * b + &1)) +
                        Cx(real_of_int(&2 * b + &1)) pow 2))) =
           cexp(Cx pi * ii * Cx((real_of_int b + &1 / &2) pow 2) * (Cx(&6) *
               z)) *
           theta2(Cx(&2) * z)`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [SPEC_ALL QHA_SHIFT] THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `!a:int. cexp(Cx(&2) * Cx pi * ii * z *
                   (Cx(real_of_int(a - b)) pow 2 +
                    Cx(real_of_int(a - b)) * Cx(real_of_int(&2 * b + &1)) +
                    Cx(real_of_int(&2 * b + &1)) pow 2)) =
              cexp(Cx pi * ii * Cx((real_of_int b + &1 / &2) pow 2) * (Cx(&6) *
                  z)) *
              cexp(Cx pi * ii * Cx((real_of_int a + &1 / &2) pow 2) * (Cx(&2) *
                  z))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_of_num_th;
                  CX_SUB; CX_ADD; CX_MUL; CX_POW; CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[theta2] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN MATCH_MP_TAC USUMS_USUM THEN
      MATCH_MP_TAC(CONJUNCT1 THETA2) THEN MATCH_MP_TAC UHP_CMUL THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]) in
  let QHA_SPLIT_EO = prove
   (`!f:int#int->complex.
       family_summable (:int#int) f
       ==> family_sum (:int#int) f =
           family_sum (:int#int) (\p. f(FST p - SND p, &2 * SND p)) +
           family_sum (:int#int) (\p. f(FST p - SND p, &2 * SND p + &1))`,
    GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `ge = \p:int#int. (FST p - SND p, &2 * SND p)` THEN
    ABBREV_TAC `go = \p:int#int. (FST p - SND p, &2 * SND p + &1)` THEN
    SUBGOAL_THEN
     `!x y:int#int. x IN (:int#int) /\ y IN (:int#int) /\ (ge:int#int->int#int)
         x = ge y ==> x = y`
    ASSUME_TAC THENL
     [EXPAND_TAC "ge" THEN REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_UNIV] THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:int#int. x IN (:int#int) /\ y IN (:int#int) /\ (go:int#int->int#int)
         x = go y ==> x = y`
    ASSUME_TAC THENL
     [EXPAND_TAC "go" THEN REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_UNIV] THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!b d:int. ~(&2 * b = &2 * d + &1)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISJ_CASES_TAC(INT_ARITH `b - d <= &0 \/ &1 <= b - d:int`) THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `DISJOINT (IMAGE (ge:int#int->int#int) (:int#int)) (IMAGE
        (go:int#int->int#int) (:int#int))`
    ASSUME_TAC THENL
     [EXPAND_TAC "ge" THEN EXPAND_TAC "go" THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                  IN_UNIV; EXISTS_PAIR_THM; FORALL_PAIR_THM; PAIR_EQ] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (ge:int#int->int#int) (:int#int) UNION IMAGE
        (go:int#int->int#int) (:int#int) = (:int#int)`
    ASSUME_TAC THENL
     [EXPAND_TAC "ge" THEN EXPAND_TAC "go" THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_UNIV; EXISTS_PAIR_THM;
                  FORALL_PAIR_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
      MP_TAC(SPEC `y:int` INT_EVEN_ODD_CASES) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THENL
       [DISJ1_TAC; DISJ2_TAC] THEN
      MAP_EVERY EXISTS_TAC [`x + k:int`; `k:int`] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`IMAGE (ge:int#int->int#int) (:int#int)`;
                   `IMAGE (go:int#int->int#int) (:int#int)`;
                   `f:int#int->complex`;
                   `family_sum (IMAGE (ge:int#int->int#int) (:int#int))
                         (f:int#int->complex)`;
                   `family_sum (IMAGE (go:int#int->int#int) (:int#int))
                         (f:int#int->complex)`]
                  USUMS_UNION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC USUMS_USUM THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `(:int#int)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    MP_TAC(ISPECL [`ge:int#int->int#int`; `(:int#int)`; `f:int#int->complex`]
                  FAMILY_SUM_REINDEX) THEN
    MP_TAC(ISPECL [`go:int#int->int#int`; `(:int#int)`; `f:int#int->complex`]
                  FAMILY_SUM_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    EXPAND_TAC "ge" THEN EXPAND_TAC "go" THEN REWRITE_TAC[o_DEF]) in
  let QHA_MUL_CROSS = prove
   (`!s t (f:A->complex) (g:B->complex).
          family_summable s f /\ family_summable t g
          ==> family_sum (s CROSS t) (\x. f(FST x) * g(SND x)) =
              family_sum s f * family_sum t g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `family_summable (s CROSS t)
         (\x. (f:A->complex)(FST x) * (g:B->complex)(SND x))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `family_summable s (f:A->complex)` THEN
      UNDISCH_TAC `family_summable t (g:B->complex)` THEN
      REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
      DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
      DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
      SUBGOAL_THEN `&0 <= (C:real)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `{}:B->bool`) THEN
        REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM FAMILY_SUMMABLE_BOUNDED] THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
      MAP_EVERY EXISTS_TAC
       [`\i:A. norm((f:A->complex) i) * C`; `B * C:real`] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL; SUM_RMUL] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[NORM_POS_LE];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A->bool`; `t:B->bool`;
                   `\x:A#B. (f:A->complex)(FST x) * (g:B->complex)(SND x)`]
      FAMILY_SUMS_FST) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `!i:A. family_sum t (\j:B. (f:A->complex) i * (g:B->complex) j) =
            f i * family_sum t g`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
    EXISTS_TAC `s:A->bool` THEN
    EXISTS_TAC `\i:A. (f:A->complex) i * family_sum t (g:B->complex)` THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]) in
  let QHA_SPLIT1 = prove
   (`!z. z IN upper_halfplane
         ==> family_sum (:int#int)
               (\p. cexp(Cx(&2) * Cx pi * ii * z *
                         (Cx(real_of_int(FST p)) pow 2 +
                          Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                          Cx(real_of_int(SND p)) pow 2))) =
             theta3(Cx(&2) * z) * theta3(Cx(&6) * z) +
             theta2(Cx(&2) * z) * theta2(Cx(&6) * z)`,
    let utac th =
      MATCH_MP_TAC th THEN MATCH_MP_TAC UHP_CMUL THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC in
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QHA_SPLIT_EO o lhand o snd) THEN
    ASM_SIMP_TAC[QHA_SUM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[theta3; theta2] THEN
    SUBGOAL_THEN
     `!a b:int.
        cexp(Cx(&2) * Cx pi * ii * z *
             (Cx(real_of_int(a - b)) pow 2 +
              Cx(real_of_int(a - b)) * Cx(real_of_int(&2 * b)) +
              Cx(real_of_int(&2 * b)) pow 2)) =
        cexp(Cx pi * ii * Cx(real_of_int a pow 2) * (Cx(&2) * z)) *
        cexp(Cx pi * ii * Cx(real_of_int b pow 2) * (Cx(&6) * z))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL;
          CX_POW] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b:int.
        cexp(Cx(&2) * Cx pi * ii * z *
             (Cx(real_of_int(a - b)) pow 2 +
              Cx(real_of_int(a - b)) * Cx(real_of_int(&2 * b + &1)) +
              Cx(real_of_int(&2 * b + &1)) pow 2)) =
        cexp(Cx pi * ii * Cx((real_of_int a + &1 / &2) pow 2) * (Cx(&2) * z)) *
        cexp(Cx pi * ii * Cx((real_of_int b + &1 / &2) pow 2) * (Cx(&6) * z))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_of_num_th;
                  CX_SUB; CX_ADD; CX_MUL; CX_POW; CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    BINOP_TAC THEN REWRITE_TAC[GSYM CROSS_UNIV] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QHA_MUL_CROSS o lhand o snd) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [utac(CONJUNCT1 THETA3); utac(CONJUNCT1 THETA3);
      utac(CONJUNCT1 THETA2); utac(CONJUNCT1 THETA2)]) in
  let QHA_SPLIT2 = prove
   (`!z. z IN upper_halfplane
         ==> theta3(z / Cx(&2)) * theta3(Cx(&3) * z / Cx(&2)) +
             theta4(z / Cx(&2)) * theta4(Cx(&3) * z / Cx(&2)) =
             Cx(&2) * (theta3(Cx(&2) * z) * theta3(Cx(&6) * z) +
                       theta2(Cx(&2) * z) * theta2(Cx(&6) * z))`,
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z / Cx(&2) IN upper_halfplane` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[COMPLEX_FIELD `z / Cx(&2) = Cx(&1 / &2) * z`] THEN
      MATCH_MP_TAC UHP_CMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&2) * z IN upper_halfplane /\ Cx(&6) * z IN upper_halfplane /\
         Cx(&3) * z / Cx(&2) IN upper_halfplane`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC UHP_CMUL THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `Cx(&2) * z` THETA3_QUARTER) THEN
    MP_TAC(SPEC `Cx(&6) * z` THETA3_QUARTER) THEN
    MP_TAC(SPEC `z / Cx(&2)` THETA4_EVEN_ODD) THEN
    MP_TAC(SPEC `Cx(&3) * z / Cx(&2)` THETA4_EVEN_ODD) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_FIELD `(Cx(&2) * z) / Cx(&4) = z / Cx(&2)`;
                COMPLEX_FIELD `(Cx(&6) * z) / Cx(&4) = Cx(&3) * z / Cx(&2)`;
                COMPLEX_FIELD `Cx(&4) * z / Cx(&2) = Cx(&2) * z`;
                COMPLEX_FIELD `Cx(&4) * Cx(&3) * z / Cx(&2) = Cx(&6) * z`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING) in
  let QHA_IMAG = prove
   (`!t. &0 < t
         ==> family_sum (:int#int)
               (\p. cexp(Cx(&2) * Cx pi * ii * (--Cx(&1) / (Cx(&3) * ii * Cx
                   t)) *
                         (Cx(real_of_int(FST p)) pow 2 +
                          Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                          Cx(real_of_int(SND p)) pow 2))) =
             --ii * Cx(sqrt(&3)) * (ii * Cx t) *
             family_sum (:int#int)
               (\p. cexp(Cx(&2) * Cx pi * ii * (ii * Cx t) *
                         (Cx(real_of_int(FST p)) pow 2 +
                          Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                          Cx(real_of_int(SND p)) pow 2)))`,
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx t = Cx(&0))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `!s. &0 < s ==> ii * Cx s IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_II; RE_CX]; ALL_TAC]
     THEN
    SUBGOAL_THEN `&0 < &3 * ((t:real) / &2) /\ &0 < (t:real) / &2 /\
                  &0 < inv(&3 * (t:real))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. &0 < s ==> theta2(ii * Cx(inv s)) = Cx(sqrt s) * theta4(ii * Cx s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MP_TAC(SPEC `inv(s:real)` THETA4_IMAG_INV) THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      ASM_SIMP_TAC[SQRT_INV; REAL_MUL_RINV; SQRT_POS_LT; REAL_LT_IMP_NZ;
                   COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(sqrt(&3 * ((t:real) / &2))) * Cx(sqrt(t / &2)) =
      Cx(sqrt(&3)) * Cx t / Cx(&2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM CX_DIV; CX_INJ] THEN
      MP_TAC(ISPECL [`&3 * ((t:real) / &2)`; `(t:real) / &2`] SQRT_MUL) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_ARITH `(&3 * ((t:real) / &2)) * (t / &2) =
                              &3 * (t / &2) pow 2`] THEN
      MP_TAC(ISPECL [`&3:real`; `((t:real) / &2) pow 2`] SQRT_MUL) THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ii * Cx t IN upper_halfplane /\
        ii * Cx(inv(&3 * t)) IN upper_halfplane`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&2) * ii * Cx(inv(&3 * t)) = ii * Cx(inv(&3 * ((t:real) / &2))) /\
      Cx(&6) * ii * Cx(inv(&3 * t)) = ii * Cx(inv((t:real) / &2)) /\
      (ii * Cx t) / Cx(&2) = ii * Cx((t:real) / &2) /\
      Cx(&3) * ii * Cx((t:real) / &2) = ii * Cx(&3 * (t / &2))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[CX_INV; CX_MUL; CX_DIV] THEN
      UNDISCH_TAC `~(Cx t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP QHA_SPLIT1 o
      check (fun th -> concl th = `ii * Cx(inv(&3 * t)) IN upper_halfplane`))
      THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[THETA3_POISSON] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP QHA_SPLIT2 o
      check (fun th -> concl th = `ii * Cx t IN upper_halfplane`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `--Cx(&1) / (Cx(&3) * ii * Cx t) = ii * Cx(inv(&3 * t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_INV; CX_MUL] THEN MP_TAC COMPLEX_POW_II_2 THEN
      UNDISCH_TAC `~(Cx t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[QHA_SPLIT1] THEN
    UNDISCH_TAC `Cx(sqrt(&3 * ((t:real) / &2))) * Cx(sqrt(t / &2)) =
                 Cx(sqrt(&3)) * Cx t / Cx(&2)` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      not (is_forall(concl th)) &&
      can (find_term ((=) `theta4`)) (concl th)))) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING) in
  let QHA_HOLO = prove
   (`(\z. family_sum (:int#int)
            (\p. cexp(Cx(&2) * Cx pi * ii * z *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2)))) holomorphic_on
                           upper_halfplane`,
    SUBGOAL_THEN
     `!f c. f holomorphic_on upper_halfplane /\ &0 < c
            ==> (\z. f(Cx c * z)) holomorphic_on upper_halfplane`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\z. (f:complex->complex)(Cx c * z)) = f o (\z. Cx c * z)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[UHP_CMUL; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID;
                   HOLOMORPHIC_ON_CONST];
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `\z. theta3(Cx(&2) * z) * theta3(Cx(&6) * z) +
                    theta2(Cx(&2) * z) * theta2(Cx(&6) * z)` THEN
    SIMP_TAC[QHA_SPLIT1] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; THETA3; THETA2;
                 REAL_ARITH `&0 < (&2:real) /\ &0 < (&6:real)`]) in
  prove
   (`!s. &0 < Im s
       ==> family_summable (:int#int)
             (\p. cexp(Cx(&2) * Cx pi * ii * s *
                       (Cx(real_of_int(FST p)) pow 2 +
                        Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                        Cx(real_of_int(SND p)) pow 2))) /\
           family_sum (:int#int)
             (\p. cexp(Cx(&2) * Cx pi * ii * (--Cx(&1) / (Cx(&3) * s)) *
                       (Cx(real_of_int(FST p)) pow 2 +
                        Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                        Cx(real_of_int(SND p)) pow 2))) =
           --ii * Cx(sqrt(&3)) * s *
           family_sum (:int#int)
             (\p. cexp(Cx(&2) * Cx pi * ii * s *
                       (Cx(real_of_int(FST p)) pow 2 +
                        Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                        Cx(real_of_int(SND p)) pow 2)))`,
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s IN upper_halfplane` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[upper_halfplane; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[QHA_SUM] THEN
    MP_TAC(ISPECL [`\z. family_sum (:int#int)
            (\p. cexp(Cx(&2) * Cx pi * ii * (--Cx(&1) / (Cx(&3) * z)) *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2)))`; `\z. --ii *
                           Cx(sqrt(&3)) * z * family_sum (:int#int)
            (\p. cexp(Cx(&2) * Cx pi * ii * z *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2)))`]
                       ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `(\z. family_sum (:int#int)
            (\p. cexp(Cx(&2) * Cx pi * ii * (--Cx(&1) / (Cx(&3) * z)) *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2)))) = (\z. ((\w. family_sum
                           (:int#int)
            (\p. cexp(Cx(&2) * Cx pi * ii * w *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2)))) o (\w. Cx(&1 / &3) *
                           w)) (--inv z))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `z:complex` THEN
          SUBGOAL_THEN `--Cx(&1) / (Cx(&3) * z) = Cx(&1 / &3) * --inv z`
          (fun th -> REWRITE_TAC[th]) THEN
          REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
          ALL_TAC] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_NEG_INV_COMP THEN
        GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ETA_AX] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
        EXISTS_TAC `upper_halfplane` THEN
        SIMP_TAC[QHA_HOLO; UHP_CMUL; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST; REAL_ARITH `&0 < &1 / &3`];
        SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID;
                 QHA_HOLO];
        SIMP_TAC[QHA_IMAG]];
      DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[]]);;
