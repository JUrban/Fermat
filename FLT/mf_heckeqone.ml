(* ========================================================================= *)
(* Hecke operators reaching every q-coefficient: for 1 <= k and 0 < n some   *)
(* element t of the weight-k Hecke algebra gamma0_hecke_algebrak N k {}      *)
(* moves the n-th q-coefficient of every cusp form to the first one,         *)
(* qcoefficient (&1) (t f) 1 = qcoefficient (&1) f n (strong induction on n  *)
(* through T_p for p not dividing N and U_p for p dividing N).               *)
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
needs "Multivariate/complex_ring.ml";;
needs "FLT/mf_heckealgkring.ml";;
needs "FLT/mf_uopcomm.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_group.ml";;

(* ------------------------------------------------------------------------- *)
(* Local lets: the first coefficient of a product with an operator, and of a *)
(* difference with a multiple.                                               *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_EXISTS_MEM_HECKE_ALGEBRA_QCOEFF_ONE_EQ_QCOEFF_OF_ONE_LE =
  let QH_QONE_MUL = prove
   (`!N k (t:(complex->complex)->complex->complex) s m.
       1 <= k /\
       t IN ring_carrier(gamma0_hecke_algebrak N k {}) /\
       heckerestk N k s IN ring_carrier(gamma0_hecke_algebrak N k {}) /\
       (!g. cusp_form k (congruence_subgroup_0 N) g
        ==> qcoefficient (&1) (t g) 1 = qcoefficient (&1) g m)
       ==> ring_mul (gamma0_hecke_algebrak N k {}) t (heckerestk N k s)
             IN ring_carrier(gamma0_hecke_algebrak N k {}) /\
           !f. cusp_form k (congruence_subgroup_0 N) f
               ==> qcoefficient (&1)
                    (ring_mul (gamma0_hecke_algebrak N k {}) t
                              (heckerestk N k s) f) 1 =
                   qcoefficient (&1) (s f) m`,
    REPEAT STRIP_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRAK_CLAUSES] THEN
    SUBGOAL_THEN
     `cusp_form k (congruence_subgroup_0 N)
         (heckerestk N k s (f:complex->complex))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_CUSP THEN
      EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[HECKERESTK_UHP]) in
  let QH_QONE_SUB = prove
   (`!N k (x:(complex->complex)->complex->complex) y (c:num).
       1 <= k /\
       x IN ring_carrier(gamma0_hecke_algebrak N k {}) /\
       y IN ring_carrier(gamma0_hecke_algebrak N k {})
       ==> ring_sub (gamma0_hecke_algebrak N k {}) x
            (ring_mul (gamma0_hecke_algebrak N k {})
              (ring_of_num (gamma0_hecke_algebrak N k {}) c) y)
             IN ring_carrier(gamma0_hecke_algebrak N k {}) /\
           !f. cusp_form k (congruence_subgroup_0 N) f
               ==> qcoefficient (&1)
                    (ring_sub (gamma0_hecke_algebrak N k {}) x
                      (ring_mul (gamma0_hecke_algebrak N k {})
                        (ring_of_num (gamma0_hecke_algebrak N k {}) c) y) f) 1
                            =
                   qcoefficient (&1) (x f) 1 -
                       Cx(&c) * qcoefficient (&1) (y f) 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `cusp_form k (congruence_subgroup_0 N)
         ((x:(complex->complex)->complex->complex) f) /\
      cusp_form k (congruence_subgroup_0 N)
          ((y:(complex->complex)->complex->complex) f)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_CUSP THEN
      EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qexp1 ((x:(complex->complex)->complex->complex) f) /\
      qexp1 ((y:(complex->complex)->complex->complex) f)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_0 N`] THEN
      ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION;
                   CUSP_FORM_IMP_MODULAR_FORM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRAK_CLAUSES;
                 GAMMA0_HECKE_ALGEBRAK_OF_NUM] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `qcoefficient (&1)
       (\z. Cx(&1) * (x:(complex->complex)->complex->complex) f z +
            --Cx(&c) * (y:(complex->complex)->complex->complex) f z) 1` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKERESTK_UHP] THEN
      CONV_TAC COMPLEX_RING;
      MP_TAC(ISPECL [`(x:(complex->complex)->complex->complex) f`;
                     `(y:(complex->complex)->complex->complex) f`;
                     `Cx(&1)`; `--Cx(&c)`] QCOEFF_QEXP1_LINEAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
      CONV_TAC COMPLEX_RING]) in
  prove
   (`!N k n.
       1 <= k /\ 0 < n
       ==> ?t:(complex->complex)->complex->complex.
             t IN ring_carrier(gamma0_hecke_algebrak N k {}) /\
             !f. cusp_form k (congruence_subgroup_0 N) f
                 ==> qcoefficient (&1) (t f) 1 = qcoefficient (&1) f n`,
    GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `1 <= (k:num)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    REPEAT DISCH_TAC THEN ASM_CASES_TAC `n = 1` THENL
     [EXISTS_TAC `ring_1 (gamma0_hecke_algebrak N k {})` THEN
      ASM_SIMP_TAC[RING_1; GAMMA0_HECKE_ALGEBRAK_CLAUSES] THEN
      REPEAT STRIP_TAC THEN AP_THM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[HECKERESTK_UHP];
      ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
                MATCH_MP PRIME_FACTOR) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
                  REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `~((p:num) = 0) /\ 0 < (d:num) /\ d < p * d`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
      MP_TAC(SPECL [`1:num`; `p:num`; `d:num`] LT_MULT_RCANCEL) THEN
      UNDISCH_TAC `0 < (p:num) * d` THEN REWRITE_TAC[LT_MULT] THEN
      UNDISCH_TAC `2 <= (p:num)` THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:(complex->complex)->complex->complex`
      STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `(p:num) divides N` THENL
     [MP_TAC(ISPECL [`N:num`; `k:num`;
                     `t1:(complex->complex)->complex->complex`;
                     `uop p k`; `d:num`] QH_QONE_MUL) THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRAK_UOP; NOT_IN_EMPTY] THEN STRIP_TAC THEN
      EXISTS_TAC `ring_mul (gamma0_hecke_algebrak N k {}) t1
                           (heckerestk N k (uop p k))` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:num`; `congruence_subgroup_0 N`; `f:complex->complex`;
                     `p:num`; `d:num`]
        MODULAR_FORM_QCOEFF_UOP) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION;
                     CUSP_FORM_IMP_MODULAR_FORM];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_SYM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `t1:(complex->complex)->complex->complex`;
                   `hecke p k`; `d:num`] QH_QONE_MUL) THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRAK_HECKE; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!f. cusp_form k (congruence_subgroup_0 N) f
          ==> qcoefficient (&1) (hecke p k f) d =
              qcoefficient (&1) f (p * d) +
              (if p divides
               d then Cx(&p) pow (k - 1) * qcoefficient (&1) f (d DIV p)
               else Cx(&0))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:num`; `congruence_subgroup_0 N`; `f:complex->complex`;
                     `p:num`; `d:num`]
        HECKE_PRIME_QCOEFF) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION;
                     CUSP_FORM_IMP_MODULAR_FORM];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_SYM]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides d` THENL
     [ALL_TAC;
      EXISTS_TAC `ring_mul (gamma0_hecke_algebrak N k {}) t1
                           (heckerestk N k (hecke p k))` THEN
      ASM_SIMP_TAC[COMPLEX_ADD_RID]] THEN
    SUBGOAL_THEN `d DIV p < p * d /\ 0 < d DIV p` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `d:num` THEN
        ASM_SIMP_TAC[DIV_LE];
        REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
        UNDISCH_TAC `(p:num) divides d` THEN
        ASM_REWRITE_TAC[DIVIDES_DIV_MULT; MULT_CLAUSES] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d DIV p`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t2:(complex->complex)->complex->complex`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`N:num`; `k:num`;
      `ring_mul (gamma0_hecke_algebrak N k {}) t1 (heckerestk N k (hecke p k))`;
      `t2:(complex->complex)->complex->complex`; `p EXP (k - 1)`]
     QH_QONE_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_sub (gamma0_hecke_algebrak N k {})
        (ring_mul (gamma0_hecke_algebrak N k {}) t1
                  (heckerestk N k (hecke p k)))
        (ring_mul (gamma0_hecke_algebrak N k {})
          (ring_of_num (gamma0_hecke_algebrak N k {}) (p EXP (k - 1))) t2)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_POW] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;
