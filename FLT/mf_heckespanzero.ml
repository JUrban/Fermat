(* ========================================================================= *)
(* Vanishing of C-combinations of Hecke operators: if L agrees on cusp forms *)
(* and on the upper half plane with a finite C-linear combination of         *)
(* elements of the weight-2 Hecke algebra gamma0_hecke_algebrak N 2 {} and   *)
(* the first q-coefficient of L f is 0 for every weight-2 cusp form f, then  *)
(* L f vanishes on the upper half plane for every such f (the n-th           *)
(* coefficient of L f is the first one of L (u f) for an element u of the    *)
(* algebra given by mf_heckeqone.ml, and the operators commute).             *)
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
needs "FLT/mf_heckeqone.ml";;
needs "FLT/mf_heckealgkring.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_gamma0.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_group.ml";;

(* ------------------------------------------------------------------------- *)
(* Membership of L in the C-span of gamma0_hecke_algebrak N 2 {} is written  *)
(* as a finite C-combination vsum s (\t. c t * t f z) on cusp forms f and    *)
(* points z of the upper half plane.                                         *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_EQ_ZERO_OF_MEM_SPAN_HECKE_ALGEBRA_OF_FORALL_QCOEFF_ONE_EQ_ZERO =
  prove
   (`!N (L:(complex->complex)->complex->complex).
       (?s c. FINITE s /\
        s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
              (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
               z IN upper_halfplane
                     ==> L f z = vsum s (\t. c t * t f z))) /\
       (!f. cusp_form 2 (congruence_subgroup_0 N) f
        ==> qcoefficient (&1) (L f) 1 = Cx(&0))
       ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
           z IN upper_halfplane ==> L f z = Cx(&0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:((complex->complex)->complex->complex)->bool`
       (X_CHOOSE_THEN `c:((complex->complex)->complex->complex)->complex`
         STRIP_ASSUME_TAC)) (LABEL_TAC "h")) THEN
    SUBGOAL_THEN
     `!t (f:complex->complex).
        t IN ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
        cusp_form 2 (congruence_subgroup_0 N) f
        ==> cusp_form 2 (congruence_subgroup_0 N) (t f) /\ qexp1 (t f)`
    (LABEL_TAC "C") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
                      ((t:(complex->complex)->complex->complex) f)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_CUSP THEN
        EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`2:num`; `congruence_subgroup_0 N`] THEN
      ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION;
                   CUSP_FORM_IMP_MODULAR_FORM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN s ==> t IN ring_carrier(gamma0_hecke_algebrak N 2 {})`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. cusp_form 2 (congruence_subgroup_0 N) f
          ==> qcoefficient (&1) (L f) =
              (\n. vsum s
               (\t. c t * qcoefficient (&1) (t (f:complex->complex)) n))`
    (LABEL_TAC "A") THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `qcoefficient (&1)
           (\z. vsum (s:((complex->complex)->complex->complex)->bool)
                           (\t. c t * t (f:complex->complex) z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL
         [`\t:(complex->complex)->complex->complex. t (f:complex->complex)`;
          `c:((complex->complex)->complex->complex)->complex`;
          `s:((complex->complex)->complex->complex)->bool`]
         QCOEFF_VSUM_QEXP1) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `f:complex->complex` THEN X_GEN_TAC `z:complex` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!n. qcoefficient (&1) (L (f:complex->complex)) n = Cx(&0)`
    (LABEL_TAC "Z") THENL
     [X_GEN_TAC `n:num` THEN
      USE_THEN "A" (MP_TAC o SPEC `f:complex->complex`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
      ASM_CASES_TAC `n = 0` THENL
       [ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN
        SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
                        ((t:(complex->complex)->complex->complex) f)`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP CUSP_FORM_GAMMA0_QCOEFF_0) THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO];
        ALL_TAC] THEN
      MP_TAC(SPECL [`N:num`; `2:num`; `n:num`]
        CUSP_FORM_EXISTS_MEM_HECKE_ALGEBRA_QCOEFF_ONE_EQ_QCOEFF_OF_ONE_LE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:(complex->complex)->complex->complex`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))) THEN
      SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
                      ((u:(complex->complex)->complex->complex) f)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum (s:((complex->complex)->complex->complex)->bool)
                   (\t. c t *
                        qcoefficient (&1)
                         (t ((u:(complex->complex)->complex->complex)
                             (f:complex->complex))) 1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
        BETA_TAC THEN AP_TERM_TAC THEN
        SUBGOAL_THEN `(t:(complex->complex)->complex->complex) IN
                      ring_carrier(gamma0_hecke_algebrak N 2 {})`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`gamma0_hecke_algebrak N 2 {}`;
                       `u:(complex->complex)->complex->complex`;
                       `t:(complex->complex)->complex->complex`]
                      RING_MUL_SYM) THEN
        ASM_REWRITE_TAC[] THEN
        SIMP_TAC[GAMMA0_HECKE_ALGEBRAK_CLAUSES; ARITH_RULE `1 <= (2:num)`] THEN
        DISCH_THEN(MP_TAC o C AP_THM `f:complex->complex`) THEN BETA_TAC THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        USE_THEN "A"
         (MP_TAC o SPEC `(u:(complex->complex)->complex->complex) f`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o C AP_THM `1:num`) THEN BETA_TAC THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "h" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\z. vsum (s:((complex->complex)->complex->complex)->bool)
                      (\t. c t * t (f:complex->complex) z)`
           QCOEFF_ZERO_QEXP1) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\t:(complex->complex)->complex->complex. t (f:complex->complex)`;
          `c:((complex->complex)->complex->complex)->complex`;
          `s:((complex->complex)->complex->complex)->bool`] QEXP1_VSUM) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `m:num` THEN
        USE_THEN "Z" (fun th -> REWRITE_TAC[GSYM(SPEC `m:num` th)]) THEN
        AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[]]);;
