(* ========================================================================= *)
(* The genus lower bound for X0(N) in weight 2: integral elements x of the   *)
(* function field x0_function_field_full complex_ring N give cusp forms of   *)
(* weight 2 for Gamma0(N) with q-expansion x.theta(jq)                       *)
(* (X0_FULL_INTEGRAL_CUSP_FORM), so do regular differentials                 *)
(* (X0_REGDIFF_CUSP_FORM), and a basis of the regular differentials gives    *)
(* genus-many independent cusp forms (GAMMA0_GENUS_FORMULA_LE_DIM_S2).       *)
(*                                                                           *)
(* imfg_lcm (a local let of GAMMA0_GENUS_FORMULA_LE_DIM_S2) is a local       *)
(* copy of the local let LAURENT_COEFF_CONST_MUL of                          *)
(* FLT/modcurve_dlogseries.ml; imfo_jnz (a local let of                      *)
(* X0_FULL_INTEGRAL_CUSP_FORM) is a local copy of the local let imfo_jnz     *)
(* of FLT/modcurve_regdiffint.ml.                                            *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "ANT/valuation_ring.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_diffqexp.ml";;
needs "FLT/modcurve_j1728places.ml";;
needs "FLT/modcurve_regdiffint.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_x0genuslb.ml";;
needs "FLT/curvekahlerrr.ml";;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_INTEGRAL_CUSP_FORM                                                *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_INTEGRAL_CUSP_FORM =
  let imfg_sub = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
                   (((1->num)->complex)#((1->num)->complex)->bool)).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism
               (x0_function_field_full complex_ring n,laurent_field
                   complex_ring)
               (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z /\
              emb z (laurent_qexpand complex_ring n (modular_jq complex_ring))
                  =
              complex_taylor_laurent (\w:complex. klein_j(Cx(&n) * w)) z)
       ==> !a. a IN ring_carrier
                 (subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring)
                    UNION {modular_jq complex_ring,
                       laurent_qexpand complex_ring n (modular_jq complex_ring)
                           }))
               ==> a IN ring_carrier (x0_function_field_full complex_ring n) /\
                   ?phi:complex->complex.
                     phi holomorphic_on upper_halfplane /\
                     (!z:complex. z IN upper_halfplane
                                  ==> emb z a = complex_taylor_laurent phi z)
                                      /\
                     (!(A:mat2) (z:complex). A IN congruence_subgroup_0 n /\
                      z IN upper_halfplane
                          ==> phi(fractional_linear A z) = phi z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H")) THEN
    SUBGOAL_THEN
     `ring_0(x0_function_field_full complex_ring n) =
      ring_0(laurent_field complex_ring) /\
      ring_1(x0_function_field_full complex_ring n) =
      ring_1(laurent_field complex_ring) /\
      ring_neg(x0_function_field_full complex_ring n) =
      ring_neg(laurent_field complex_ring) /\
      ring_add(x0_function_field_full complex_ring n) =
      ring_add(laurent_field complex_ring) /\
      ring_mul(x0_function_field_full complex_ring n) =
      ring_mul(laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!z:complex. z IN upper_halfplane
        ==> emb z (ring_0(laurent_field complex_ring)) =
            ring_0(laurent_field complex_ring) /\
            emb z (ring_1(laurent_field complex_ring)) =
            ring_1(laurent_field complex_ring) /\
            (!x. x IN ring_carrier (x0_function_field_full complex_ring n)
                 ==> emb z (ring_neg (laurent_field complex_ring) x) =
                     ring_neg (laurent_field complex_ring) (emb z x)) /\
            (!x y. x IN ring_carrier (x0_function_field_full complex_ring n) /\
                   y IN ring_carrier (x0_function_field_full complex_ring n)
                 ==> emb z (ring_add (laurent_field complex_ring) x y) =
                     ring_add (laurent_field complex_ring) (emb z x) (emb z y)
                         /\
                     emb z (ring_mul (laurent_field complex_ring) x y) =
                     ring_mul (laurent_field complex_ring) (emb z x)
                         (emb z y))`
    (LABEL_TAC "E") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "H"
      (MP_TAC o CONJUNCT1 o C MP (ASSUME `z:complex IN upper_halfplane`) o
        SPEC `z:complex`) THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC `n:num` X0_FULL_JN_GENERATES) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBRING_SUBSET_SUBFIELD_GENERATED)
            THEN
        MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
                    NOT_IN_EMPTY; IN_UNIV] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ;
                     FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "UNION")) o concl)) THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY; IN_UNIV] THEN
      DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `c:complex` SUBST1_TAC)
        (DISJ_CASES_THEN SUBST1_TAC)) THENL
       [EXISTS_TAC `\w:complex. (c:complex)` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_TAYLOR_LAURENT_CONST];
        EXISTS_TAC `klein_j` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_KLEIN_J] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
        ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
        EXISTS_TAC `\w:complex. klein_j(Cx(&n) * w)` THEN
        ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
                 [`\w:complex. Cx(&n) *
                  w`; `klein_j`; `upper_halfplane`; `upper_halfplane`]
            HOLOMORPHIC_ON_COMPOSE_GEN) THEN
          REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
          SIMP_TAC[HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_MUL;
              HOLOMORPHIC_ON_CONST;
                   HOLOMORPHIC_ON_ID] THEN
          ASM_SIMP_TAC[UHP_CMUL_NUM; LE_1];
          ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
        MP_TAC(SPECL [`n:num`; `A:mat2`]
          EXISTS_SL2_HECKE_DIAG_MATRIX_SMUL_EQ) THEN
        ASM_REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th;
                        COMPLEX_MUL_LZERO;
                        COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_DIV_1] THEN
        REWRITE_TAC[GSYM FRACTIONAL_LINEAR_MAT2] THEN
        DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
        ASM_SIMP_TAC[UHP_CMUL_NUM; LE_1]];
      ASM_MESON_TAC[RING_0];
      EXISTS_TAC `\w:complex. Cx(&0)` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_TAYLOR_LAURENT_CONST];
      ASM_MESON_TAC[RING_1];
      EXISTS_TAC `\w:complex. Cx(&1)` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_TAYLOR_LAURENT_CONST];
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:complex->complex` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_NEG]; ALL_TAC] THEN
      EXISTS_TAC `\w:complex. --((p:complex->complex) w)` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_NEG] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`laurent_field complex_ring`;
                     `complex_taylor_laurent (p:complex->complex) z`;
                     `complex_taylor_laurent
                       (\w:complex. --((p:complex->complex) w)) z`]
        RING_ADD_EQ_0) THEN
      REWRITE_TAC[COMPLEX_TAYLOR_LAURENT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`p:complex->complex`;
                     `\w:complex. --((p:complex->complex) w)`;
                     `upper_halfplane`; `z:complex`]
                     COMPLEX_TAYLOR_LAURENT_ADD) THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_NEG; COMPLEX_ADD_RINV;
                   COMPLEX_TAYLOR_LAURENT_CONST] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:((1->num)->complex)#((1->num)->complex)->bool`;
        `y:((1->num)->complex)#((1->num)->complex)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:complex->complex`
          STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:complex->complex`
          STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_ADD]; ALL_TAC] THEN
      EXISTS_TAC `\w:complex. (p:complex->complex) w + (q:complex->complex) w`
          THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(GSYM COMPLEX_TAYLOR_LAURENT_ADD) THEN
      EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
      MAP_EVERY X_GEN_TAC
       [`x:((1->num)->complex)#((1->num)->complex)->bool`;
        `y:((1->num)->complex)#((1->num)->complex)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:complex->complex`
          STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:complex->complex`
          STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
      EXISTS_TAC `\w:complex. (p:complex->complex) w * (q:complex->complex) w`
          THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(GSYM COMPLEX_TAYLOR_LAURENT_MUL) THEN
      EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE]])
      in
  let imfg_emb = prove
   (`!n:num. ~(n = 0)
       ==> ?emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
                (((1->num)->complex)#((1->num)->complex)->bool).
            !z:complex. z IN upper_halfplane
              ==> ring_homomorphism
                   (x0_function_field_full complex_ring n,
                    laurent_field complex_ring) (emb z) /\
                  (!c:complex. emb z (laurent_const complex_ring c) =
                               laurent_const complex_ring c) /\
                  emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z /\
                  emb z (laurent_qexpand complex_ring n
                           (modular_jq complex_ring)) =
                  complex_taylor_laurent (\w:complex. klein_j(Cx(&n) * w)) z`,
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `z:complex`] X0_FULL_POINT_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `f:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`
     (X_CHOOSE_THEN
      `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ring_mat2 (&n) (&0) (&0) (&1):mat2)`) THEN
    ASM_SIMP_TAC[HNF_PRIM_DIAG] THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID;
                COMPLEX_ADD_RID; COMPLEX_DIV_1] THEN
    STRIP_TAC THEN
    EXISTS_TAC `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
                   (((1->num)->complex)#((1->num)->complex)->bool))
                (ring_mat2 (&n) (&0) (&0) (&1):mat2)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!y. y IN IMAGE (laurent_const complex_ring) (:complex) UNION
               {modular_jq complex_ring,
                laurent_qexpand complex_ring n (modular_jq complex_ring)}
          ==> y IN ring_carrier (x0_function_field_full complex_ring n)`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` X0_FULL_JN_GENERATES) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBRING_SUBSET_SUBFIELD_GENERATED) THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
                  NOT_IN_EMPTY; IN_UNIV] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ;
                   FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!c:complex. laurent_const complex_ring c IN ring_carrier
               (subfield_generated (x0_function_field_full complex_ring n)
                 (modular_jq complex_ring INSERT
                  IMAGE (laurent_const complex_ring)
                   (ring_carrier complex_ring)))) /\
      modular_jq complex_ring IN ring_carrier
               (subfield_generated (x0_function_field_full complex_ring n)
                 (modular_jq complex_ring INSERT
                  IMAGE (laurent_const complex_ring)
                   (ring_carrier complex_ring)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN TRY GEN_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBRING_SUBSET_SUBFIELD_GENERATED) THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[SUBSET; IN_INSERT; IN_IMAGE; COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN
      REPEAT CONJ_TAC THEN
      FIRST [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
             ASM_REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; IN_UNIV] THEN
             MESON_TAC[];
             MESON_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]) in
  let imfg_kfac = prove
   (`!(u:complex->complex) (v:complex->complex) (P:complex).
       u analytic_on {P} /\ v analytic_on {P} /\
       ~(eventually (\w. u w = Cx(&0)) (at P)) /\
       ~(eventually (\w. v w = Cx(&0)) (at P)) /\
       analytic_order v P <= analytic_order u P
       ==> ?(k:complex->complex) (r:real).
             &0 < r /\ k holomorphic_on ball(P,r) /\
             (!w. w IN ball(P,r) ==> u w = k w * v w) /\
             (!w. w IN ball(P,r) /\ ~(w = P) ==> ~(v w = Cx(&0)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`u:complex->complex`; `P:complex`] ANALYTIC_ORDER_FACTOR)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
      (X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`v:complex->complex`; `P:complex`] ANALYTIC_ORDER_FACTOR)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
      (X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    EXISTS_TAC `\w:complex. (w - P) pow d * (h:complex->complex) w /
                            (g:complex->complex) w` THEN
    EXISTS_TAC `min (r1:real) r2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    SUBGOAL_THEN `ball(P:complex,min r1 r2) SUBSET ball(P,r1) /\
                  ball(P:complex,min r1 r2) SUBSET ball(P,r2)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_BALL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST];
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET]];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `w IN ball(P:complex,r1) /\ w IN ball(P,r2)`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_POW_ADD] THEN
      SUBGOAL_THEN `~((g:complex->complex) w = Cx(&0))` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `w IN ball(P:complex,r2)` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0]]) in
  let imfg_lvsr = prove
   (`valuation_subring (laurent_field complex_ring)
       {y | y IN ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}`,
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_1 (laurent_field complex_ring):((1->num)->complex)#
        ((1->num)->complex)->bool =
                   ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[field]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_neg (laurent_field complex_ring) (ring_1 (laurent_field
        complex_ring)):((1->num)->complex)#
                    ((1->num)->complex)->bool = ring_0 (laurent_field
                        complex_ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord complex_ring (ring_1 (laurent_field complex_ring))
        = &0 /\
                  laurent_ord complex_ring (ring_neg (laurent_field
                      complex_ring) (ring_1 (laurent_field complex_ring))) = &0`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `ring_1 (laurent_field complex_ring):((1->
         num)->complex)#
                      ((1->num)->complex)->bool`; `ring_1 (laurent_field
                          complex_ring):((1->num)->complex)#
                      ((1->num)->complex)->bool`] LAURENT_ORD_MUL) THEN
      MP_TAC(ISPECL [`complex_ring`; `ring_neg (laurent_field complex_ring)
          (ring_1 (laurent_field complex_ring)):((1->num)->complex)#
                      ((1->num)->complex)->bool`; `ring_neg (laurent_field
                          complex_ring) (ring_1 (laurent_field complex_ring)):
                      ((1->num)->complex)#((1->num)->complex)->bool`]
        LAURENT_ORD_MUL) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_1; RING_NEG; RING_MUL_LNEG;
                   RING_MUL_RNEG; RING_NEG_NEG; RING_MUL_LID] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier (laurent_field complex_ring) /\ ~(y = ring_0
         (laurent_field complex_ring))
          ==> laurent_ord complex_ring (ring_neg (laurent_field complex_ring) y)
              =
              laurent_ord complex_ring y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_neg (laurent_field complex_ring) y = ring_mul
          (laurent_field complex_ring) (ring_neg (laurent_field complex_ring)
          (ring_1 (laurent_field complex_ring))) y`
      SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
                        ALL_TAC] THEN
      ASM_SIMP_TAC[LAURENT_ORD_MUL; FIELD_COMPLEX_RING; RING_1; RING_NEG] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_1; RING_NEG; RING_ADD; RING_MUL; INT_LE_REFL] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_0];
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_CASES_TAC `x = ring_0 (laurent_field complex_ring)` THEN
      ASM_SIMP_TAC[RING_NEG_0; RING_NEG_EQ_0];
      MAP_EVERY X_GEN_TAC [`x:((1->num)->complex)#((1->num)->complex)->bool`;
          `y:((1->num)->complex)#((1->num)->complex)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_CASES_TAC `x = ring_0 (laurent_field complex_ring)` THEN
          ASM_SIMP_TAC[RING_ADD_LZERO] THEN
      ASM_CASES_TAC `y = ring_0 (laurent_field complex_ring)` THEN
          ASM_SIMP_TAC[RING_ADD_RZERO] THEN
      REPEAT DISCH_TAC THEN
      ASM_CASES_TAC `ring_add (laurent_field complex_ring) x y = ring_0
          (laurent_field complex_ring)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`complex_ring`; `x:((1->num)->complex)#((1->num)->complex)
          ->bool`; `y:((1->num)->complex)#((1->num)->complex)->bool`]
          LAURENT_ORD_ADD) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
      MATCH_MP_TAC INT_LE_TRANS THEN
      EXISTS_TAC `min (laurent_ord complex_ring x) (laurent_ord complex_ring y)`
          THEN
      ASM_REWRITE_TAC[INT_LE_MIN];
      MAP_EVERY X_GEN_TAC [`x:((1->num)->complex)#((1->num)->complex)->bool`;
          `y:((1->num)->complex)#((1->num)->complex)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_CASES_TAC `x = ring_0 (laurent_field complex_ring)` THEN
          ASM_SIMP_TAC[RING_MUL_LZERO] THEN
      ASM_CASES_TAC `y = ring_0 (laurent_field complex_ring)` THEN
          ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      REPEAT DISCH_TAC THEN
      ASM_CASES_TAC `ring_mul (laurent_field complex_ring) x y = ring_0
          (laurent_field complex_ring)` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LAURENT_ORD_MUL; FIELD_COMPLEX_RING] THEN ASM_INT_ARITH_TAC;
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv (laurent_field complex_ring) x IN ring_carrier
          (laurent_field complex_ring) /\
                    ~(ring_inv (laurent_field complex_ring) x:((1->num)->
                        complex)#((1->num)->complex)->bool
                      = ring_0 (laurent_field complex_ring)) /\
                    ring_mul (laurent_field complex_ring) x (ring_inv
                        (laurent_field complex_ring) x) = ring_1 (laurent_field
                        complex_ring)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_INV_EQ_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`complex_ring`; `x:((1->num)->complex)#
                      ((1->num)->complex)->bool`;
                     `ring_inv (laurent_field complex_ring) x:((1->num)->
                         complex)#
                      ((1->num)->complex)->bool`] LAURENT_ORD_MUL) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN ASM_INT_ARITH_TAC]) in
  let imfo_jnz = prove
   (`!z:complex. z IN upper_halfplane
    ==> ~(eventually (\w. klein_j w - klein_j z = Cx(&0)) (at z)
       )`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o BETA_RULE) THEN
    MP_TAC OPEN_UPPER_HALFPLANE THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - klein_j z`; `upper_halfplane`;
                   `ball(z:complex,min d e) DELETE z`; `z:complex`]
      ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE; LIMPT_DELETE;
                LIMPT_BALL] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_KLEIN_J;
                 HOLOMORPHIC_ON_CONST;
                 ETA_AX; REAL_LT_MIN; CENTRE_IN_CBALL; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ (c ==> F) ==> ~(a /\ b ==> c)`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ball(z:complex,e)` THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[SUBSET; IN_DELETE; IN_BALL; REAL_LT_MIN];
        REWRITE_TAC[IN_DELETE; IN_BALL; REAL_LT_MIN] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_MESON_TAC[DIST_SYM; DIST_POS_LT]];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `ii` th) THEN
      MP_TAC(SPEC `(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` th)) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01; IM_DIV_CX; IM_ADD;
                IM_NEG; IM_CX;
                IM_MUL_II; RE_CX] THEN
    MP_TAC(SPEC `&3:real` SQRT_POS_LT) THEN
    REWRITE_TAC[REAL_ARITH `&0 < &3:real`] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < x ==> &0 < (-- &0 + x) / &2`] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> &0 < (-- &0 + x) / &2`] THEN
    REWRITE_TAC[JINV_RHO_ZERO; JINV_I_1728; COMPLEX_SUB_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]) in
  let imfg_tlb = prove
   (`!(f:complex->complex) (z:complex).
       complex_taylor_laurent f z IN
       {y | y IN ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_TAYLOR_LAURENT] THEN
    ASM_CASES_TAC `complex_taylor_laurent (f:complex->complex) z =
                   ring_0 (laurent_field complex_ring)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `complex_taylor_laurent (f:complex->complex)
        z`]
      LAURENT_ORD) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_TAYLOR_LAURENT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]) in
  let imfg_intv = prove
   (`!(n:num) (e:(((1->num)->complex)#((1->num)->complex)->bool)->
                (((1->num)->complex)#((1->num)->complex)->bool)) (P:complex)
      (y:((1->num)->complex)#((1->num)->complex)->bool).
       ring_homomorphism
         (x0_function_field_full complex_ring n,laurent_field complex_ring) e
             /\
       (!c:complex. e (laurent_const complex_ring c) =
                    laurent_const complex_ring c) /\
       e (modular_jq complex_ring) = complex_taylor_laurent klein_j P /\
       integral_element
         (subring_generated (x0_function_field_full complex_ring n)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
          x0_function_field_full complex_ring n) I y
       ==> e y IN {v | v IN ring_carrier (laurent_field complex_ring) /\
                       (v = ring_0 (laurent_field complex_ring) \/
                        &0 <= laurent_ord complex_ring v)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `B = {v:((1->num)->complex)#((1->num)->complex)->bool |
                     v IN ring_carrier (laurent_field complex_ring) /\
                     (v = ring_0 (laurent_field complex_ring) \/
                      &0 <= laurent_ord complex_ring v)}` THEN
    SUBGOAL_THEN `valuation_subring (laurent_field complex_ring) B`
    ASSUME_TAC THENL [EXPAND_TAC "B" THEN ACCEPT_TAC imfg_lvsr; ALL_TAC] THEN
    SUBGOAL_THEN `B subring_of laurent_field complex_ring` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `laurent_field complex_ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`subring_generated (x0_function_field_full complex_ring n)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
      `laurent_field complex_ring`;
      `(e:(((1->num)->complex)#((1->num)->complex)->bool)->
           (((1->num)->complex)#((1->num)->complex)->bool)) o I`;
      `B:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `(e:(((1->num)->complex)#((1->num)->complex)->bool)->
           (((1->num)->complex)#((1->num)->complex)->bool)) y`]
     INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subring_generated (x0_function_field_full complex_ring n)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
        x0_function_field_full complex_ring n) I` ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `x0_function_field_full complex_ring n` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; I_THM] THEN
      SUBGOAL_THEN
       `ring_carrier (subring_generated (x0_function_field_full complex_ring n)
          (ring_carrier (x0_function_field_full complex_ring n) INTER
           (modular_jq complex_ring INSERT
            IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))))
        SUBSET {a | a IN ring_carrier (x0_function_field_full complex_ring n) /\
                    (e:(((1->num)->complex)#((1->num)->complex)->bool)->
                       (((1->num)->complex)#((1->num)->complex)->bool)) a IN B}`
      MP_TAC THENL
       [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
          X_GEN_TAC `a:((1->num)->complex)#((1->num)->complex)->bool` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]
              THEN
          DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
            (X_CHOOSE_THEN `c:complex` (SUBST1_TAC o CONJUNCT1))) THEN
          ASM_REWRITE_TAC[] THENL
           [MP_TAC(ISPECL [`klein_j`; `P:complex`] imfg_tlb) THEN
            ASM_REWRITE_TAC[];
            MP_TAC(ISPECL [`\w:complex. (c:complex)`; `P:complex`] imfg_tlb)
                THEN
            ASM_REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST]];
          MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_PREIMAGE THEN
          EXISTS_TAC `laurent_field complex_ring` THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[GSYM SUBRING_GENERATED_RESTRICT] THEN SET_TAC[]];
      MATCH_MP_TAC(ISPECL
       [`subring_generated (x0_function_field_full complex_ring n)
           (modular_jq complex_ring INSERT
            IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
        `x0_function_field_full complex_ring n`;
        `laurent_field complex_ring`;
        `I:(((1->num)->complex)#((1->num)->complex)->bool)->
             (((1->num)->complex)#((1->num)->complex)->bool)`;
        `e:(((1->num)->complex)#((1->num)->complex)->bool)->
             (((1->num)->complex)#((1->num)->complex)->bool)`;
        `y:((1->num)->complex)#((1->num)->complex)->bool`]
       INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]]) in
  let imfg_dfac = prove
   (`!(z:complex) (m:num) (g:complex->complex) (r:real).
       0 < m /\ &0 < r /\ g holomorphic_on ball(z,r) /\
       (!w:complex. w IN ball(z,r)
        ==> klein_j w - klein_j z = (w - z) pow m * g w)
       ==> !w:complex. w IN ball(z,r)
             ==> complex_derivative klein_j w / (Cx(&2) * Cx pi * ii) =
                 (w - z) pow (m - 1) *
                 ((Cx(&m) * g w + (w - z) * complex_derivative g w) /
                  (Cx(&2) * Cx pi * ii))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "F")))) THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(klein_j has_complex_derivative
       (Cx(&0) + ((w - z) pow m * complex_derivative g w +
                  (Cx(&m) * (w - z) pow (m - 1)) * (g:complex->complex) w)))
      (at w)`
    (SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\u:complex. klein_j z + (u - z) pow m * (g:complex->complex) u`;
        `ball(z:complex,r)`] THEN
      ASM_REWRITE_TAC[OPEN_BALL] THEN CONJ_TAC THENL
       [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
        USE_THEN "F" (MP_TAC o C MP (ASSUME `u IN ball(z:complex,r)`) o
                      SPEC `u:complex`) THEN
        CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN CONJ_TAC THENL
         [COMPLEX_DIFF_TAC THEN
          REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_MUL_RID; COMPLEX_MUL_LID];
          REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
          EXISTS_TAC `ball(z:complex,r)` THEN ASM_REWRITE_TAC[OPEN_BALL]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?k:num. m = k + 1` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `m - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `((k:num) + 1) - 1 = k`; COMPLEX_POW_ADD;
                COMPLEX_POW_1; complex_div] THEN
    CONV_TAC COMPLEX_RING) in
  let imfg_dord = prove
   (`!z:complex. z IN upper_halfplane
       ==> (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))
             analytic_on {z} /\
           ~(eventually
             (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii) =
                             Cx(&0)) (at z)) /\
           analytic_order (\w. complex_derivative klein_j w /
                               (Cx(&2) * Cx pi * ii)) z + 1 =
           analytic_order (\w. klein_j w - klein_j z) z`,
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(&2) * Cx pi * ii = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ; REAL_OF_NUM_EQ;
         ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\w. klein_j w - klein_j z) analytic_on {z}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_SUB;
                   HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - klein_j z`; `z:complex`]
      ANALYTIC_ORDER_FACTOR) THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - klein_j z`; `z:complex`]
      ANALYTIC_ORDER_POS) THEN
    ASM_SIMP_TAC[imfo_jnz; COMPLEX_SUB_REFL] THEN
    ABBREV_TAC `m = analytic_order (\w. klein_j w - klein_j z) z` THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
      (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`z:complex`; `m:num`; `g:complex->complex`; `r:real`]
      imfg_dfac) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\w:complex. (Cx(&m) * g w + (w - z) * complex_derivative g w) /
                   (Cx(&2) * Cx pi * ii)) holomorphic_on ball(z,r)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                   HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((Cx(&m) * g z + (z - z) * complex_derivative g z) /
        (Cx(&2) * Cx pi * ii) = Cx(&0))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                   COMPLEX_DIV_EQ_0; COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ;
                   CENTRE_IN_BALL; LE_1; ARITH_RULE `0 < m ==> ~(m = 0)`];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UPPER_HALFPLANE;
          HOLOMORPHIC_ON_KLEIN_J;
                   HOLOMORPHIC_ON_CONST; ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\w:complex. (Cx(&m) * g w + (w - z) * complex_derivative g w) /
                     (Cx(&2) * Cx pi * ii)`; `z:complex`]
       ANALYTIC_AT_EVENTUALLY_NONZERO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
        EXISTS_TAC `ball(z:complex,r)` THEN
        ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; CENTRE_IN_BALL];
        DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
      SUBGOAL_THEN `eventually (\w:complex. F) (at z)` MP_TAC THENL
       [MATCH_MP_TAC EVENTUALLY_MONO THEN
        EXISTS_TAC
         `\w:complex. (complex_derivative klein_j w / (Cx(&2) * Cx pi * ii) =
                       Cx(&0) /\
                       ~((Cx(&m) * g w + (w - z) * complex_derivative g w) /
                         (Cx(&2) * Cx pi * ii) = Cx(&0))) /\
                      ~(w = z) /\ w IN ball(z,r)` THEN
        CONJ_TAC THENL
         [X_GEN_TAC `w:complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
          UNDISCH_TAC
           `complex_derivative klein_j w / (Cx(&2) * Cx pi * ii) = Cx(&0)` THEN
          ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0];
          REWRITE_TAC[EVENTUALLY_AND] THEN
          ASM_REWRITE_TAC[EVENTUALLY_AT_NE] THEN
          MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `r:real` THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `analytic_order (\w. complex_derivative klein_j w /
                          (Cx(&2) * Cx pi * ii)) z = m - 1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ORDER_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`\w:complex. (Cx(&m) * g w + (w - z) * complex_derivative g w) /
                     (Cx(&2) * Cx pi * ii)`; `r:real`] THEN
      ASM_SIMP_TAC[];
      ASM_ARITH_TAC]) in
  let imfg_tord = prove
   (`!(P:complex) (c:complex).
       P IN upper_halfplane
       ==> ~(complex_taylor_laurent (\w. klein_j w - c) P =
             ring_0 (laurent_field complex_ring)) /\
           laurent_ord complex_ring
               (complex_taylor_laurent (\w. klein_j w - c) P)
               =
           (if klein_j P =
            c then &(analytic_order (\w. klein_j w - klein_j P) P)
            else &0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\w. klein_j w - c) analytic_on {P}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_SUB;
                   HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_ORD THEN ASM_SIMP_TAC[imfo_jnz];
      ALL_TAC] THEN
    SUBGOAL_THEN `eventually (\w. ~(klein_j w - c = Cx(&0))) (at P)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\w:complex. klein_j w - c`; `P:complex`]
        ANALYTIC_AT_EVENTUALLY_NONZERO) THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(eventually (\w. klein_j w - c = Cx(&0)) (at P))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `eventually (\w:complex. F) (at P)` MP_TAC THENL
       [MATCH_MP_TAC EVENTUALLY_MONO THEN
        EXISTS_TAC `\w:complex. ~(klein_j w - c = Cx(&0)) /\
            klein_j w - c = Cx(&0)`
            THEN
        CONJ_TAC THENL
         [REWRITE_TAC[] THEN MESON_TAC[];
          REWRITE_TAC[EVENTUALLY_AND] THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - c`; `P:complex`]
      COMPLEX_TAYLOR_LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC ANALYTIC_ORDER_UNIQUE THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [analytic_on]) THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`\w:complex. klein_j w - c`; `r:real`] THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_SUB_0]) in
  let imfg_ordint = prove
   (`!(n:num) (e:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
       complex)#((1->num)->complex)->bool)) (P:complex) (x:((1->num)->complex)#
       ((1->num)->complex)->bool).
       P IN upper_halfplane /\
       ring_homomorphism (x0_function_field_full complex_ring n,laurent_field
           complex_ring) e /\
       (!c:complex. e (laurent_const complex_ring c) =
                    laurent_const complex_ring c) /\
       e (modular_jq complex_ring) = complex_taylor_laurent klein_j P /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\
           ~(x = ring_0
           (x0_function_field_full complex_ring n)) /\
       integral_element (subring_generated (x0_function_field_full complex_ring
           n)
    (modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
         x0_function_field_full complex_ring n) I
        (ring_mul (x0_function_field_full complex_ring n)
    (ring_mul (x0_function_field_full complex_ring n) (ring_pow
        (x0_function_field_full complex_ring n) x 6)
      (ring_pow (x0_function_field_full complex_ring n) (modular_jq
          complex_ring) 4))
    (ring_pow (x0_function_field_full complex_ring n)
      (ring_sub (x0_function_field_full complex_ring n) (modular_jq
          complex_ring)
        (laurent_const complex_ring (Cx(&1728)))) 3))
       ==> ~(e x = ring_0 (laurent_field complex_ring)) /\
           &0 <= laurent_ord complex_ring
                  (ring_mul (laurent_field complex_ring) (e x)
                    (complex_taylor_laurent (\w. complex_derivative klein_j w /
                        (Cx(&2) * Cx pi * ii)) P))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (laurent_field complex_ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier
        (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:complex. laurent_const complex_ring c IN ring_carrier
         (x0_function_field_full complex_ring n)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; field_extension; ring_monomorphism;
                  ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN `(e:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)
        ->complex)#((1->num)->complex)->bool)) x IN ring_carrier (laurent_field
        complex_ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> try rand(concl th) = `(e:(((1->num)->complex)#((1->num)
            ->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`
            with _ -> false)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((e:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)) x = ring_0 (laurent_field
        complex_ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x:((1->num)->complex)#((1->num)->complex)->
         bool = ring_0 (x0_function_field_full complex_ring n))` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`x0_function_field_full complex_ring n`; `laurent_field
          complex_ring`; `(e:(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))`]
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `complex_taylor_laurent (\w. klein_j w - Cx(&1728)) P = ring_sub
         (laurent_field complex_ring) (complex_taylor_laurent klein_j P)
        (laurent_const complex_ring (Cx(&1728)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_sub; ring_sub] THEN
      MP_TAC(ISPECL
             [`klein_j`; `\w:complex. --Cx(&1728)`; `upper_halfplane`;
              `P:complex`]
        COMPLEX_TAYLOR_LAURENT_ADD) THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J;
                      HOLOMORPHIC_ON_CONST] THEN
      REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `Cx(&1728)` o MATCH_MP RING_HOMOMORPHISM_NEG)
          THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(SPECL [`P:complex`; `Cx(&0)`] imfg_tord) THEN
    MP_TAC(SPECL [`P:complex`; `Cx(&1728)`] imfg_tord) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; ETA_AX] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(SPEC `P:complex` imfg_dord) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
           [`(\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))`;
        `P:complex`] COMPLEX_TAYLOR_LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `d =
        analytic_order (\w. complex_derivative klein_j w / (Cx(&2) * Cx
        pi * ii)) P` THEN
    UNDISCH_TAC `d + 1 = analytic_order (\w. klein_j w - klein_j P) P` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(SPECL [`n:num`; `(e:(((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool))`; `P:complex`;
        `ring_mul (x0_function_field_full complex_ring n)
    (ring_mul (x0_function_field_full complex_ring n) (ring_pow
        (x0_function_field_full complex_ring n) x 6)
      (ring_pow (x0_function_field_full complex_ring n) (modular_jq
          complex_ring) 4))
    (ring_pow (x0_function_field_full complex_ring n)
      (ring_sub (x0_function_field_full complex_ring n) (modular_jq
          complex_ring)
        (laurent_const complex_ring (Cx(&1728)))) 3)`] imfg_intv) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `(e:(((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool))` with _ ->
          false)
      then ASM_SIMP_TAC(map (fun t -> MATCH_MP t th)
             [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
              RING_HOMOMORPHISM_SUB] @ [RING_MUL; RING_POW; RING_SUB])
      else NO_TAC) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 LAURENT_ORD_MUL; LAURENT_ORD_POW; RING_MUL; RING_POW; RING_SUB;
                 COMPLEX_TAYLOR_LAURENT; FIELD_COMPLEX_RING; ARITH_EQ] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    MP_TAC(SPEC `d:num` INT_POS) THEN
    ASM_CASES_TAC `klein_j P = Cx(&0)` THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC) in
  let imfg_quot = prove
   (`!(n:num) (x:((1->num)->complex)#((1->num)->complex)->bool).
       ~(n = 0) /\ x IN ring_carrier (x0_function_field_full complex_ring n)
       ==> ?a b. a IN ring_carrier
                   (subring_generated (laurent_field complex_ring)
                     (IMAGE (laurent_const complex_ring)
                        (ring_carrier complex_ring) UNION
                      {modular_jq complex_ring,
                       laurent_qexpand complex_ring n (modular_jq complex_ring)
                           })) /\
                 b IN ring_carrier
                   (subring_generated (laurent_field complex_ring)
                     (IMAGE (laurent_const complex_ring)
                        (ring_carrier complex_ring) UNION
                      {modular_jq complex_ring,
                       laurent_qexpand complex_ring n (modular_jq complex_ring)
                           })) /\
                 ~(b = ring_0 (laurent_field complex_ring)) /\
                 ring_div (laurent_field complex_ring) a b = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(n = 0)`)) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_QUOTIENTS THEN ASM_REWRITE_TAC[]) in
  let imfg_tloc = prove
   (`!(f:complex->complex) (g:complex->complex) (s:complex->bool) (z:complex).
       open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s /\
       (!w. w IN s ==> f w = g w)
       ==> complex_taylor_laurent f z = complex_taylor_laurent g z`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `complex_ring` LAURENT_COEFF_EQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT] THEN
    X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[]) in
  let imfg_c0 = prove
   (`!(k:complex->complex) (z:complex).
       laurent_coeff complex_ring (&0) (complex_taylor_laurent k z) = k z`,
    REWRITE_TAC[COMPLEX_TAYLOR_LAURENT; INT_LE_REFL; NUM_OF_INT_OF_NUM;
                higher_complex_derivative; FACT; COMPLEX_DIV_1]) in
  let imfg_tnz = prove
   (`!(f:complex->complex) (z:complex).
       f analytic_on {z} /\
       ~(complex_taylor_laurent f z = ring_0 (laurent_field complex_ring))
       ==> ~(eventually (\w. f w = Cx(&0)) (at z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(complex_taylor_laurent (f:complex->complex) z =
        ring_0 (laurent_field complex_ring))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:complex->complex) z = Cx(&0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:complex->complex`; `\w:complex. Cx(&0)`; `z:complex`]
        ANALYTIC_AT_EVENTUALLY_EQ_AT) THEN
      ASM_REWRITE_TAC[ANALYTIC_ON_CONST];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [analytic_on]) THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `eventually (\w. (f:complex->complex) w = Cx(&0)) (at z)` THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:complex->complex`; `\w:complex. Cx(&0)`;
                   `ball(z:complex,min r d)`; `z:complex`] imfg_tloc) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_MIN;
                      HOLOMORPHIC_ON_CONST] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `ball(z:complex,r)`
           THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET; IN_BALL; REAL_LT_MIN];
        X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
        STRIP_TAC THEN ASM_CASES_TAC `w:complex = z` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_MESON_TAC[DIST_SYM; DIST_POS_LT]];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST] THEN
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES]]) in
  let imfg_locx = prove
   (`!(fl:complex->(((1->num)->complex)#((1->num)->complex)->bool))
       (pu:complex->complex) (pb:complex->complex).
       pu holomorphic_on upper_halfplane /\
           pb holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane
            ==> fl z IN ring_carrier (laurent_field complex_ring) /\
                ~(fl z = ring_0 (laurent_field complex_ring)) /\
                &0 <= laurent_ord complex_ring (fl z) /\
                ~(complex_taylor_laurent pb z = ring_0 (laurent_field
                    complex_ring)) /\
                ring_mul (laurent_field complex_ring) (fl z)
                    (complex_taylor_laurent pb z) =
                complex_taylor_laurent pu z)
       ==> ?f:complex->complex.
             f holomorphic_on upper_halfplane /\
             !z. z IN upper_halfplane ==> fl z = complex_taylor_laurent f z`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))) THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (laurent_field complex_ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!P:complex. P IN upper_halfplane
          ==> ?(k:complex->complex) r. &0 < r /\
              ball(P,r) SUBSET upper_halfplane /\
                k holomorphic_on ball(P,r) /\
                !w. w IN ball(P,r) ==> (fl:complex->(((1->num)->complex)#((1->
                    num)->complex)->bool)) w = complex_taylor_laurent k w`
    (LABEL_TAC "C") THENL
     [X_GEN_TAC `P:complex` THEN DISCH_TAC THEN
      USE_THEN "H"
      (MP_TAC o C MP (ASSUME `P IN upper_halfplane`) o SPEC `P:complex`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(pu:complex->complex) analytic_on {P} /\
                    (pb:complex->complex) analytic_on {P}` STRIP_ASSUME_TAC
                        THENL
       [CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(complex_taylor_laurent (pu:complex->complex) P =
                      ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_mul (laurent_field complex_ring) ((fl:complex->(((1->
           num)->complex)#((1->num)->complex)->bool)) P) (complex_taylor_laurent
           pb P) =
                     complex_taylor_laurent pu P` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; COMPLEX_TAYLOR_LAURENT];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`pu:complex->complex`; `P:complex`] imfg_tnz) THEN
      MP_TAC(ISPECL [`pb:complex->complex`; `P:complex`] imfg_tnz) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`pu:complex->complex`; `P:complex`]
        COMPLEX_TAYLOR_LAURENT_ORD) THEN
      MP_TAC(ISPECL [`pb:complex->complex`; `P:complex`]
        COMPLEX_TAYLOR_LAURENT_ORD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `(fl:complex->(((1->num)->complex)#((1->
          num)->complex)->bool)) P`;
                     `complex_taylor_laurent (pb:complex->complex) P`]
        LAURENT_ORD_MUL) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `analytic_order (pb:complex->complex) P <=
                    analytic_order (pu:complex->complex) P` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`pu:complex->complex`; `pb:complex->complex`; `P:complex`]
        imfg_kfac) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:complex->complex`
        (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
      MP_TAC(REWRITE_RULE[OPEN_CONTAINS_BALL] OPEN_UPPER_HALFPLANE) THEN
      DISCH_THEN(MP_TAC o SPEC `P:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`k:complex->complex`; `min (r:real) d`] THEN
      SUBGOAL_THEN `ball(P:complex,min r d) SUBSET ball(P,r) /\
                    ball(P:complex,min r d) SUBSET ball(P,d)`
      STRIP_ASSUME_TAC THENL
       [SIMP_TAC[SUBSET; IN_BALL; REAL_LT_MIN]; ALL_TAC] THEN
      SUBGOAL_THEN `ball(P:complex,min r d) SUBSET
          upper_halfplane` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
      [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "H"
      (MP_TAC o C MP (ASSUME `w IN upper_halfplane`) o SPEC `w:complex`) THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(ISPEC `laurent_field complex_ring`
          INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
      EXISTS_TAC `complex_taylor_laurent (pb:complex->complex) w` THEN
      ASM_REWRITE_TAC[COMPLEX_TAYLOR_LAURENT] THEN
      MP_TAC(ISPECL [`k:complex->complex`; `pb:complex->complex`;
                     `ball(P:complex,min r d)`; `w:complex`]
        COMPLEX_TAYLOR_LAURENT_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[OPEN_BALL] THEN
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC imfg_tloc THEN EXISTS_TAC `ball(P:complex,min r d)` THEN
      ASM_REWRITE_TAC[OPEN_BALL] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET];
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; ETA_AX];
        ASM_MESON_TAC[SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P:complex. P IN upper_halfplane
          ==> ?r. &0 < r /\
                  (\z. laurent_coeff complex_ring (&0) ((fl:complex->(((1->num)
                      ->complex)#((1->num)->complex)->bool)) z))
                    holomorphic_on ball(P,r) /\
                  (fl:complex->(((1->num)->complex)#((1->num)->complex)->bool))
                      P = complex_taylor_laurent
                           (\z. laurent_coeff complex_ring (&0) ((fl:complex->
                               (((1->num)->complex)#((1->num)->complex)->bool))
                               z)) P`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:complex` THEN DISCH_TAC THEN
      USE_THEN "C"
      (MP_TAC o C MP (ASSUME `P IN upper_halfplane`) o SPEC `P:complex`) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:complex->complex`
        (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `r:real` THEN
      SUBGOAL_THEN `(\z. laurent_coeff complex_ring (&0) ((fl:complex->(((1->
          num)->complex)#((1->num)->complex)->bool)) z))
                      holomorphic_on ball(P,r)` ASSUME_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
        EXISTS_TAC `k:complex->complex` THEN ASM_SIMP_TAC[imfg_c0];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CENTRE_IN_BALL] THEN
      MATCH_MP_TAC imfg_tloc THEN EXISTS_TAC `ball(P:complex,r)` THEN
      ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; imfg_c0];
      ALL_TAC] THEN
    EXISTS_TAC `\z:complex. laurent_coeff complex_ring (&0) ((fl:complex->(((1->
        num)->complex)#((1->num)->complex)->bool)) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN REWRITE_TAC[analytic_on] THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]]) in
  let imfg_djinv = prove
   (`!(A:mat2) (z:complex). A IN group_carrier modular_group /\
    z IN upper_halfplane
       ==> complex_derivative klein_j (fractional_linear A z) =
           automorphy_factor A z pow 2 * complex_derivative klein_j z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC]
         THEN
    SUBGOAL_THEN `fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `!w:complex. w IN upper_halfplane
        ==> (klein_j has_complex_derivative complex_derivative klein_j w)
            (at w)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE]
         THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fractional_linear A`; `klein_j`;
      `Cx(real_of_int(ring_matrix_det integer_ring A)) /
          automorphy_factor A z pow 2`;
      `complex_derivative klein_j (fractional_linear A z)`; `z:complex`]
          COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`klein_j o fractional_linear A`; `klein_j`;
      `complex_derivative klein_j (fractional_linear A z) *
       Cx(real_of_int(ring_matrix_det integer_ring A)) /
           automorphy_factor A z pow 2`; `upper_halfplane`; `z:complex`]
      HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; o_THM; KLEIN_J_FRACTIONAL_LINEAR] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`klein_j`; `z:complex`;
      `complex_derivative klein_j (fractional_linear A z) *
       Cx(real_of_int(ring_matrix_det integer_ring A)) /
           automorphy_factor A z pow 2`;
      `complex_derivative klein_j z`] COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SL2Z_DET; int_of_num_th] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `~(automorphy_factor A z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  let imfg_inv = prove
   (`!(n:num) (f:complex->complex) (pa:complex->complex) (pb:complex->complex).
       f holomorphic_on upper_halfplane /\ pb holomorphic_on upper_halfplane /\
       (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> pa (fractional_linear A z) = pa z) /\
       (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> pb (fractional_linear A z) = pb z) /\
       (!z. z IN upper_halfplane
            ==> f z * pb z =
                pa z * complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)) /\
       (?z0:complex. z0 IN upper_halfplane /\ ~(pb z0 = Cx(&0)))
       ==> !(A:mat2) (z:complex). A IN congruence_subgroup_0 n /\
           z IN upper_halfplane
                 ==> f (fractional_linear A z) =
                     automorphy_factor A z pow 2 * f z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `A:mat2` THEN
    ASM_CASES_TAC `(A:mat2) IN congruence_subgroup_0 n` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` GAMMA0_SUBSET_SL2Z) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `A:mat2`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`\w:complex. f (fractional_linear A w) -
            automorphy_factor A w pow 2 * f w`;
                   `pb:complex->complex`; `upper_halfplane`]
                   HOLOMORPHIC_MUL_EQ_0) THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MOEBIUS_COMPOSE THEN
          ASM_SIMP_TAC[SL2Z_DET_POS];
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
               REWRITE_TAC[HOLOMORPHIC_ON_JFAC];
            ASM_REWRITE_TAC[ETA_AX]]];
        ALL_TAC] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `fractional_linear A w IN upper_halfplane` ASSUME_TAC THENL
       [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
      MP_TAC(SPECL [`A:mat2`; `w:complex`] imfg_djinv) THEN
      UNDISCH_TAC `!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
                    ==> (pa:complex->complex) (fractional_linear A z) =
                        pa z` THEN
      DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `w:complex`]) THEN
      UNDISCH_TAC `!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
                    ==> (pb:complex->complex) (fractional_linear A z) =
                        pb z` THEN
      DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `w:complex`]) THEN
      UNDISCH_TAC `!z. z IN upper_halfplane
            ==> (f:complex->complex) z * (pb:complex->complex) z =
                (pa:complex->complex) z * complex_derivative klein_j z /
                (Cx(&2) * Cx pi * ii)` THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `w:complex` th) THEN
                           MP_TAC(SPEC `fractional_linear A w` th)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[] THEN STRIP_TAC THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `z IN upper_halfplane`) o SPEC
                      `z:complex`) THEN
        CONV_TAC COMPLEX_RING;
        UNDISCH_TAC `~((pb:complex->complex) z0 = Cx(&0))` THEN
            ASM_SIMP_TAC[]]]) in
  let imfg_nz = prove
   (`!(pb:complex->complex) (z:complex).
       pb holomorphic_on upper_halfplane /\ z IN upper_halfplane /\
       ~(complex_taylor_laurent pb z = ring_0 (laurent_field complex_ring))
       ==> ?z0:complex. z0 IN upper_halfplane /\ ~(pb z0 = Cx(&0))`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `!z0:complex. z0 IN upper_halfplane
        ==> (pb:complex->complex) z0 = Cx(&0)`
    THENL
     [MATCH_MP_TAC(TAUT `F ==> p`) THEN
      UNDISCH_TAC `~(complex_taylor_laurent (pb:complex->complex) z =
                     ring_0 (laurent_field complex_ring))` THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `complex_taylor_laurent (\w:complex. Cx(&0)) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC imfg_tloc THEN EXISTS_TAC `upper_halfplane` THEN
        ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_CONST];
        REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST] THEN
        MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
        REWRITE_TAC[FIELD_COMPLEX_RING] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES]];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      REWRITE_TAC[]]) in
  let imfg_hol = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism (x0_function_field_full complex_ring n,
              laurent_field complex_ring) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z /\
              emb z (laurent_qexpand complex_ring n (modular_jq complex_ring))
                  =
              complex_taylor_laurent (\w:complex. klein_j(Cx(&n) * w)) z) /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\
           ~(x = ring_0
           (x0_function_field_full complex_ring n)) /\
       integral_element (subring_generated (x0_function_field_full complex_ring
           n)
    (modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
         x0_function_field_full complex_ring n) I
        (ring_mul (x0_function_field_full complex_ring n)
    (ring_mul (x0_function_field_full complex_ring n) (ring_pow
        (x0_function_field_full complex_ring n) x 6)
      (ring_pow (x0_function_field_full complex_ring n) (modular_jq
          complex_ring) 4))
    (ring_pow (x0_function_field_full complex_ring n)
      (ring_sub (x0_function_field_full complex_ring n) (modular_jq
          complex_ring)
        (laurent_const complex_ring (Cx(&1728)))) 3))
       ==> ?f:complex->complex.
             f holomorphic_on upper_halfplane /\
             (!z. z IN upper_halfplane
                 ==> ring_mul (laurent_field complex_ring) (emb z x)
                     (complex_taylor_laurent
                      (\w. complex_derivative klein_j w /
                     (Cx(&2) * Cx pi * ii)) z) =
                     complex_taylor_laurent f z) /\
             (!(A:mat2) (z:complex). A IN congruence_subgroup_0 n /\
              z IN upper_halfplane
                 ==> f (fractional_linear A z) =
                     automorphy_factor A z pow 2 * f z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E")
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (laurent_field complex_ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `x:((1->num)->complex)#((1->num)->complex)->bool`]
        imfg_quot) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:((1->num)->complex)#((1->num)->complex)->bool`
        (X_CHOOSE_THEN `b:((1->num)->complex)#((1->num)->complex)->bool`
        STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`]
        imfg_sub) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `a:((1->num)->complex)#((1->num)->complex)
        ->bool` th) THEN MP_TAC(SPEC `b:((1->num)->complex)#((1->num)->complex)
        ->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `pb:complex->complex` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `pa:complex->complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `a IN ring_carrier (laurent_field complex_ring) /\ b IN
        ring_carrier (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)
          THEN
      EXISTS_TAC `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
          UNION
                      {modular_jq complex_ring,
                       laurent_qexpand complex_ring n (modular_jq complex_ring)
                           }` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (x0_function_field_full complex_ring n) x b = a /\
        ring_0 (x0_function_field_full complex_ring n) = ring_0 (laurent_field
        complex_ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(n = 0)`)] THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
      UNDISCH_TAC `ring_div (laurent_field complex_ring) a b = (x:((1->num)->
          complex)#((1->num)->complex)->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:complex. z IN upper_halfplane
          ==> ~(complex_taylor_laurent pb z = ring_0 (laurent_field
              complex_ring)) /\
              ring_mul (laurent_field complex_ring) ((emb:complex->(((1->num)->
                  complex)#((1->num)->complex)->bool)->(((1->num)->complex)#
                  ((1->num)->complex)->bool)) z x)
                      (complex_taylor_laurent pb z)
                  =
              complex_taylor_laurent pa z`
    (LABEL_TAC "P1") THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z IN upper_halfplane`) o SPEC `z:complex`) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`x0_function_field_full complex_ring n`; `laurent_field
          complex_ring`; `(emb:complex->(((1->num)->complex)#((1->num)->complex)
          ->bool)->(((1->num)->complex)#((1->num)->complex)->bool)) z`]
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o C MP (ASSUME `z IN upper_halfplane`) o
          SPEC `z:complex` o check (fun th -> try
            can (find_term ((=) `pb:complex->complex`)) (concl th) &&
            is_forall (concl th) with _ -> false)) THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
          try rand(concl th) = `(emb:complex->(((1->num)->complex)#((1->num)->
              complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))
              z` with _ -> false)) THEN
        DISCH_TAC THEN UNDISCH_TAC `~(b:((1->num)->complex)#((1->num)->complex)
            ->bool = ring_0 (laurent_field complex_ring))` THEN REWRITE_TAC[]
            THEN
        SUBGOAL_THEN `b:((1->num)->complex)#((1->num)->complex)->bool = ring_0
            (x0_function_field_full complex_ring n)`
          (fun th -> REWRITE_TAC[th] THEN FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `(emb:complex->(((1->num)->
              complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
              num)->complex)->bool)) z`)) (concl th))) THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[RING_0];
          TRANS_TAC EQ_TRANS `ring_0 (laurent_field complex_ring)` THEN CONJ_TAC
              THENL
           [FIRST_ASSUM ACCEPT_TAC; CONV_TAC SYM_CONV THEN FIRST_ASSUM
               ACCEPT_TAC]];
        FIRST_ASSUM(MP_TAC o SPECL [`x:((1->num)->complex)#((1->num)->complex)->
            bool`; `b:((1->num)->complex)#((1->num)->complex)->bool`] o
          MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z:complex. ring_mul (laurent_field complex_ring) ((emb:complex->(((1->
         num)->complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
         num)->complex)->bool)) z x) (complex_taylor_laurent (\w.
         complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) z)`;
      `\w:complex. (pa:complex->complex) w *
                   (complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))`;
      `pb:complex->complex`] imfg_locx) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))
        holomorphic_on upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UPPER_HALFPLANE;
               HOLOMORPHIC_ON_KLEIN_J;
               HOLOMORPHIC_ON_CONST; ETA_AX] THEN
      REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ; REAL_OF_NUM_EQ;
          ARITH_EQ];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[ETA_AX];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z IN upper_halfplane`) o SPEC `z:complex`) THEN
      STRIP_TAC THEN
      USE_THEN "P1"
      (MP_TAC o C MP (ASSUME `z IN upper_halfplane`) o SPEC `z:complex`) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)) z`;
          `z:complex`; `x:((1->num)->complex)#((1->num)->complex)->bool`]
          imfg_ordint) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPEC `z:complex` imfg_dord) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
          THEN
      MP_TAC(ISPECL
             [`(\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))`;
          `z:complex`] COMPLEX_TAYLOR_LAURENT_ORD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(emb:complex->(((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)) z x IN
          ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]
           o
          check (fun th -> try rand(concl th) = `(emb:complex->(((1->num)->
              complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
              num)->complex)->bool)) z` with _ -> false)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; COMPLEX_TAYLOR_LAURENT; INTEGRAL_DOMAIN_MUL_EQ_0]
          THEN
      MP_TAC(ISPECL
             [`pa:complex->complex`; `(\w. complex_derivative klein_j w /
          (Cx(&2) * Cx pi * ii))`; `upper_halfplane`; `z:complex`]
        COMPLEX_TAYLOR_LAURENT_MUL) THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> try
        rand(concl th) = `complex_taylor_laurent pa z` with _ -> false)) THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_MUL; COMPLEX_TAYLOR_LAURENT];
      DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC imfg_inv THEN EXISTS_TAC `pa:complex->complex` THEN
      EXISTS_TAC `pb:complex->complex` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC
          THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(emb:complex->(((1->num)->complex)#((1->num)->complex)->
            bool)->(((1->num)->complex)#((1->num)->complex)->bool)) z x IN
            ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
         [USE_THEN "E"
          (MP_TAC o CONJUNCT1 o C MP (ASSUME `z IN upper_halfplane`) o
            SPEC `z:complex`) THEN
          REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `complex_taylor_laurent (\w:complex. f w * pb w) z =
          complex_taylor_laurent
              (\w:complex. pa w * complex_derivative klein_j w /
            (Cx(&2) * Cx pi * ii)) z` MP_TAC THENL
         [MP_TAC(ISPECL
                 [`f:complex->complex`; `pb:complex->complex`;
                  `upper_halfplane`;
            `z:complex`] COMPLEX_TAYLOR_LAURENT_MUL) THEN
          MP_TAC(ISPECL
                 [`pa:complex->complex`; `(\w. complex_derivative klein_j w
              / (Cx(&2) * Cx pi * ii))`; `upper_halfplane`;
            `z:complex`] COMPLEX_TAYLOR_LAURENT_MUL) THEN
          ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
          REPEAT(DISCH_THEN SUBST1_TAC) THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o C MP (ASSUME `z IN upper_halfplane`)
                        o
            SPEC `z:complex` o check (fun th -> try
              can (find_term ((=) `f:complex->complex`)) (concl th) &&
              is_forall (concl th) with _ -> false)) THEN
          USE_THEN "P1"
          (MP_TAC o CONJUNCT2 o C MP (ASSUME `z IN upper_halfplane`) o
            SPEC `z:complex`) THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          ASM_SIMP_TAC[RING_MUL_AC; RING_MUL; COMPLEX_TAYLOR_LAURENT];
          DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
          REWRITE_TAC[imfg_c0]];
        SUBGOAL_THEN `ii IN upper_halfplane` ASSUME_TAC THENL
         [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]; ALL_TAC] THEN
        MATCH_MP_TAC imfg_nz THEN EXISTS_TAC `ii` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "P1"
        (MP_TAC o C MP (ASSUME `ii IN upper_halfplane`) o SPEC `ii`) THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]) in
  let imfg_qabs = prove
   (`!(A:num->complex) (z:complex).
       (!w:complex. w IN upper_halfplane
          ==> summable (from 0) (\k. A k * nome (&1) w pow k)) /\
       z IN upper_halfplane
       ==> summable (from 0) (\k. lift(norm(A k * nome (&1) z pow k)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`A:num->complex`; `from 0`; `nome (&1) z`;
                   `nome (&1) (z - ii * Cx(Im z / &2))`]
      POWER_SERIES_CONV_IMP_ABSCONV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_SUB; IM_MUL_II; RE_CX] THEN
        UNDISCH_TAC `&0 < Im z` THEN REAL_ARITH_TAC;
        REWRITE_TAC[NORM_NOME; REAL_EXP_MONO_LT; IM_SUB; IM_MUL_II; RE_CX] THEN
        MP_TAC(SPECL [`pi`; `Im z`] REAL_LT_MUL) THEN
        ASM_REWRITE_TAC[PI_POS] THEN REAL_ARITH_TAC];
      DISCH_TAC THEN
      SUBGOAL_THEN `(\k. lift(norm((A:num->complex) k * nome (&1) z pow k))) =
                    lift o (\k. norm(A k * nome (&1) z pow k))` SUBST1_TAC
                        THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_SUMMABLE; REAL_SUMMABLE_COMPLEX] THEN
      ASM_REWRITE_TAC[o_DEF]]) in
  let imfg_qjq = prove
   (`!z:complex. z IN upper_halfplane
       ==> ((\k. laurent_coeff complex_ring (&k - &1) (modular_jq complex_ring)
           *
                 nome (&1) z pow k) sums (nome (&1) z pow 1 * klein_j z)) (from
                     0)`,
    REPEAT STRIP_TAC THEN
    SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING; INT_SUB_ADD; INT_POS;
             NUM_OF_INT_OF_NUM; COMPLEX_RING_OF_INT; COMPLEX_POW_1] THEN
    ASM_SIMP_TAC[MODULAR_JQ_JINV_SUMS]) in
  let imfg_qjn = prove
   (`!(n:num) (z:complex). ~(n = 0) /\ z IN upper_halfplane
       ==> ((\k. laurent_coeff complex_ring (&k - &n)
                   (laurent_qexpand complex_ring n (modular_jq complex_ring)) *
                 nome (&1) z pow k)
            sums (nome (&1) z pow n * klein_j(Cx(&n) * z))) (from 0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `Cx(&n) * z IN upper_halfplane` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `Cx(&n) * z` imfg_qjq) THEN
    ASM_REWRITE_TAC[QNOME_1_CMUL_NUM; COMPLEX_POW_1] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\k:num. laurent_coeff complex_ring (&k - &1)
                              (modular_jq complex_ring) *
                            (nome (&1) z pow n) pow k`;
                   `nome (&1) z pow n * klein_j(Cx(&n) * z)`; `n:num`]
      SUMS_DILATE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    REWRITE_TAC[IN_FROM; LE_0] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`; `modular_jq complex_ring`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    SUBGOAL_THEN `(&n divides &m - &n:int) <=> n divides m` SUBST1_TAC THENL
     [REWRITE_TAC[num_divides] THEN
      MATCH_ACCEPT_TAC(INTEGER_RULE `!a b:int. a divides b - a <=> a divides
          b`);
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN
      SUBGOAL_THEN `(&(n * d) - &n) div &n = &d - &1:int` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_MUL;
                    INT_ARITH `&n * &d - &n:int = &n * (&d - &1)`] THEN
        MATCH_MP_TAC(CONJUNCT2 INT_DIV_MUL) THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ];
        REWRITE_TAC[COMPLEX_POW_POW]];
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO]]) in
  let imfg_s2u = prove
   (`!(c:int->complex) (K:num) (v:complex->complex).
       (!i:int. i < --(&K) ==> c i = Cx(&0)) /\
       (!w:complex. w IN upper_halfplane
          ==> ((\k. c(&k - &K) * nome (&1) w pow k) sums
               (nome (&1) w pow K * v w)) (from 0))
       ==> !z:complex. z IN upper_halfplane
             ==> ((\m:int. c m * nome (&1) (Cx(real_of_int m) * z))
                  family_sums (v z)) (:int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((\k. (c:int->complex)(&k - &K) * nome (&1) z pow k)
       family_sums (nome (&1) z pow K * (v:complex->complex) z)) (from 0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `family_summable (from 0)
           (\k. (c:int->complex)(&k - &K) * nome (&1) z pow k)`
      MP_TAC THENL
       [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
        EXISTS_TAC `\k:num. norm((c:int->complex)(&k - &K) * nome (&1) z pow k)
            ` THEN
        BETA_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_SUMMABLE; o_DEF] THEN
        MP_TAC(ISPECL [`\k:num. (c:int->complex)(&k - &K)`; `z:complex`]
            imfg_qabs) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[summable] THEN
        EXISTS_TAC `nome (&1) w pow K * (v:complex->complex) w` THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(ASSUME_TAC o MATCH_MP USUMS_USUM) THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
        ASM_MESON_TAC[SERIES_UNIQUE]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv(nome (&1) z pow K)` o
                  MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
    SUBGOAL_THEN `~(nome (&1) z pow K = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inv(nome (&1) z pow K) * nome (&1) z pow K * (v:complex->complex) z = v
         z`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(nome (&1) z pow K = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`(:int)`; `IMAGE (\k:num. &k - &K:int) (from 0)`;
                   `\m:int. (c:int->complex) m * nome (&1) (Cx(real_of_int m) *
                       z)`;
                   `(v:complex->complex) z`] FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; IN_FROM; LE_0; NOT_EXISTS_THM]
         THEN
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:int->complex) m = Cx(&0)`
        (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(m + &K)`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
      ASM_CASES_TAC `&0 <= m + &K:int` THENL
       [ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC;
        POP_ASSUM MP_TAC THEN INT_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN from 0 /\ y IN from 0 /\
            (\k:num. &k - &K:int) x = (\k:num. &k - &K:int) y ==> x = y`
    (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THENL
     [REWRITE_TAC[INT_ARITH `a - &K:int = b - &K <=> a = b`; INT_OF_NUM_EQ] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
                  (REWRITE_RULE[IMP_CONJ_ALT] FAMILY_SUMS_EQ))
        THEN
    REWRITE_TAC[IN_FROM; LE_0; o_DEF] THEN X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `nome (&1) (Cx(real_of_int(&k - &K)) * z) * nome (&1) z pow K =
      nome (&1) z pow k`
    MP_TAC THENL
     [REWRITE_TAC[GSYM QNOME_1_CMUL_NUM] THEN
      REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_sub_th; int_of_num_th; CX_SUB] THEN CONV_TAC COMPLEX_RING;
      UNDISCH_TAC `~(nome (&1) z pow K = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD])
          in
  let imfg_ucst = prove
   (`!(c:complex) (z:complex).
       ((\m:int. laurent_coeff complex_ring m
                   (laurent_const complex_ring c) *
                 nome (&1) (Cx(real_of_int m) * z)) family_sums c) (:int)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    MP_TAC(ISPECL [`(:int)`; `{&0:int}`;
                   `\m:int. (if m = &0 then c else Cx(&0)) *
                            nome (&1) (Cx(real_of_int m) * z)`;
                   `c:complex`] FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_SING] THEN
      SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `vsum {&0:int} (\m:int. (if m = &0 then c else Cx(&0)) *
                             nome (&1) (Cx(real_of_int m) * z)) = c`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THENL
     [REWRITE_TAC[VSUM_SING; int_of_num_th; COMPLEX_MUL_LZERO; nome;
                  COMPLEX_DIV_1; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID];
      MATCH_MP_TAC FAMILY_SUMS_FINITE THEN REWRITE_TAC[FINITE_SING]]) in
  let imfg_ujq = prove
   (`!z:complex. z IN upper_halfplane
       ==> ((\m:int. laurent_coeff complex_ring m
                       (modular_jq complex_ring) *
                     nome (&1) (Cx(real_of_int m) * z)) family_sums
                         (klein_j z))
            (:int)`,
    MP_TAC(ISPECL [`\i:int. laurent_coeff complex_ring i (modular_jq
        complex_ring)`;
                   `1`; `klein_j`] imfg_s2u) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      POP_ASSUM MP_TAC THEN UNDISCH_TAC `i < --(&1):int` THEN INT_ARITH_TAC;
      MATCH_ACCEPT_TAC imfg_qjq]) in
  let imfg_ujn = prove
   (`!(n:num) (z:complex). ~(n = 0) /\ z IN upper_halfplane
       ==> ((\m:int. laurent_coeff complex_ring m
                       (laurent_qexpand complex_ring n (modular_jq
                           complex_ring)) *
                     nome (&1) (Cx(real_of_int m) * z))
            family_sums (klein_j(Cx(&n) * z))) (:int)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\i:int. laurent_coeff complex_ring i
                      (laurent_qexpand complex_ring n (modular_jq complex_ring))
                          `;
                   `n:num`; `\w:complex. klein_j(Cx(&n) * w)`] imfg_s2u) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[imfg_qjn]] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`; `modular_jq complex_ring`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o
        REWRITE_RULE[int_divides]) THEN
    SUBGOAL_THEN `(&n * t) div &n = t:int` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2 INT_DIV_MUL) THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&n:int`; `t + &1:int`] INT_LE_MUL) THEN
    ASM_REWRITE_TAC[INT_POS] THEN
    UNDISCH_TAC `&n * t < --(&n):int` THEN INT_ARITH_TAC) in
  let imfg_qser = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism (x0_function_field_full complex_ring n,
              laurent_field complex_ring) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z /\
              emb z (laurent_qexpand complex_ring n (modular_jq complex_ring))
                  =
              complex_taylor_laurent (\w:complex. klein_j(Cx(&n) * w)) z)
       ==> !a:((1->num)->complex)#((1->num)->complex)->bool. a IN ring_carrier
                 (subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n
                         (modular_jq complex_ring)}))
               ==> !z:complex. z IN upper_halfplane
                     ==> ((\m:int. laurent_coeff complex_ring m a *
                       nome (&1) (Cx(real_of_int m) * z))
                          family_sums
                              (laurent_coeff complex_ring (&0) (emb z a)))
                          (:int)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "SUB" (MATCH_MP imfg_sub th) THEN
      ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "H" (CONJUNCT2 th)) THEN
    SUBGOAL_THEN
     `ring_0(x0_function_field_full complex_ring n) = ring_0(laurent_field
         complex_ring) /\ ring_1(x0_function_field_full complex_ring n) =
         ring_1(laurent_field complex_ring) /\
      ring_neg(x0_function_field_full complex_ring n) = ring_neg(laurent_field
          complex_ring) /\ ring_add(x0_function_field_full complex_ring n) =
          ring_add(laurent_field complex_ring) /\
      ring_mul(x0_function_field_full complex_ring n) = ring_mul(laurent_field
          complex_ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_0(subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}))
                         = ring_0(laurent_field complex_ring) /\
                         ring_1(subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}))
                         = ring_1(laurent_field complex_ring) /\
      ring_neg(subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}))
                         = ring_neg(laurent_field complex_ring) /\
                         ring_add(subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}))
                         = ring_add(laurent_field complex_ring) /\
      ring_mul(subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}))
                         = ring_mul(laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV]
      (ISPEC `complex_ring` LAURENT_CONST)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    FIRST_ASSUM(LABEL_TAC "K0" o REWRITE_RULE[COMPLEX_RING_CLAUSES] o
                MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(LABEL_TAC "K1" o REWRITE_RULE[COMPLEX_RING_CLAUSES] o
                MATCH_MP RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`; `modular_jq complex_ring`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)
        THEN
    SUBGOAL_THEN `(IMAGE (laurent_const complex_ring) (ring_carrier
        complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)})
                         SUBSET ring_carrier(laurent_field complex_ring)`
                         ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
         NOT_IN_EMPTY;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:complex. z IN upper_halfplane
        ==> emb z (ring_0(laurent_field complex_ring)) = ring_0(laurent_field
            complex_ring) /\
            emb z (ring_1(laurent_field complex_ring)) = ring_1(laurent_field
                complex_ring) /\
            (!x. x IN ring_carrier(x0_function_field_full complex_ring n) ==>
                emb z x IN ring_carrier(laurent_field complex_ring)) /\
            (!x. x IN ring_carrier(x0_function_field_full complex_ring n)
                 ==> emb z (ring_neg(laurent_field complex_ring) x) =
                     ring_neg(laurent_field complex_ring) (emb z x)) /\
            (!x y. x IN ring_carrier(x0_function_field_full complex_ring n) /\
             y
                IN ring_carrier(x0_function_field_full complex_ring n)
                 ==> emb z (ring_add(laurent_field complex_ring) x y) =
                     ring_add(laurent_field complex_ring) (emb z x) (emb z y)
                         /\
                     emb z (ring_mul(laurent_field complex_ring) x y) =
                         ring_mul(laurent_field complex_ring) (emb z x) (emb z
                         y))`
    (LABEL_TAC "E") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "H"
      (MP_TAC o CONJUNCT1 o C MP (ASSUME `z:complex IN upper_halfplane`) o
        SPEC `z:complex`) THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
        MP_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism] th))) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:complex) (z:complex).
        ((\m:int. laurent_coeff complex_ring m
                    (laurent_const complex_ring c) *
                  nome (&1) (Cx(real_of_int m) * z))
         family_sums
             (laurent_coeff complex_ring (&0) (laurent_const complex_ring c)))
         (:int)`
    (LABEL_TAC "C") THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `laurent_coeff complex_ring (&0) (laurent_const complex_ring
          c) = c`
      SUBST1_TAC THENL
       [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
        REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]);
        MATCH_ACCEPT_TAC imfg_ucst];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:((1->num)->complex)#((1->num)->complex)->bool. a IN ring_carrier
         (subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n
                         (modular_jq complex_ring)}))
             ==> a IN ring_carrier (subring_generated (laurent_field
                 complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n
                         (modular_jq complex_ring)}))
                         /\
                 !z:complex. z IN upper_halfplane ==> ((\m:int. laurent_coeff
         complex_ring m a *
                       nome (&1) (Cx(real_of_int m) * z))
                                           family_sums
                                               (laurent_coeff complex_ring (&0)
                                                   (emb z a)))
                                           (:int)`
    (fun th -> X_GEN_TAC `a:((1->num)->complex)#((1->num)->complex)->bool` THEN
       DISCH_THEN(fun ath -> ACCEPT_TAC(CONJUNCT2(MP (SPEC `a:((1->num)->
           complex)#((1->num)->complex)->bool` th) ath)))) THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN STRIP_TAC
         THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "H"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      STRIP_TAC THEN
      UNDISCH_TAC `(x:((1->num)->complex)#((1->num)->complex)->bool) IN IMAGE
          (laurent_const complex_ring) (ring_carrier complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}`
                         THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY;
          COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[imfg_c0] THEN
      TRY(USE_THEN "C" MATCH_ACCEPT_TAC) THEN ASM_SIMP_TAC[imfg_ujq; imfg_ujn];
      MP_TAC(ISPEC `subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)})`
                         RING_0) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "K0" (SUBST1_TAC o SYM) THEN USE_THEN "C" MATCH_ACCEPT_TAC;
      MP_TAC(ISPEC `subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)})`
                         RING_1) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "K1" (SUBST1_TAC o SYM) THEN USE_THEN "C" MATCH_ACCEPT_TAC;
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IHx")) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)})
                         `; `x:((1->num)->complex)#((1->num)->complex)->bool`]
                         RING_NEG) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "SUB" (MP_TAC o SPEC `x:((1->num)->complex)#((1->num)->complex)->
          bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `(x:((1->num)->complex)#((1->num)->complex)->bool) IN
          ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)
           THEN
        EXISTS_TAC `IMAGE (laurent_const complex_ring) (ring_carrier
            complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}`
                         THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_coeff complex_ring (&0) (emb z (ring_neg(laurent_field
           complex_ring) x)) =
        --(laurent_coeff complex_ring (&0) (emb (z:complex) (x:((1->num)->
            complex)#((1->num)->complex)->bool)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[LAURENT_COEFF_NEG; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!m:int. laurent_coeff complex_ring m (ring_neg(laurent_field
           complex_ring) x) =
                --(laurent_coeff complex_ring m (x:((1->num)->complex)#((1->num)
                    ->complex)->bool))`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[LAURENT_COEFF_NEG; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      USE_THEN "IHx"
      (MP_TAC o MATCH_MP FAMILY_SUMS_NEG o C MP (ASSUME `z:complex IN
          upper_halfplane`) o
        SPEC `z:complex`) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
      REWRITE_TAC[IN_UNIV; COMPLEX_MUL_LNEG];
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN X_GEN_TAC
          `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IHx"))
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IHy"))) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)})
                         `; `x:((1->num)->complex)#((1->num)->complex)->bool`;
                         `y:((1->num)->complex)#((1->num)->complex)->bool`]
                         RING_ADD) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "SUB" (MP_TAC o SPEC `x:((1->num)->complex)#((1->num)->complex)->
          bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "SUB" (MP_TAC o SPEC `y:((1->num)->complex)#((1->num)->complex)->
          bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `(x:((1->num)->complex)#((1->num)->complex)->bool) IN
          ring_carrier(laurent_field complex_ring) /\ (y:((1->num)->complex)#
          ((1->num)->complex)->bool) IN ring_carrier(laurent_field complex_ring)
          `
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)
            THEN
        EXISTS_TAC `IMAGE (laurent_const complex_ring) (ring_carrier
            complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}`
                         THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_coeff complex_ring (&0) (emb z (ring_add(laurent_field
           complex_ring) x y)) =
        laurent_coeff complex_ring (&0) (emb (z:complex) (x:((1->num)->complex)#
            ((1->num)->complex)->bool)) +
        laurent_coeff complex_ring (&0) (emb (z:complex) (y:((1->num)->complex)#
            ((1->num)->complex)->bool))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[LAURENT_COEFF_ADD; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!m:int. laurent_coeff complex_ring m (ring_add(laurent_field
           complex_ring) x y) =
                laurent_coeff complex_ring m (x:((1->num)->complex)#((1->num)->
                    complex)->bool) +
                laurent_coeff complex_ring m (y:((1->num)->complex)#((1->num)->
                    complex)->bool)`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[LAURENT_COEFF_ADD; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      USE_THEN "IHy"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      USE_THEN "IHx"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      REWRITE_TAC[IMP_IMP] THEN
      DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_ADD) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
      REWRITE_TAC[IN_UNIV; COMPLEX_ADD_RDISTRIB];
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN X_GEN_TAC
          `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IHx"))
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IHy"))) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`subring_generated (laurent_field complex_ring)
                   (IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)})
                         `; `x:((1->num)->complex)#((1->num)->complex)->bool`;
                         `y:((1->num)->complex)#((1->num)->complex)->bool`]
                         RING_MUL) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "SUB" (MP_TAC o SPEC `x:((1->num)->complex)#((1->num)->complex)->
          bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `px:complex->complex` STRIP_ASSUME_TAC)) THEN
      USE_THEN "SUB" (MP_TAC o SPEC `y:((1->num)->complex)#((1->num)->complex)->
          bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `py:complex->complex` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(x:((1->num)->complex)#((1->num)->complex)->bool) IN
          ring_carrier(laurent_field complex_ring) /\ (y:((1->num)->complex)#
          ((1->num)->complex)->bool) IN ring_carrier(laurent_field complex_ring)
          `
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)
            THEN
        EXISTS_TAC `IMAGE (laurent_const complex_ring) (ring_carrier
            complex_ring) UNION
                    {modular_jq complex_ring,
                     laurent_qexpand complex_ring n (modular_jq complex_ring)}`
                         THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "E"
      (MP_TAC o C MP (ASSUME `z:complex IN upper_halfplane`) o SPEC
          `z:complex`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_coeff complex_ring (&0) (emb z (ring_mul(laurent_field
           complex_ring) x y)) =
        laurent_coeff complex_ring (&0) (emb (z:complex) (x:((1->num)->complex)#
            ((1->num)->complex)->bool)) *
        laurent_coeff complex_ring (&0) (emb (z:complex) (y:((1->num)->complex)#
            ((1->num)->complex)->bool))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL
               [`px:complex->complex`; `py:complex->complex`;
                `upper_halfplane`;
                       `z:complex`] COMPLEX_TAYLOR_LAURENT_MUL) THEN
        ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[imfg_c0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`&1:real`; `x:((1->num)->complex)#((1->num)->complex)->
          bool`; `y:((1->num)->complex)#((1->num)->complex)->bool`;
                     `\w:complex. laurent_coeff complex_ring (&0) (emb w
                         (x:((1->num)->complex)#((1->num)->complex)->bool))`;
                     `\w:complex. laurent_coeff complex_ring (&0) (emb w
                         (y:((1->num)->complex)#((1->num)->complex)->bool))`]
        HASSUM_QPARAM_MUL_LAURENT) THEN
      REWRITE_TAC[REAL_LT_01] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]) in
  let imfg_dser = prove
   (`!(a:num->complex) (f:complex->complex).
       f holomorphic_on upper_halfplane /\
       (!u:complex. u IN upper_halfplane
          ==> ((\k. a k * nome (&1) u pow k) sums (nome (&1) u * f u))
              (from 0))
       ==> !w:complex. w IN upper_halfplane
           ==> ((\k. Cx(real_of_int(&k - &1:int)) * a k * nome (&1) w pow k)
                sums (nome (&1) w *
                      complex_derivative f w / (Cx(&2) * Cx pi * ii)))
               (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im w` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    ABBREV_TAC `r = exp(--(pi * Im w))` THEN
    SUBGOAL_THEN `norm(nome (&1) w) < r` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[NORM_NOME; REAL_DIV_1; REAL_EXP_MONO_LT]
         THEN
      MP_TAC(SPECL [`pi`; `Im w`] REAL_LT_MUL) THEN
      ASM_REWRITE_TAC[PI_POS] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `nome (&1) (ii * Cx(Im w / &2)) = Cx r` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[nome; CX_EXP] THEN AP_TERM_TAC THEN
      REWRITE_TAC[CX_NEG; CX_MUL; CX_DIV] THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `summable (from 0) (\k. a k * Cx r pow k)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `ii * Cx(Im w / &2)`) THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[summable];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`from 0`; `a:num->complex`; `r:real`]
      POWER_SERIES_AND_DERIVATIVE_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
      (X_CHOOSE_THEN `g':complex->complex` (LABEL_TAC "G"))) THEN
    SUBGOAL_THEN `!u:complex. u IN upper_halfplane /\ norm(nome (&1) u) < r
        ==> (g:complex->complex)(nome (&1) u) = nome (&1) u * f u`
    (LABEL_TAC "E") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`\k. a k * nome (&1) u pow k`; `from 0`] THEN
      CONJ_TAC THENL
       [USE_THEN "G" (fun th -> ASM_SIMP_TAC[th]); ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f has_complex_derivative complex_derivative f w) (at w)`
    ASSUME_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`nome (&1)`; `g:complex->complex`;
      `Cx(&2) * Cx pi * ii * nome (&1) w`;
      `(g':complex->complex)(nome (&1) w)`; `w:complex`]
      COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[REWRITE_RULE[ETA_AX] HAS_COMPLEX_DERIVATIVE_QNOME_1] THEN
    ANTS_TAC THENL [USE_THEN "G" (fun th -> ASM_SIMP_TAC[th]); DISCH_TAC] THEN
    MP_TAC(ISPECL [`(g:complex->complex) o nome (&1)`; `\u:complex. nome (&1)
        u * f u`;
      `(g':complex->complex)(nome (&1) w) *
       (Cx(&2) * Cx pi * ii * nome (&1) w)`;
      `upper_halfplane INTER {u:complex | norm(nome (&1) u) < r}`; `w:complex`]
      HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_UPPER_HALFPLANE; OPEN_QNOME_1_LT; IN_INTER;
                 IN_ELIM_THM;
                 o_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`nome (&1)`; `Cx(&2) * Cx pi * ii * nome (&1) w`;
      `f:complex->complex`; `complex_derivative f w`; `w:complex`]
      HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    ASM_REWRITE_TAC[REWRITE_RULE[ETA_AX] HAS_COMPLEX_DERIVATIVE_QNOME_1] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\u:complex. nome (&1) u * f u`; `w:complex`;
      `(g':complex->complex)(nome (&1) w) *
       (Cx(&2) * Cx pi * ii * nome (&1) w)`;
      `nome (&1) w * complex_derivative f w +
       (Cx(&2) * Cx pi * ii * nome (&1) w) * f w`]
      COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "E" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `nome (&1) w *
        complex_derivative f w / (Cx(&2) * Cx pi * ii) =
        nome (&1) w * (g':complex->complex)(nome (&1) w) -
        (g:complex->complex)(nome (&1) w)`
    SUBST1_TAC THENL
     [MP_TAC PI_NZ THEN MP_TAC II_NZ THEN
      REWRITE_TAC[GSYM CX_INJ] THEN
      UNDISCH_TAC `(g':complex->complex)(nome (&1) w) *
        (Cx(&2) * Cx pi * ii * nome (&1) w) =
        nome (&1) w * complex_derivative f w +
        (Cx(&2) * Cx pi * ii * nome (&1) w) * f w` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    USE_THEN "G" (MP_TAC o SPEC `nome (&1) w`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`\n. Cx(&n) * a n * nome (&1) w pow (n - 1)`;
      `(g':complex->complex)(nome (&1) w)`; `nome (&1) w`; `from 0`]
      SERIES_COMPLEX_LMUL) THEN ASM_REWRITE_TAC[BETA_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [
      `\n. nome (&1) w * Cx(&n) * a n * nome (&1) w pow (n - 1)`;
      `nome (&1) w * (g':complex->complex)(nome (&1) w)`;
      `\n. a n * nome (&1) w pow n`;
      `(g:complex->complex)(nome (&1) w)`; `from 0`] SERIES_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_sub_th; int_of_num_th; CX_SUB] THEN
    STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
    REWRITE_TAC[complex_pow; SUC_SUB1; SUB_0] THEN CONV_TAC COMPLEX_RING) in
  let imfg_qth = prove
   (`!z:complex. z IN upper_halfplane
       ==> ((\m. laurent_coeff complex_ring m
                   (laurent_theta complex_ring (modular_jq complex_ring)) *
                 nome (&1) (Cx(real_of_int m) * z))
            family_sums (complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)))
            (:int)`,
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `modular_jq complex_ring`] LAURENT_THETA)
        THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\i:int. laurent_coeff complex_ring i
                  (laurent_theta complex_ring (modular_jq complex_ring))`;
       `1`; `\z:complex. complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)`]
      imfg_s2u)) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT; COMPLEX_POW_1]
        THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&0 <= i + &1:int)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_INT_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\k:num. laurent_coeff complex_ring (&k - &1)
                              (modular_jq complex_ring)`; `klein_j`] imfg_dser)
                                  THEN
    REWRITE_TAC[HOLOMORPHIC_ON_KLEIN_J] THEN ANTS_TAC THENL
     [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `u:complex` imfg_qjq) THEN
      ASM_REWRITE_TAC[COMPLEX_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `w:complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
  let imfg_fhat = prove
   (`!f:complex->complex.
       (!z:complex. z IN upper_halfplane
          ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
              (from 0))
       ==> laurent_of complex_ring
             (\i:int. if &0 <= i then qcoefficient (&1) f (num_of_int i)
                      else Cx(&0)) IN ring_carrier(laurent_field complex_ring)
                          /\
           (!i:int. laurent_coeff complex_ring i
              (laurent_of complex_ring
                (\i:int. if &0 <= i then qcoefficient (&1) f (num_of_int i)
                         else Cx(&0))) =
              (if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0)))
                  /\
           !z:complex. z IN upper_halfplane
             ==> ((\m. laurent_coeff complex_ring m
                         (laurent_of complex_ring
                           (\i:int. if &0 <=
                            i then qcoefficient (&1) f (num_of_int i)
                                    else Cx(&0))) *
                       nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
      `\i:int. if &0 <=
          i then qcoefficient (&1) (f:complex->complex) (num_of_int i)
               else Cx(&0)`; `&0:int`] LAURENT_OF) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&0 <= i:int)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_INT_ARITH_TAC;
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\i:int. if &0 <=
       i then qcoefficient (&1) (f:complex->complex) (num_of_int i)
                else Cx(&0)`; `0`; `f:complex->complex`] imfg_s2u)) THEN
    REWRITE_TAC[INT_NEG_0; INT_SUB_RZERO; INT_POS; NUM_OF_INT_OF_NUM;
                complex_pow; COMPLEX_MUL_LID] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&0 <= i:int)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[]]) in
  let imfg_qeq = prove
   (`!(A1:((1->num)->complex)#((1->num)->complex)->bool)
      (B1:((1->num)->complex)#((1->num)->complex)->bool)
      (A2:((1->num)->complex)#((1->num)->complex)->bool)
      (B2:((1->num)->complex)#((1->num)->complex)->bool)
      (f1:complex->complex) (g1:complex->complex)
      (f2:complex->complex) (g2:complex->complex).
       A1 IN ring_carrier(laurent_field complex_ring) /\
       B1 IN ring_carrier(laurent_field complex_ring) /\
       A2 IN ring_carrier(laurent_field complex_ring) /\
       B2 IN ring_carrier(laurent_field complex_ring) /\
       (!z. z IN upper_halfplane ==> ((\m. laurent_coeff complex_ring m A1 *
               nome (&1) (Cx(real_of_int m) * z)) family_sums (f1 z))
                          (:int)) /\
       (!z. z IN upper_halfplane ==> ((\m. laurent_coeff complex_ring m B1 *
               nome (&1) (Cx(real_of_int m) * z)) family_sums (g1 z))
                          (:int)) /\
       (!z. z IN upper_halfplane ==> ((\m. laurent_coeff complex_ring m A2 *
               nome (&1) (Cx(real_of_int m) * z)) family_sums (f2 z))
                          (:int)) /\
       (!z. z IN upper_halfplane ==> ((\m. laurent_coeff complex_ring m B2 *
               nome (&1) (Cx(real_of_int m) * z)) family_sums (g2 z))
                          (:int)) /\
       (!z. z IN upper_halfplane ==> f1 z * g1 z = f2 z * g2 z)
       ==> ring_mul (laurent_field complex_ring) A1 B1 =
           ring_mul (laurent_field complex_ring) A2 B2`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QNOME_USUMS_UNIQUE THEN
    EXISTS_TAC `\z:complex. (f1:complex->complex) z * (g1:complex->complex) z`
        THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`&1:real`; `A1:((1->num)->complex)#((1->num)->complex)->
         bool`;
        `B1:((1->num)->complex)#((1->num)->complex)->bool`;
        `f1:complex->complex`; `g1:complex->complex`]
        HASSUM_QPARAM_MUL_LAURENT) THEN
      ASM_SIMP_TAC[REAL_LT_01];
      MP_TAC(ISPECL [`&1:real`; `A2:((1->num)->complex)#((1->num)->complex)->
          bool`;
        `B2:((1->num)->complex)#((1->num)->complex)->bool`;
        `f2:complex->complex`; `g2:complex->complex`]
        HASSUM_QPARAM_MUL_LAURENT) THEN
      ASM_SIMP_TAC[REAL_LT_01]]) in
  let imfg_rel = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool) (a:((1->num)->complex)#((1->num)->complex)->
       bool) (b:((1->num)->complex)#((1->num)->complex)->bool)
      (f:complex->complex) (pa:complex->complex) (pb:complex->complex).
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism (x0_function_field_full complex_ring n,
              laurent_field complex_ring) (emb z)) /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\ b IN
           ring_carrier (x0_function_field_full complex_ring n) /\
       ring_mul (x0_function_field_full complex_ring n) x b = a /\
       f holomorphic_on upper_halfplane /\ pa holomorphic_on upper_halfplane /\
           pb holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane ==> emb z a = complex_taylor_laurent pa z) /\
       (!z. z IN upper_halfplane ==> emb z b = complex_taylor_laurent pb z) /\
       (!z. z IN upper_halfplane
            ==> ring_mul (laurent_field complex_ring) (emb z x)
                 (complex_taylor_laurent
                   (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))
                       z) =
                complex_taylor_laurent f z)
       ==> !z. z IN upper_halfplane
               ==> f z * pb z =
                   pa z *
                       complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))
                  holomorphic_on upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UPPER_HALFPLANE;
               HOLOMORPHIC_ON_KLEIN_J;
               HOLOMORPHIC_ON_CONST; ETA_AX] THEN
      REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ; REAL_OF_NUM_EQ;
          ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`f:complex->complex`; `pb:complex->complex`; `upper_halfplane`;
      `z:complex`] COMPLEX_TAYLOR_LAURENT_MUL) THEN
    MP_TAC(ISPECL [`pa:complex->complex`;
      `\w. complex_derivative klein_j w /
          (Cx(&2) * Cx pi * ii)`; `upper_halfplane`;
      `z:complex`] COMPLEX_TAYLOR_LAURENT_MUL) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (x0_function_field_full complex_ring n,
        laurent_field complex_ring)
      ((emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)
          ->complex)#((1->num)->complex)->bool)) (z:complex))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `complex_taylor_laurent pa z =
        ring_mul (laurent_field complex_ring) ((emb:complex->(((1->num)->
            complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)
            ->complex)->bool)) z x)
          (complex_taylor_laurent pb z)` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(emb:complex->(((1->num)->complex)#((1->num)->complex)
         ->bool)->(((1->num)->complex)#((1->num)->complex)->bool)) z a` THEN
         CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`x0_function_field_full complex_ring n`; `laurent_field
          complex_ring`;
        `(emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
            num)->complex)#((1->num)->complex)->bool)) z`]
            RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
        [`x:((1->num)->complex)#((1->num)->complex)->bool`; `b:((1->num)->
            complex)#((1->num)->complex)->bool`]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)
        ->(((1->num)->complex)#((1->num)->complex)->bool)) z x IN ring_carrier
        (laurent_field complex_ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field_full complex_ring n` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `complex_taylor_laurent (\w. (f:complex->complex) w * pb w) z
        =
        complex_taylor_laurent
         (\w. pa w * complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) z`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o C MP (ASSUME `z IN upper_halfplane`) o
        SPEC `z:complex` o check (fun th -> try can (find_term
          ((=) `complex_taylor_laurent (f:complex->complex)`)) (concl th) &&
              is_forall(concl th)
          with _ -> false)) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; COMPLEX_TAYLOR_LAURENT] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      REWRITE_TAC[COMPLEX_TAYLOR_LAURENT];
      DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
      REWRITE_TAC[imfg_c0]]) in
  let imfg_dvq = prove
   (`!(r:A ring) (x:A) (a:A) (b:A) (t:A) (u:A).
       field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
       t IN ring_carrier r /\ u IN ring_carrier r /\ ~(b = ring_0 r) /\
       ring_div r a b = x /\ ring_mul r u b = ring_mul r a t
       ==> ring_mul r x t = u`,
    REPEAT STRIP_TAC THEN EXPAND_TAC "x" THEN REWRITE_TAC[ring_div] THEN
    TRANS_TAC EQ_TRANS `ring_mul r (ring_mul r (u:A) b) (ring_inv r b)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_AC; RING_INV];
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_RID;
          RING_INV]]) in
  let imfg_qexp = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool) (f:complex->complex).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism (x0_function_field_full complex_ring n,
              laurent_field complex_ring) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z /\
              emb z (laurent_qexpand complex_ring n (modular_jq complex_ring))
                  =
              complex_taylor_laurent (\w:complex. klein_j(Cx(&n) * w)) z) /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\ f
           holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane
            ==> ring_mul (laurent_field complex_ring) (emb z x)
                 (complex_taylor_laurent
                   (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))
                       z) =
                complex_taylor_laurent f z) /\
       (!z. z IN upper_halfplane
            ==> ((\k. qcoefficient (&1) f k * nome (&1) z pow k) sums f z)
                (from 0))
       ==> !i:int. laurent_coeff complex_ring i
                    (ring_mul (laurent_field complex_ring) x (laurent_theta
                        complex_ring (modular_jq complex_ring))) =
                   (if &0 <=
                    i then qcoefficient (&1) f (num_of_int i) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `x:((1->num)->complex)#((1->num)->complex)->bool`]
        imfg_quot) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:((1->num)->complex)#((1->num)->complex)->bool`
        (X_CHOOSE_THEN `b:((1->num)->complex)#((1->num)->complex)->bool`
        STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`n:num`; `emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`]
        imfg_sub) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `a:((1->num)->complex)#((1->num)->complex)
        ->bool` th) THEN MP_TAC(SPEC `b:((1->num)->complex)#((1->num)->complex)
        ->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `pb:complex->complex` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `pa:complex->complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `a IN ring_carrier (laurent_field complex_ring) /\
                  b IN ring_carrier (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)
          THEN
      EXISTS_TAC `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
          UNION
                      {modular_jq complex_ring,
                       laurent_qexpand complex_ring n (modular_jq complex_ring)
                           }` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (x0_function_field_full complex_ring n) x b = a`
        ASSUME_TAC THENL
     [REWRITE_TAC[MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(n = 0)`)] THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
      UNDISCH_TAC `ring_div (laurent_field complex_ring) a b = (x:((1->num)->
          complex)#((1->num)->complex)->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID; RING_INV];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`;
        `x:((1->num)->complex)#((1->num)->complex)->bool`; `a:((1->num)->
        complex)#((1->num)->complex)->bool`; `b:((1->num)->complex)#((1->num)->
        complex)->bool`;
      `f:complex->complex`; `pa:complex->complex`; `pb:complex->complex`]
      imfg_rel) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`n:num`; `emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`]
        imfg_qser) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `a:((1->num)->complex)#((1->num)->complex)
        ->bool` th) THEN MP_TAC(SPEC `b:((1->num)->complex)#((1->num)->complex)
        ->bool` th)) THEN
    ASM_SIMP_TAC[imfg_c0] THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPEC `f:complex->complex` imfg_fhat) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`complex_ring`; `modular_jq complex_ring`] LAURENT_THETA)
        THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
           [`laurent_of complex_ring (\i:int. if &0 <= i then qcoefficient (&1)
        (f:complex->complex) (num_of_int i) else Cx(&0))`; `b:((1->num)->
        complex)#((1->num)->complex)->bool`; `a:((1->num)->complex)#((1->num)->
        complex)->bool`; `laurent_theta complex_ring (modular_jq complex_ring)`;
      `f:complex->complex`; `pb:complex->complex`; `pa:complex->complex`;
      `\z:complex. complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)`]
      imfg_qeq)
          THEN
    ASM_SIMP_TAC[imfg_qth] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`; `x:((1->num)->complex)#((1->
        num)->complex)->bool`; `a:((1->num)->complex)#((1->num)->complex)->
        bool`; `b:((1->num)->complex)#((1->num)->complex)->bool`;
      `laurent_theta complex_ring (modular_jq complex_ring)`; `laurent_of
          complex_ring
              (\i:int. if &0 <= i then qcoefficient (&1) (f:complex->complex)
          (num_of_int i) else Cx(&0))`] imfg_dvq) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]) in
  let imfg_psz = prove
   (`!(y:((1->num)->complex)#((1->num)->complex)->bool) (j:int).
       y IN ring_carrier (laurent_field complex_ring) /\
       (y = ring_0 (laurent_field complex_ring) \/
        &0 <= laurent_ord complex_ring y) /\ j < &0
       ==> laurent_coeff complex_ring j y = Cx(&0)`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `y = ring_0 (laurent_field complex_ring)` THEN
    ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
      `y:((1->num)->complex)#((1->num)->complex)->bool`] LAURENT_ORD) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_INT_ARITH_TAC) in
  let imfg_c0h = prove
   (`ring_homomorphism
       (subring_generated (laurent_field complex_ring)
         {y | y IN ring_carrier (laurent_field complex_ring) /\
              (y = ring_0 (laurent_field complex_ring) \/
               &0 <= laurent_ord complex_ring y)},
        complex_ring)
       (laurent_coeff complex_ring (&0))`,
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier (laurent_field complex_ring) /\
           (y = ring_0 (laurent_field complex_ring) \/
            &0 <= laurent_ord complex_ring y)} subring_of
      laurent_field complex_ring` ASSUME_TAC THENL
     [MP_TAC imfg_lvsr THEN MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_coeff complex_ring (&0)
                    (ring_1 (laurent_field complex_ring)) = Cx(&1)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(MATCH_MP LAURENT_CONST_1 FIELD_COMPLEX_RING)] THEN
      MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
      SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; LAURENT_COEFF_NEG;
                 LAURENT_COEFF_ADD; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `u:((1->num)->complex)#((1->num)->complex)->bool` THEN
    X_GEN_TAC `v:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(ISPECL [`complex_ring`;
      `u:((1->num)->complex)#((1->num)->complex)->bool`;
      `v:((1->num)->complex)#((1->num)->complex)->bool`; `0`; `&0:int`]
      LAURENT_COEFF_MUL) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; INT_NEG_0;
                 imfg_psz] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `{j:int | &0 <= j /\ j <= &0 + &0} = {&0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN INT_ARITH_TAC;
      REWRITE_TAC[RING_SUM_SING; COMPLEX_RING_CLAUSES; IN_UNIV; INT_SUB_REFL]])
          in
  let imfg_cb = prove
   (`!(d:num) (a:num->complex) (t:complex) (C:real) (D:real).
       &0 <= C /\ &0 <= D /\
       (!i. i < d ==> norm(a i) <= C * D pow (d - i)) /\
       t pow d + vsum {i | i < d} (\i. a i * t pow i) = Cx(&0)
       ==> norm t <= (&1 + &d * C) * D`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    ABBREV_TAC `(K:real) = &1 + &d * (C:real)` THEN ABBREV_TAC `nt =
        norm(t:complex)` THEN
    SUBGOAL_THEN `&1 <= (K:real) /\ &d * (C:real) < K` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MP_TAC(SPECL [`&d:real`; `C:real`] REAL_LE_MUL) THEN
      ASM_REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (nt:real)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`K:real`; `D:real`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(nt:real) pow d <= sum {i | i < d} (\i. (C:real) * (D:real)
        pow (d - i) * nt pow i)`
    ASSUME_TAC THENL
     [EXPAND_TAC "nt" THEN REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN
      FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (COMPLEX_RING
        `x + y = Cx(&0) ==> x = --y`)) THEN
      REWRITE_TAC[NORM_NEG] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(K:real) * sum {i | i < d} (\i. (C:real) * (D:real) pow (d -
        i) * (nt:real) pow i) <=
                  sum {i | i < d} (\i. C * nt pow d)` MP_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(nt:real) pow d = nt pow (d - i) * nt pow i` SUBST1_TAC
          THENL
       [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(K:real) * (D:real) pow (d - i) <= (nt:real) pow (d - i)`
          MP_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `((K:real) * (D:real)) pow (d - i)` THEN
           CONJ_TAC THENL
         [REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC[REAL_POW_LE] THEN
          GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
          MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN
          MP_TAC(SPECL [`K:real`; `D:real`] REAL_LE_MUL) THEN
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      MP_TAC(SPECL [`nt:real`; `i:num`] REAL_POW_LE) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(C:real) * (K:real) * (x:real) * (y:real) <= C *
          (z:real) * y
                               ==> K * C * x * y <= C * z * y`) THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`nt:real`; `d:num`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(K:real) * (nt:real) pow d <=
                  K * sum {i | i < d} (\i. (C:real) * (D:real) pow (d - i) * nt
                      pow i)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&d * (C:real)`; `K:real`; `(nt:real) pow d`] REAL_LT_RMUL)
        THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(K:real) * (nt:real) pow d <=
       K * sum {i | i < d} (\i. (C:real) * (D:real) pow (d - i) * nt pow i)`;
      `(K:real) * sum {i | i < d} (\i. (C:real) * (D:real) pow (d - i) *
          (nt:real) pow i) <=
       &d * C * nt pow d`] THEN
    SPEC_TAC(`sum {i | i < d} (\i. (C:real) * (D:real) pow (d - i) * (nt:real)
        pow i)`,
             `ss:real`) THEN
    REAL_ARITH_TAC) in
  let imfg_pinv = prove
   (`!(y:((1->num)->complex)#((1->num)->complex)->bool).
       y IN ring_carrier (laurent_field complex_ring) /\
       (y = ring_0 (laurent_field complex_ring) \/
        &0 <= laurent_ord complex_ring y) /\
       ~(laurent_coeff complex_ring (&0) y = Cx(&0))
       ==> ring_inv (laurent_field complex_ring) y IN
           {y | y IN ring_carrier (laurent_field complex_ring) /\
                (y = ring_0 (laurent_field complex_ring) \/
                 &0 <= laurent_ord complex_ring y)} /\
           laurent_coeff complex_ring (&0)
             (ring_inv (laurent_field complex_ring) y) =
           inv(laurent_coeff complex_ring (&0) y)`,
    GEN_TAC THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    ASM_CASES_TAC `y = ring_0 (laurent_field complex_ring)` THEN
    ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(ISPECL [`complex_ring`;
      `y:((1->num)->complex)#((1->num)->complex)->bool`] LAURENT_ORD) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `laurent_ord complex_ring y = &0` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_LE_ANTISYM; INT_NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (laurent_field complex_ring) y IN
        ring_carrier (laurent_field complex_ring) /\
      ~(ring_inv (laurent_field complex_ring) y =
        ring_0 (laurent_field complex_ring)) /\
      ring_mul (laurent_field complex_ring) y
        (ring_inv (laurent_field complex_ring) y) =
      ring_1 (laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_ord complex_ring (ring_1 (laurent_field complex_ring)) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `ring_1 (laurent_field complex_ring)`;
        `ring_1 (laurent_field complex_ring)`] LAURENT_ORD_MUL) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_1; RING_MUL_LID;
                   FIELD_NONTRIVIAL] THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_ord complex_ring (ring_inv (laurent_field complex_ring) y) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`;
        `y:((1->num)->complex)#((1->num)->complex)->bool`;
        `ring_inv (laurent_field complex_ring) y`] LAURENT_ORD_MUL) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN INT_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM; INT_LE_REFL]; ALL_TAC] THEN
    MP_TAC imfg_lvsr THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    MP_TAC imfg_c0h THEN DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
      MP_TAC(SPECL [`y:((1->num)->complex)#((1->num)->complex)->bool`;
        `ring_inv (laurent_field complex_ring) y`]
        (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; INT_LE_REFL; COMPLEX_RING_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(a = Cx(&0)) /\ a * b = Cx(&1) ==> b = inv a`) THEN
    ASM_SMT_TAC[]) in
  let imfg_pmem = prove
   (`!y:((1->num)->complex)#((1->num)->complex)->bool.
       y IN ring_carrier (laurent_field complex_ring) /\
       (!i:int. i < &0 ==> laurent_coeff complex_ring i y = Cx(&0))
       ==> y IN {y:((1->num)->complex)#((1->num)->complex)->bool | y IN
           ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}`,
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `y = ring_0 (laurent_field complex_ring)` THEN
        ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `y:((1->num)->complex)#((1->num)->complex)->
        bool`] LAURENT_ORD) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    ASM_MESON_TAC[INT_NOT_LT]) in
  let imfg_r2b = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism ((x0_function_field_full complex_ring n),
              (laurent_field complex_ring)) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z)
       ==> !c:((1->num)->complex)#((1->num)->complex)->bool.
             c IN ring_carrier (subring_generated (x0_function_field_full
                 complex_ring n)
                    (ring_inv (x0_function_field_full complex_ring n)
                        (modular_jq complex_ring) INSERT
                     IMAGE (laurent_const complex_ring)
                       (ring_carrier complex_ring)))
             ==> c IN ring_carrier (x0_function_field_full complex_ring n) /\
                 ?C. !w:complex. w IN upper_halfplane /\ &1 <= norm(klein_j w)
                       ==> emb w c IN
                           {y:((1->num)->complex)#((1->num)->complex)
                           ->bool | y IN ring_carrier (laurent_field
                           complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
                           norm(laurent_coeff complex_ring (&0) (emb w c)) <=
                               C`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))
        THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC imfg_lvsr THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
         REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST_ALL_TAC
        (X_CHOOSE_THEN `a:complex` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))
      THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `&1:real` THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
        USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
          SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
        SUBGOAL_THEN `~(klein_j w = Cx(&0))` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `&1 <= norm(klein_j w)` THEN
          ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `~((modular_jq complex_ring) = ring_0
            (x0_function_field_full complex_ring n))` ASSUME_TAC THENL
         [DISCH_THEN(fun th -> MP_TAC(AP_TERM
            `laurent_coeff complex_ring (&0) o
             (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool)) w` th)) THEN
          ASM_SIMP_TAC[o_THM; RING_HOMOMORPHISM_0; imfg_c0; LRF_COEFF_0;
                       FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
        SUBGOAL_THEN `!u:((1->num)->complex)#((1->num)->complex)->bool. u IN
            ring_carrier (x0_function_field_full complex_ring n)
                        ==> (emb:complex->(((1->num)->complex)#((1->num)->
                            complex)->bool)->(((1->num)->complex)#((1->num)->
                            complex)->bool)) w u IN ring_carrier (laurent_field
                            complex_ring)`
        ASSUME_TAC THENL
         [UNDISCH_TAC `ring_homomorphism ((x0_function_field_full complex_ring
             n),(laurent_field complex_ring))
                         ((emb:complex->(((1->num)->complex)#((1->num)->complex)
                             ->bool)->(((1->num)->complex)#((1->num)->complex)->
                             bool)) w)` THEN
          REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          MESON_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv (laurent_field complex_ring)
            (complex_taylor_laurent klein_j w) =
                      (emb:complex->(((1->num)->complex)#((1->num)->complex)->
                          bool)->(((1->num)->complex)#((1->num)->complex)->bool)
                          ) w (ring_inv (x0_function_field_full complex_ring n)
                          (modular_jq complex_ring))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC RING_RINV_UNIQUE THEN
          ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT] THEN
          SUBGOAL_THEN `ring_mul (x0_function_field_full complex_ring n)
              (modular_jq complex_ring) (ring_inv (x0_function_field_full
              complex_ring n) (modular_jq complex_ring)) = ring_1
              (x0_function_field_full complex_ring n)`
          MP_TAC THENL
           [ASM_SIMP_TAC[FIELD_MUL_RINV; X0_FULL_MODULAR_JQ;
                         FIELD_COMPLEX_RING]; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o AP_TERM `(emb:complex->(((1->num)->complex)#((1->
              num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
              bool)) w`) THEN
          ASM_SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING; RING_INV];
          ALL_TAC] THEN
        MP_TAC(REWRITE_RULE[IN_ELIM_THM]
          (ISPECL [`klein_j`; `w:complex`] imfg_tlb)) THEN
        DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
        MP_TAC(ISPEC `complex_taylor_laurent klein_j w` imfg_pinv) THEN
        ASM_REWRITE_TAC[imfg_c0] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_INV] THEN
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `norm(a:complex)` THEN X_GEN_TAC `w:complex` THEN
        STRIP_TAC THEN
        USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
          SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN ASM_REWRITE_TAC[]
               THEN
        MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
        REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
        MATCH_MP_TAC imfg_pmem THEN ASM_REWRITE_TAC[] THEN
        GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_LT_REFL]];
      REWRITE_TAC[RING_0];
      EXISTS_TAC `&0:real` THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
        SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_0; IN_ELIM_THM; RING_0; LRF_COEFF_0;
        FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; COMPLEX_NORM_0;
        REAL_LE_REFL];
      REWRITE_TAC[RING_1];
      EXISTS_TAC `&1:real` THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
        SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_1; IN_SUBRING_1] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 imfg_c0h) THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL];
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C:real`)) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
      EXISTS_TAC `C:real` THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
        SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_NEG] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_NEG]; ALL_TAC] THEN
      MP_TAC(SPEC `(emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)
          ->(((1->num)->complex)#((1->num)->complex)->bool)) w x`
        (MATCH_MP RING_HOMOMORPHISM_NEG imfg_c0h)) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_NEG];
      MAP_EVERY X_GEN_TAC [`x:((1->num)->complex)#((1->num)->complex)->bool`;
          `y:((1->num)->complex)#((1->num)->complex)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C1:real`))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C2:real`))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      EXISTS_TAC `C1 + C2:real` THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
        SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ADD] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
      MP_TAC(SPECL [`(emb:complex->(((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w x`;
                    `(emb:complex->(((1->num)->complex)#((1->num)->complex)->
                        bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                        w y`]
        (MATCH_MP RING_HOMOMORPHISM_ADD imfg_c0h)) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(NORM_ARITH `norm(a:complex) <= c1 /\ norm(b:complex) <= c2
                               ==> norm(a + b) <= c1 + c2`) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:((1->num)->complex)#((1->num)->complex)->bool`;
          `y:((1->num)->complex)#((1->num)->complex)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C1:real`))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C2:real`))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      EXISTS_TAC `abs C1 * abs C2:real` THEN X_GEN_TAC `w:complex` THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      USE_THEN "H" (MP_TAC o C MP (ASSUME `w:complex IN upper_halfplane`) o
        SPEC `w:complex`) THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
           RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
      MP_TAC(SPECL [`(emb:complex->(((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w x`;
                    `(emb:complex->(((1->num)->complex)#((1->num)->complex)->
                        bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                        w y`]
        (MATCH_MP RING_HOMOMORPHISM_MUL imfg_c0h)) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SMT_TAC[REAL_ARITH `x:real <= c ==> x <= abs c`]]) in
  let imfg_phom = prove
   (`(!a b:((1->num)->complex)#((1->num)->complex)->bool. a IN {y:((1->num)->
       complex)#((1->num)->complex)->bool | y IN ring_carrier (laurent_field
       complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\ b IN {y:((1->num)->complex)#
                 ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
                 complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}
        ==> ring_add (laurent_field complex_ring) a b IN {y:((1->num)->complex)#
            ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
            complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
            laurent_coeff complex_ring (&0) (ring_add (laurent_field
                complex_ring) a b) =
            laurent_coeff complex_ring (&0) a +
            laurent_coeff complex_ring (&0) b) /\
     (!a b:((1->num)->complex)#((1->num)->complex)->bool. a IN {y:((1->num)->
         complex)#((1->num)->complex)->bool | y IN ring_carrier (laurent_field
         complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\ b IN {y:((1->num)->complex)#
                 ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
                 complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}
        ==> ring_sub (laurent_field complex_ring) a b IN {y:((1->num)->complex)#
            ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
            complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
            laurent_coeff complex_ring (&0) (ring_sub (laurent_field
                complex_ring) a b) =
            laurent_coeff complex_ring (&0) a -
            laurent_coeff complex_ring (&0) b) /\
     (!a b:((1->num)->complex)#((1->num)->complex)->bool. a IN {y:((1->num)->
         complex)#((1->num)->complex)->bool | y IN ring_carrier (laurent_field
         complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\ b IN {y:((1->num)->complex)#
                 ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
                 complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}
        ==> ring_mul (laurent_field complex_ring) a b IN {y:((1->num)->complex)#
            ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
            complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
            laurent_coeff complex_ring (&0) (ring_mul (laurent_field
                complex_ring) a b) =
            laurent_coeff complex_ring (&0) a *
            laurent_coeff complex_ring (&0) b) /\
     (!(a:((1->num)->complex)#((1->num)->complex)->bool) (m:num). a IN {y:((1->
         num)->complex)#((1->num)->complex)->bool | y IN ring_carrier
         (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}
        ==> ring_pow (laurent_field complex_ring) a m IN {y:((1->num)->complex)#
            ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
            complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
            laurent_coeff complex_ring (&0) (ring_pow (laurent_field
                complex_ring) a m) =
            laurent_coeff complex_ring (&0) a pow m) /\
     (!(f:num->((1->num)->complex)#((1->num)->complex)->bool) (k:num->bool).
        FINITE k /\ (!i. i IN k ==> f i IN {y:((1->num)->complex)#((1->num)->
            complex)->bool | y IN ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)})
        ==> ring_sum (laurent_field complex_ring) k f IN {y:((1->num)->complex)#
            ((1->num)->complex)->bool | y IN ring_carrier (laurent_field
            complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
            laurent_coeff complex_ring (&0) (ring_sum (laurent_field
                complex_ring) k f) =
            vsum k (\i. laurent_coeff complex_ring (&0) (f i)))`,
    MP_TAC imfg_lvsr THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_carrier (subring_generated (laurent_field complex_ring)
        {y:((1->num)->complex)#((1->num)->complex)->bool | y IN ring_carrier
        (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}) = {y:((1->num)->complex)#((1->
                 num)->complex)->bool | y IN ring_carrier (laurent_field
                 complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_POW;
                 IN_SUBRING_SUM] THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD imfg_c0h);
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB imfg_c0h);
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL imfg_c0h);
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW imfg_c0h);
      MP_TAC(ISPECL [`f:num->((1->num)->complex)#((1->num)->complex)->bool`;
          `k:num->bool`]
        (MATCH_MP RING_HOMOMORPHISM_SUM imfg_c0h))] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_sub; complex_sub] THEN
    REWRITE_TAC[SUBRING_GENERATED; RING_POW_SUBRING_GENERATED; COMPLEX_RING_POW;
                COMPLEX_RING_CLAUSES] THEN
    TRY(DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN NO_TAC) THEN
    SUBGOAL_THEN `ring_sum (subring_generated (laurent_field complex_ring)
        {y:((1->num)->complex)#((1->num)->complex)->bool | y IN ring_carrier
        (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}) k (f:num->((1->num)->complex)#
                 ((1->num)->complex)->bool) =
                  ring_sum (laurent_field complex_ring) k f` SUBST1_TAC THENL
     [REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM; o_DEF]) in
  let imfg_ez0 =
    let phs = CONJUNCT1(CONJUNCT2 imfg_phom)
    and phm = CONJUNCT1(CONJUNCT2(CONJUNCT2 imfg_phom))
    and php = CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 imfg_phom))) in
    prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool) (f:complex->complex)
      (M:num) (w:complex).
       ring_homomorphism
           ((x0_function_field_full complex_ring n),(laurent_field
           complex_ring)) (emb w) /\
       (!c:complex. emb w (laurent_const complex_ring c) =
                    laurent_const complex_ring c) /\
       emb w (modular_jq complex_ring) = complex_taylor_laurent klein_j w /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\
       ring_mul (laurent_field complex_ring) (emb w x)
         (complex_taylor_laurent
           (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w) =
       complex_taylor_laurent f w /\
       ~(complex_derivative klein_j w = Cx(&0))
       ==> ring_mul (x0_function_field_full complex_ring n)
             (ring_mul (x0_function_field_full complex_ring n) (ring_pow
                 (x0_function_field_full complex_ring n) x (2 * M)) (ring_pow
                 (x0_function_field_full complex_ring n) (modular_jq
                 complex_ring) (M + 1)))
             (ring_pow (x0_function_field_full complex_ring n)
               (ring_sub (x0_function_field_full complex_ring n) (modular_jq
                   complex_ring) (laurent_const complex_ring (Cx(&1728)))) M)
           IN ring_carrier (x0_function_field_full complex_ring n) /\
           emb w (ring_mul (x0_function_field_full complex_ring n)
             (ring_mul (x0_function_field_full complex_ring n) (ring_pow
                 (x0_function_field_full complex_ring n) x (2 * M)) (ring_pow
                 (x0_function_field_full complex_ring n) (modular_jq
                 complex_ring) (M + 1)))
             (ring_pow (x0_function_field_full complex_ring n)
               (ring_sub (x0_function_field_full complex_ring n) (modular_jq
                   complex_ring) (laurent_const complex_ring (Cx(&1728)))) M))
           IN {y:((1->num)->complex)#((1->num)->complex)->bool | y IN
               ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
           laurent_coeff complex_ring (&0)
            (emb w (ring_mul (x0_function_field_full complex_ring n)
             (ring_mul (x0_function_field_full complex_ring n) (ring_pow
                 (x0_function_field_full complex_ring n) x (2 * M)) (ring_pow
                 (x0_function_field_full complex_ring n) (modular_jq
                 complex_ring) (M + 1)))
             (ring_pow (x0_function_field_full complex_ring n)
               (ring_sub (x0_function_field_full complex_ring n) (modular_jq
                   complex_ring) (laurent_const complex_ring (Cx(&1728)))) M)))
                   =
           (f w / (complex_derivative klein_j w / (Cx(&2) * Cx pi * ii))) pow
             (2 * M) * klein_j w pow (M + 1) * (klein_j w - Cx(&1728)) pow M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `complex_ring` LRF_BASICS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:complex. laurent_const complex_ring c IN ring_carrier
         (x0_function_field_full complex_ring n)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; field_extension; ring_monomorphism;
                  ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(modular_jq complex_ring) IN ring_carrier
        (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `(emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)
        ->(((1->num)->complex)#((1->num)->complex)->bool)) w x IN ring_carrier
        (laurent_field complex_ring)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism ((x0_function_field_full complex_ring n),
         (laurent_field complex_ring))
                     ((emb:complex->(((1->num)->complex)#((1->num)->complex)->
                         bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                         w)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW])
          THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB] THEN
    SUBGOAL_THEN `~(complex_derivative klein_j w / (Cx(&2) * Cx pi * ii) =
                    Cx(&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) /\ ~(b = Cx(&0)) ==> ~(a / b = Cx(&0))`) THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w) IN
            ring_carrier (laurent_field complex_ring) /\
            ((complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w) = ring_0
            (laurent_field complex_ring) \/ &0 <= laurent_ord complex_ring
            (complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w)) /\
      laurent_coeff complex_ring (&0) (complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w) =
      complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)`
    MP_TAC THENL
     [REWRITE_TAC[imfg_c0] THEN
      MP_TAC(REWRITE_RULE[IN_ELIM_THM] (ISPECL
        [`\w. complex_derivative klein_j w /
         (Cx(&2) * Cx pi * ii)`; `w:complex`]
        imfg_tlb)) THEN SIMP_TAC[];
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
    MP_TAC(ISPEC `(complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w)`
        imfg_pinv)
            THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~((complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w) = ring_0
            (laurent_field complex_ring))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
      ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `(emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)
        ->(((1->num)->complex)#((1->num)->complex)->bool)) w x =
                  ring_mul (laurent_field complex_ring) (complex_taylor_laurent
                      f w) (ring_inv (laurent_field complex_ring)
                      (complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul (laurent_field complex_ring) ((emb:complex->(((1->
         num)->complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
         num)->complex)->bool)) w x) (complex_taylor_laurent
        (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w) =
                   complex_taylor_laurent f w` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_RID; RING_INV];
      ALL_TAC] THEN
    ALL_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `w:complex`] imfg_tlb) THEN
    MP_TAC(ISPECL [`klein_j`; `w:complex`] imfg_tlb) THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `laurent_const complex_ring (Cx(&1728)) IN {y:((1->num)->
        complex)#((1->num)->complex)->bool | y IN ring_carrier (laurent_field
        complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)}` ASSUME_TAC THENL
     [MATCH_MP_TAC imfg_pmem THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_LT_REFL]; ALL_TAC]
          THEN
    SUBGOAL_THEN `laurent_coeff complex_ring (&0) (laurent_const complex_ring
        (Cx(&1728))) = Cx(&1728)` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`(complex_taylor_laurent (f:complex->complex) (w:complex))`;
        `ring_inv (laurent_field complex_ring) (complex_taylor_laurent (\w.
        complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w)`] phm) THEN
    ASM_REWRITE_TAC[imfg_c0] THEN STRIP_TAC THEN
    MP_TAC(SPECL
           [`ring_mul (laurent_field complex_ring) (complex_taylor_laurent
        (f:complex->complex) (w:complex))
            (ring_inv (laurent_field complex_ring)
        (complex_taylor_laurent
         (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi
        * ii)) w))`; `2 * M`] php) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(complex_taylor_laurent klein_j (w:complex))`; `M + 1`] php)
        THEN
    ASM_REWRITE_TAC[imfg_c0] THEN STRIP_TAC THEN
    MP_TAC(SPECL
           [`(complex_taylor_laurent klein_j (w:complex))`; `(laurent_const
        complex_ring (Cx(&1728)))`] phs) THEN
    ASM_REWRITE_TAC[imfg_c0] THEN STRIP_TAC THEN
    MP_TAC(SPECL
           [`ring_sub (laurent_field complex_ring) (complex_taylor_laurent
        klein_j (w:complex)) (laurent_const complex_ring (Cx(&1728)))`;
        `M:num`]
        php) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`ring_pow (laurent_field complex_ring) (ring_mul (laurent_field
         complex_ring)
             (complex_taylor_laurent (f:complex->complex) (w:complex))
         (ring_inv (laurent_field complex_ring) (complex_taylor_laurent (\w.
         complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w))) (2 * M)`;
      `ring_pow (laurent_field complex_ring) (complex_taylor_laurent klein_j
          (w:complex)) (M + 1)`] phm) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`ring_mul (laurent_field complex_ring) (ring_pow (laurent_field
         complex_ring) (ring_mul (laurent_field complex_ring)
         (complex_taylor_laurent (f:complex->complex) (w:complex)) (ring_inv
         (laurent_field complex_ring) (complex_taylor_laurent (\w.
         complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) w))) (2 * M))
        (ring_pow (laurent_field complex_ring) (complex_taylor_laurent klein_j
            (w:complex)) (M + 1))`;
      `ring_pow (laurent_field complex_ring) (ring_sub (laurent_field
          complex_ring) (complex_taylor_laurent klein_j (w:complex))
              (laurent_const
          complex_ring (Cx(&1728)))) M`] phm) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]) in
  let imfg_i2b =
    let pha = CONJUNCT1 imfg_phom
    and phm = CONJUNCT1(CONJUNCT2(CONJUNCT2 imfg_phom))
    and php = CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 imfg_phom)))
    and phsum = CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 imfg_phom))) in
    prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool) (f:complex->complex)
      (M:num).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism ((x0_function_field_full complex_ring n),
              (laurent_field complex_ring)) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z)
                  /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\
       integral_element
           ((subring_generated (x0_function_field_full complex_ring
           n) (ring_inv (x0_function_field_full complex_ring n) (modular_jq
           complex_ring) INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))),
            (x0_function_field_full complex_ring n)) I (ring_mul
            (x0_function_field_full complex_ring n) (ring_mul
            (x0_function_field_full complex_ring n) (ring_pow
            (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M))
       ==> ?C:real. !w:complex.
             w IN upper_halfplane /\ &1 <= norm(klein_j w) /\
             ~(complex_derivative klein_j w = Cx(&0)) /\
             ring_mul (laurent_field complex_ring) (emb w x)
                 (complex_taylor_laurent (\w. complex_derivative klein_j w /
                 (Cx(&2) * Cx pi * ii)) w) = (complex_taylor_laurent
                 (f:complex->complex) (w:complex))
             ==> norm
                 (((f:complex->complex) w / (complex_derivative klein_j w /
        (Cx(&2) * Cx pi * ii))) pow (2 * M) * klein_j w pow (M + 1) *
        (klein_j w - Cx(&1728)) pow M) <= C`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "H") MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `ring_homomorphism((subring_generated (x0_function_field_full
        complex_ring n) (ring_inv (x0_function_field_full complex_ring n)
        (modular_jq complex_ring) INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))),
            (x0_function_field_full complex_ring n)) I` ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_ELEMENT_EXPLICIT th])
        THEN
    REWRITE_TAC[I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:num`
      (X_CHOOSE_THEN `c:num->(((1->num)->complex)#((1->num)->complex)->bool)`
          STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `!i. i < d
        ==> (c:num->(((1->num)->complex)#((1->num)->complex)
        ->bool)) i IN ring_carrier (x0_function_field_full complex_ring n) /\
        ?C. !w:complex. w IN upper_halfplane /\ &1 <= norm(klein_j w)
            ==> (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
                (((1->num)->complex)#((1->num)->complex)->bool)) w (c i) IN
                {y:((1->num)->complex)#((1->num)->complex)->bool | y IN
                ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
                norm(laurent_coeff complex_ring (&0) (emb w (c i))) <= C`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`]
          imfg_r2b) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `Cf:num->real` o REWRITE_RULE
        [RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    MP_TAC(ISPECL [`Cf:num->real`; `{i:num | i < d}`]
      UPPER_BOUND_FINITE_SET_REAL) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    EXISTS_TAC `&1 + &d * abs(a:real)` THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "H" (MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
      [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
       RING_HOMOMORPHISM_POW]) THEN
    MP_TAC(ISPECL [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`;
        `x:((1->num)->complex)#((1->num)->complex)->bool`; `f:complex->complex`;
        `M:num`;
                   `w:complex`] imfg_ez0) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. i < d ==> (emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w
        ((c:num->(((1->num)->complex)#((1->num)->complex)->bool)) i) IN {y:((1->
        num)->complex)#((1->num)->complex)->bool | y IN ring_carrier
        (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
          norm(laurent_coeff complex_ring (&0) (emb w (c i))) <= a`
    ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < d ==>
          (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
              num)->complex)#((1->num)->complex)->bool)) w (ring_mul
              (x0_function_field_full complex_ring n) ((c:num->(((1->num)->
              complex)#((1->num)->complex)->bool)) i) (ring_pow
              (x0_function_field_full complex_ring n) (ring_mul
              (x0_function_field_full complex_ring n) (ring_mul
              (x0_function_field_full complex_ring n) (ring_pow
              (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) i)) IN {y:((1->num)->complex)#((1->num)->complex)->bool | y IN
            ring_carrier (laurent_field complex_ring) /\
            (y = ring_0 (laurent_field complex_ring) \/
             &0 <= laurent_ord complex_ring y)} /\
          laurent_coeff complex_ring (&0)
            (emb w (ring_mul (x0_function_field_full complex_ring n) (c i)
                (ring_pow (x0_function_field_full complex_ring n) (ring_mul
                (x0_function_field_full complex_ring n) (ring_mul
                (x0_function_field_full complex_ring n) (ring_pow
                (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) i))) =
          laurent_coeff complex_ring (&0) (emb w (c i)) *
              (((f:complex->complex)
              w / (complex_derivative klein_j w /
        (Cx(&2) * Cx pi * ii))) pow (2 * M) * klein_j w pow (M + 1) *
        (klein_j w - Cx(&1728)) pow M) pow i`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->(((1->num)->complex)#((1->num)->complex)->bool)) i
          IN ring_carrier (x0_function_field_full complex_ring n)` ASSUME_TAC
          THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW] THEN
      MP_TAC(SPECL [`(emb:complex->(((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w (ring_mul
          (x0_function_field_full complex_ring n) (ring_mul
          (x0_function_field_full complex_ring n) (ring_pow
          (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M))`; `i:num`] php) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(SPECL [`(emb:complex->(((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w ((c:num->
          (((1->num)->complex)#((1->num)->complex)->bool)) i)`;
                    `ring_pow (laurent_field complex_ring) ((emb:complex->(((1->
                        num)->complex)#((1->num)->complex)->bool)->(((1->num)->
                        complex)#((1->num)->complex)->bool)) w (ring_mul
                        (x0_function_field_full complex_ring n) (ring_mul
                        (x0_function_field_full complex_ring n) (ring_pow
                        (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M))) i`] phm) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
      [`\i. ring_mul (x0_function_field_full complex_ring n) ((c:num->(((1->num)
          ->complex)#((1->num)->complex)->bool)) i) (ring_pow
          (x0_function_field_full complex_ring n) (ring_mul
          (x0_function_field_full complex_ring n) (ring_mul
          (x0_function_field_full complex_ring n) (ring_pow
          (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) i)`;
       `{i:num | i < d}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN ASM_MESON_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_TAC] THEN
    FIRST_X_ASSUM(fun th -> if rand(concl th) = `ring_0 (x0_function_field_full
        complex_ring n)`
      then MP_TAC(AP_TERM `(emb:complex->(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w`
          th) else failwith "rel") THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
    MP_TAC(SPECL [`(emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)
        ->(((1->num)->complex)#((1->num)->complex)->bool)) w (ring_mul
        (x0_function_field_full complex_ring n) (ring_mul
        (x0_function_field_full complex_ring n) (ring_pow
        (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M))`; `d:num`] php) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`\j. (emb:complex->(((1->num)->complex)#((1->num)->complex)->
        bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w (ring_mul
        (x0_function_field_full complex_ring n) ((c:num->(((1->num)->complex)#
        ((1->num)->complex)->bool)) j)
                     (ring_pow (x0_function_field_full complex_ring n) (ring_mul
                         (x0_function_field_full complex_ring n) (ring_mul
                         (x0_function_field_full complex_ring n) (ring_pow
                         (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) j))`; `{i:num | i < d}`] phsum) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    MP_TAC(SPECL [`ring_pow (laurent_field complex_ring) ((emb:complex->(((1->
        num)->complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
        num)->complex)->bool)) w (ring_mul (x0_function_field_full complex_ring
        n) (ring_mul (x0_function_field_full complex_ring n) (ring_pow
        (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M))) d`;
                  `ring_sum (laurent_field complex_ring) {i:num | i < d} (\j.
                      (emb:complex->(((1->num)->complex)#((1->num)->complex)->
                      bool)->(((1->num)->complex)#((1->num)->complex)->bool)) w
                     (ring_mul (x0_function_field_full complex_ring n) ((c:num->
                         (((1->num)->complex)#((1->num)->complex)->bool)) j)
                         (ring_pow (x0_function_field_full complex_ring n)
                         (ring_mul (x0_function_field_full complex_ring n)
                         (ring_mul (x0_function_field_full complex_ring n)
                         (ring_pow (x0_function_field_full complex_ring n) x (2
                         * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) j)))`]
      pha) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    SUBGOAL_THEN `vsum {i:num | i < d} (\i. laurent_coeff complex_ring (&0)
         ((emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
             num)->complex)#((1->num)->complex)->bool)) w (ring_mul
             (x0_function_field_full complex_ring n) ((c:num->(((1->num)->
             complex)#((1->num)->complex)->bool)) i) (ring_pow
             (x0_function_field_full complex_ring n) (ring_mul
             (x0_function_field_full complex_ring n) (ring_mul
             (x0_function_field_full complex_ring n) (ring_pow
             (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) i)))) =
       vsum {i:num | i < d}
         (\i. laurent_coeff complex_ring (&0) (emb w (c i)) * (((f:complex->
             complex) w / (complex_derivative klein_j w /
        (Cx(&2) * Cx pi * ii))) pow (2 * M) * klein_j w pow (M + 1) *
        (klein_j w - Cx(&1728)) pow M) pow i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`d:num`;
      `\i. laurent_coeff complex_ring (&0) ((emb:complex->(((1->num)->complex)#
          ((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
          bool)) w ((c:num->(((1->num)->complex)#((1->num)->complex)->bool)) i))
          `;
      `(((f:complex->complex) w / (complex_derivative klein_j w /
        (Cx(&2) * Cx pi * ii))) pow (2 * M) * klein_j w pow (M + 1) *
        (klein_j w - Cx(&1728)) pow M)`; `abs(a:real)`; `&1:real`] imfg_cb)
        THEN
    ASM_REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID; REAL_ABS_POS; REAL_POS] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) <= a ==> x <= abs a`) THEN
    ASM_SMT_TAC[]) in
  let imfg_qdj = prove
   (`?c. &0 < c /\
         !z. c <= Im z
             ==> norm(nome (&1) z *
                      complex_derivative klein_j z / (Cx(&2) * Cx pi * ii) +
                      Cx(&1)) < &1 / &2`,
    X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC JINV_QEXPANSION THEN
    MP_TAC(ISPECL [`\n. Cx((a:num->real) n)`; `klein_j`] imfg_dser) THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_KLEIN_J] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`;
      `\z. nome (&1) z * complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)`;
      `\k. Cx(real_of_int(&k - &1:int)) * Cx((a:num->real) k)`]
      QEXPANSION_LIMIT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01; GSYM COMPLEX_MUL_ASSOC] THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `&1 / &2`)] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[int_sub_th; int_of_num_th] THEN
    SUBGOAL_THEN `Cx(&0 - &1) * Cx(&1) = --Cx(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_SUB_RNEG]]) in
  let imfg_sbd = prove
   (`!(A:mat2) (f:complex->complex) (z:complex) (M:num).
       A IN group_carrier modular_group /\ z IN upper_halfplane
       ==>
       (f (fractional_linear A z) /
        (complex_derivative klein_j (fractional_linear A z) /
             (Cx(&2) * Cx pi * ii))) pow (2 * M) *
           klein_j (fractional_linear A z) pow (M + 1) *
           (klein_j (fractional_linear A z) - Cx(&1728)) pow M =
           (modular_slash (&2) A f z / (complex_derivative klein_j z /
             (Cx(&2) * Cx pi * ii))) pow (2 * M) *
           klein_j z pow (M + 1) * (klein_j z - Cx(&1728)) pow M`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR; imfg_djinv] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; complex_div; COMPLEX_INV_MUL;
                COMPLEX_INV_INV] THEN
    CONV_TAC COMPLEX_RING) in
  let imfg_rbr =
    let pos v = MP_TAC(SPECL [`t:real`; v] (CONJUNCT1 REAL_LT_MUL_EQ)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REAL_ARITH_TAC in
    prove
   (`!(a:real) (d:real) (j:real) (k:real) (t:real) (C:real) (M:num).
       &0 <= a /\ &0 < t /\ &1 / &2 < t * d /\ t * d < &3 / &2 /\
       &1 / &2 < t * j /\ &1 / &4 <= t * k /\
       (a / d) pow (2 * M) * j pow (M + 1) * k pow M <= C
       ==> (a pow 2 / &18) pow M <= &2 * C * t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (d:real)` ASSUME_TAC THENL [pos `d:real`; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (j:real)` ASSUME_TAC THENL [pos `j:real`; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (k:real)` ASSUME_TAC THENL [pos `k:real`; ALL_TAC] THEN
    SUBGOAL_THEN `((a:real) / d) pow (2 * M) * j pow (M + 1) * k pow M =
                  ((a / d) pow 2 * j * k) pow M * j` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_POW; REAL_POW_MUL; REAL_POW_ADD; REAL_POW_1]
         THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(d:real) pow 2 < &18 * j * k` ASSUME_TAC THENL
     [MP_TAC(SPECL [`(t:real) * d`; `&3 / &2:real`; `(t:real) * d`; `&3 /
         &2:real`] REAL_LT_MUL2) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPECL [`&1 / &2:real`; `(t:real) * j`; `&1 / &4:real`; `(t:real) *
          k`] REAL_LE_MUL2) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPECL [`(d:real) pow 2`; `&18 * (j:real) * k`; `(t:real) pow 2`]
          REAL_LT_LMUL_EQ) THEN
      ASM_SIMP_TAC[REAL_POW_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(a:real) pow 2 / &18 <= (a / d) pow 2 * j * k` ASSUME_TAC
        THENL
     [REWRITE_TAC[REAL_POW_DIV] THEN
      SUBGOAL_THEN `(a:real) pow 2 / d pow 2 * j * k = (a pow 2 * j * k) / d pow
          2`
      SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
      MP_TAC(SPECL [`(a:real) pow 2`; `(d:real) pow 2`; `&18 * (j:real) * k`]
          REAL_LE_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
          REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= ((a:real) / d) pow 2 * j * k` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(((a:real) / d) pow 2 * j * k) pow M` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_POS]; ALL_TAC] THEN
    MP_TAC(SPECL [`(((a:real) / d) pow 2 * j * k) pow M`; `&1 / &2:real`;
        `(t:real) * j`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`t:real`; `(((a:real) / d) pow 2 * j * k) pow M * j`;
        `C:real`]
      REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC) in
  let imfg_rb = prove
   (`!(s:complex) (u:complex) (J:complex) (D:complex) (C:real) (M:num).
       ~(u = Cx(&0)) /\ norm(u * D + Cx(&1)) < &1 / &2 /\
       norm(u * J - Cx(&1)) < &1 / &2 /\ norm u <= &1 / &6912 /\
       norm((s / D) pow (2 * M) * J pow (M + 1) * (J - Cx(&1728)) pow M) <= C
       ==> (norm s pow 2 / &18) pow M <= &2 * C * norm u`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`norm(s:complex)`; `norm(D:complex)`; `norm(J:complex)`;
                  `norm((J:complex) - Cx(&1728))`; `norm(u:complex)`; `C:real`;
                  `M:num`] imfg_rbr) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[NORM_POS_LE; GSYM COMPLEX_NORM_MUL; GSYM COMPLEX_NORM_POW;
                GSYM COMPLEX_NORM_DIV] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_LDISTRIB] THEN
    SUBGOAL_THEN `norm(Cx(&1)) = &1 /\ norm((u:complex) * Cx(&1728)) <= &1 / &4`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`(u:complex) * D`; `Cx(&1)`] (NORM_ARITH
     `!x y:complex. norm(x + y) < &1 / &2 /\ norm y = &1
                    ==> &1 / &2 < norm x /\ norm x < &3 / &2`)) THEN
    MP_TAC(ISPECL [`(u:complex) * J`; `Cx(&1)`] (NORM_ARITH
     `!x y:complex. norm(x - y) < &1 / &2 /\ norm y = &1
                    ==> &1 / &2 < norm x`)) THEN
    MP_TAC(ISPECL [`(u:complex) * J`; `(u:complex) * Cx(&1728)`] (NORM_ARITH
     `!x y:complex. &1 / &2 < norm x /\ norm y <= &1 / &4
                    ==> &1 / &4 <= norm(x - y)`)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  let imfg_cusp = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool) (f:complex->complex)
      (M:num).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism ((x0_function_field_full complex_ring n),
              (laurent_field complex_ring)) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z)
                  /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\
       integral_element
           ((subring_generated (x0_function_field_full complex_ring
           n) (ring_inv (x0_function_field_full complex_ring n) (modular_jq
           complex_ring) INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))),
            (x0_function_field_full complex_ring n)) I (ring_mul
            (x0_function_field_full complex_ring n) (ring_mul
            (x0_function_field_full complex_ring n) (ring_pow
            (x0_function_field_full complex_ring n) x (2 * M))
        (ring_pow (x0_function_field_full complex_ring n) (modular_jq
            complex_ring) (M + 1))) (ring_pow (x0_function_field_full
            complex_ring n) (ring_sub (x0_function_field_full complex_ring n)
            (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))
            M)) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_mul (laurent_field complex_ring) (emb z x)
                (complex_taylor_laurent
                  (\w. complex_derivative klein_j w / (Cx(&2) * Cx pi * ii)) z)
                      =
              complex_taylor_laurent f z)
       ==> !A. A IN group_carrier modular_group
           ==> ((modular_slash (&2) A f) --> Cx(&0)) at_im_posinfinity`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "T"))))) THEN
    MP_TAC(ISPECL [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`;
        `x:((1->num)->complex)#((1->num)->complex)->bool`; `f:complex->complex`;
        `M:num`]
      imfg_i2b) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "B"))
        THEN
    X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC QJ_LIMIT THEN
    X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC imfg_qdj THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    ABBREV_TAC `P = ((e:real) pow 2 / &18) pow M` THEN
    SUBGOAL_THEN `&0 < (P:real)` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_POW_LT THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&1:real`;
      `min (&1 / &6912) ((P:real) / (&2 * abs(C:real) + &2))`] QNOME_SMALL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `c3:real` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `c1 + c2 + c3:real` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `c1 <= Im z /\ c2 <= Im z /\ c3 <= Im z /\
        z IN upper_halfplane`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(nome (&1) z * klein_j z - Cx(&1)) < &1 / &2 /\
      norm(nome (&1) z * complex_derivative klein_j z / (Cx(&2) * Cx pi * ii) +
           Cx(&1)) < &1 / &2 /\
      norm(nome (&1) z) < min (&1 / &6912) ((P:real) / (&2 * abs(C:real) + &2))
          `
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(nome (&1) z = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_NZ; NORM_NOME; REAL_EXP_POS_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= norm(klein_j z)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`nome (&1) z * klein_j z`; `Cx(&1)`] (NORM_ARITH
        `!x y:complex. norm(x - y) < &1 / &2 /\ norm y = &1
                       ==> &1 / &2 < norm x`)) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_NORM_MUL] THEN
      MP_TAC(SPECL [`norm(nome (&1) z)`; `norm(klein_j z)`; `&1:real`]
        REAL_LE_LMUL) THEN
      REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(complex_derivative klein_j z = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `norm(nome (&1) z * complex_derivative klein_j z /
             (Cx(&2) * Cx pi * ii) + Cx(&1)) < &1 / &2` THEN
      ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                      COMPLEX_ADD_LID; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear A z IN upper_halfplane /\
        ~(automorphy_factor A z = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; JFAC_NONZERO_UHP;
                   SL2Z_DET_POS]; ALL_TAC] THEN
    REMOVE_THEN "B" (MP_TAC o SPEC `fractional_linear A z`) THEN
    MP_TAC(ISPECL [`A:mat2`; `f:complex->complex`; `z:complex`; `M:num`]
      imfg_sbd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR; imfg_djinv; COMPLEX_ENTIRE;
                 COMPLEX_POW_EQ_0] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`modular_slash (&2) A f z`; `nome (&1) z`; `klein_j z`;
      `complex_derivative klein_j z / (Cx(&2) * Cx pi * ii)`; `abs(C:real)`;
      `M:num`] imfg_rb) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C:real` THEN
        ASM_REWRITE_TAC[REAL_ABS_LE]];
      DISCH_TAC] THEN
    SUBGOAL_THEN `&2 * abs(C:real) * norm(nome (&1) z) < P` ASSUME_TAC THENL
     [MP_TAC(SPECL [`norm(nome (&1) z)`; `P:real`; `&2 * abs(C:real) + &2`]
        REAL_LT_RDIV_EQ) THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `norm(nome (&1) z) < (P:real) / (&2 * abs(C:real) + &2)`
      MP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPEC `nome (&1) z` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(norm(modular_slash (&2) A f z) pow 2 / &18) pow M <
        P` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `norm(modular_slash (&2) A f z) pow 2 / &18 <
        (e:real) pow 2 / &18`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `M:num` THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_POS]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(x:real) / &18 < y / &18 <=> x < y`] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]) in
  let imfg_fx = prove
   (`!(n:num) (emb:complex->(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)) (x:((1->num)->complex)#
       ((1->num)->complex)->bool).
       ~(n = 0) /\
       (!z:complex. z IN upper_halfplane
          ==> ring_homomorphism ((x0_function_field_full complex_ring n),
              (laurent_field complex_ring)) (emb z) /\
              (!c:complex. emb z (laurent_const complex_ring c) =
                           laurent_const complex_ring c) /\
              emb z (modular_jq complex_ring) =
                  complex_taylor_laurent klein_j z /\
              emb z (laurent_qexpand complex_ring n (modular_jq complex_ring))
                  =
              complex_taylor_laurent (\w:complex. klein_j(Cx(&n) * w)) z) /\
       x IN ring_carrier (x0_function_field_full complex_ring n) /\
       integral_element (subring_generated (x0_function_field_full complex_ring
           n)
         ((modular_jq complex_ring) INSERT IMAGE (laurent_const complex_ring)
             (ring_carrier complex_ring)),
         (x0_function_field_full complex_ring n)) I
        (ring_mul (x0_function_field_full complex_ring n) (ring_mul
            (x0_function_field_full complex_ring n) (ring_pow
            (x0_function_field_full complex_ring n) x 6) (ring_pow
            (x0_function_field_full complex_ring n) (modular_jq complex_ring)
                4)
            )
          (ring_pow (x0_function_field_full complex_ring n) (ring_sub
              (x0_function_field_full complex_ring n) (modular_jq complex_ring)
              (laurent_const complex_ring (Cx(&1728)))) 3))
       ==> ?f:complex->complex.
             f holomorphic_on upper_halfplane /\
             (!z. z IN upper_halfplane
                 ==> ring_mul (laurent_field complex_ring) (emb z x)
                      (complex_taylor_laurent
                        (\w. complex_derivative klein_j w /
                         (Cx(&2) * Cx pi * ii))
                            z) =
                     complex_taylor_laurent f z) /\
             (!(A:mat2) (z:complex). A IN congruence_subgroup_0 n /\
              z IN upper_halfplane
                 ==> f (fractional_linear A z) =
                     automorphy_factor A z pow 2 * f z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `x = ring_0 (x0_function_field_full complex_ring n)` THENL
     [EXISTS_TAC `\w:complex. Cx(&0)` THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_MUL_RZERO;
                  COMPLEX_TAYLOR_LAURENT_CONST] THEN
      SUBGOAL_THEN `laurent_const complex_ring (Cx(&0)) = ring_0 (laurent_field
          complex_ring)`
      SUBST1_TAC THENL
       [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
        REWRITE_TAC[FIELD_COMPLEX_RING] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[COMPLEX_TAYLOR_LAURENT];
      MATCH_MP_TAC imfg_hol THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(n:num) (M:num) (x:((1->num)->complex)#((1->num)->complex)->bool).
         ~(n = 0) /\ x IN ring_carrier (x0_function_field_full complex_ring n)
             /\
            integral_element
              (subring_generated (x0_function_field_full complex_ring n)
                (modular_jq complex_ring INSERT
                 IMAGE (laurent_const complex_ring)
                     (ring_carrier complex_ring))
                     ,
               x0_function_field_full complex_ring n) I
              (ring_mul (x0_function_field_full complex_ring n)
                (ring_mul (x0_function_field_full complex_ring n)
                  (ring_pow (x0_function_field_full complex_ring n) x 6)
                  (ring_pow (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring) 4))
                (ring_pow (x0_function_field_full complex_ring n)
                  (ring_sub (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring)
                    (laurent_const complex_ring (Cx(&1728)))) 3)) /\
             integral_element
              (subring_generated (x0_function_field_full complex_ring n)
                (ring_inv (x0_function_field_full complex_ring n)
                   (modular_jq complex_ring) INSERT
                 IMAGE (laurent_const complex_ring)
                     (ring_carrier complex_ring))
                     ,
               x0_function_field_full complex_ring n) I
              (ring_mul (x0_function_field_full complex_ring n)
                (ring_mul (x0_function_field_full complex_ring n)
                  (ring_pow (x0_function_field_full complex_ring n) x
                    (2 * M))
                  (ring_pow (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring) (M + 1)))
                (ring_pow (x0_function_field_full complex_ring n)
                  (ring_sub (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring)
                    (laurent_const complex_ring (Cx(&1728))))
                  M))
         ==> ?f:complex->complex.
               cusp_form 2 (congruence_subgroup_0 n) f /\
               !i:int. laurent_coeff complex_ring i
                  (ring_mul (laurent_field complex_ring)
                   x
                   (laurent_theta complex_ring (modular_jq complex_ring))) =
                 if &0 <=
                     i then qcoefficient (&1) f (num_of_int i) else Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `n:num` imfg_emb) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `(emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`) THEN
    MP_TAC(SPECL [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`;
        `x:((1->num)->complex)#((1->num)->complex)->bool`] imfg_fx) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:complex->complex` THEN
    SUBGOAL_THEN
     `!A. A IN group_carrier modular_group
         ==> ((modular_slash (&2) A (f:complex->complex)) --> Cx(&0))
             at_im_posinfinity`
    ASSUME_TAC THENL
     [MATCH_MP_TAC imfg_cusp THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `(emb:complex->(((1->num)->complex)#((1->
          num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)
          )`; `x:((1->num)->complex)#((1->num)->complex)->bool`; `M:num`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 n) (f:complex->complex)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; SLASH_APPLY] THEN
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` ASSUME_TAC THENL
       [SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` MP_TAC THENL
         [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
          REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN DISCH_TAC] THEN
        MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_REWRITE_TAC[] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_POW_EQ_0;
                   ARITH_EQ; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC imfg_qexp THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `(emb:complex->(((1->num)->complex)#((1->num)
        ->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`]
        THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QCOEFF THEN ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_1 THEN
      MAP_EVERY EXISTS_TAC [`2`; `n:num`; `\A:mat2. Cx(&1)`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
      ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
      SUBGOAL_THEN
      `((modular_slash (&2) (ring_matrix_1 integer_ring) (f:complex->complex))
        --> Cx(&0)) at_im_posinfinity
          `
      MP_TAC THENL
       [ASM_SIMP_TAC[MAT2_ID_IN_SL2Z];
        REWRITE_TAC[SLASH_ID; VANISHING_IMP_BOUNDED_AT_INFINITY]]]);;

(* ------------------------------------------------------------------------- *)
(* X0_REGDIFF_CUSP_FORM                                                      *)
(* ------------------------------------------------------------------------- *)

let X0_REGDIFF_CUSP_FORM = prove
 (`!(n:num) deta.
       ~(n = 0) /\
       deta IN
       {om | om IN group_carrier
                    (FST(kahler_module
                          (complex_ring,x0_function_field_full complex_ring n)
                          (laurent_const complex_ring))) /\
             !w. curve_place
                   (complex_ring,x0_function_field_full complex_ring n)
                   (laurent_const complex_ring) w
                 ==> ?f. f IN w /\
                         om = SND(kahler_module
                                   (complex_ring,
                                    x0_function_field_full complex_ring n)
                                   (laurent_const complex_ring)) f
                               (kahler_d
                                 (complex_ring,
                                  x0_function_field_full complex_ring n)
                                 (laurent_const complex_ring)
                                 (curve_uniformizer
                                   (x0_function_field_full complex_ring n)
                                   w))}
       ==> ?f:complex->complex.
             cusp_form 2 (congruence_subgroup_0 n) f /\
             !i:int. laurent_coeff complex_ring i
                (ring_mul (laurent_field complex_ring)
                 (curve_kahler_coeff
                   (complex_ring,x0_function_field_full complex_ring n)
                   (laurent_const complex_ring) (modular_jq complex_ring) deta)
                 (laurent_theta complex_ring (modular_jq complex_ring))) =
               if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`complex_ring`; `(x0_function_field_full complex_ring n)`;
      `laurent_const complex_ring`; `(modular_jq complex_ring)`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; FIELD_COMPLEX_RING;
               X0_FULL_JQ_TRANSCENDENTAL; X0_FULL_SEPARABLE_OVER_JQ] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 th))) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC X0_FULL_INTEGRAL_CUSP_FORM THEN
  EXISTS_TAC `dedekind_psi n` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X0_FULL_REGDIFF_INTEGRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GAMMA0_GENUS_FORMULA_LE_DIM_S2                                            *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_GENUS_FORMULA_LE_DIM_S2 =
  let imfg_gen = prove
   (`!n:num. ~(n = 0)
             ==> gamma0_genus_formula n <=
                 &(curve_genus (complex_ring,(x0_function_field_full
                     complex_ring n)) (laurent_const complex_ring))`,
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC X0_FULL_GENUS_GE_FORMULA_OF_PLACES THEN
    MAP_EVERY EXISTS_TAC
     [`{w:(((1->num)->complex)#((1->num)->complex)->bool)->bool | curve_place
         (complex_ring,(x0_function_field_full complex_ring n)) (laurent_const
         complex_ring)
                         w /\ &0 < curve_ord (x0_function_field_full
                             complex_ring n) w (modular_jq complex_ring)}`;
      `{w:(((1->num)->complex)#((1->num)->complex)->bool)->bool | curve_place
          (complex_ring,(x0_function_field_full complex_ring n)) (laurent_const
          complex_ring)
                         w /\ &0 < curve_ord (x0_function_field_full
                             complex_ring n) w (ring_sub (x0_function_field_full
                             complex_ring n) (modular_jq complex_ring)
                             (laurent_const complex_ring (Cx(&1728))))}`;
      `{w:(((1->num)->complex)#((1->num)->complex)->bool)->bool | curve_place
          (complex_ring,(x0_function_field_full complex_ring n)) (laurent_const
          complex_ring)
                         w /\ curve_ord (x0_function_field_full complex_ring n)
                             w (modular_jq complex_ring) < &0}`] THEN
    ASM_SIMP_TAC[X0_J0_PLACES_LE; X0_J1728_PLACES_LE] THEN
    MATCH_MP_TAC X0_CUSP_PLACES_LE THEN
    EXISTS_TAC `(x0_function_field_full complex_ring n)` THEN ASM_REWRITE_TAC[])
        in
  let imfg_fbas = prove
   (`!k (G:B group) (e:A->B->B) s.
          field k /\ module k (G,e) /\ submodule k (G,e) s /\
          finitely_generated_module k (submodule_generated k (G,e) s)
          ==> ?b. FINITE b /\ b SUBSET s /\ module_independent k (G,e) b /\
                  module_dimension k (submodule_generated k (G,e) s) = CARD b`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `submodule_generated k (G,e) s =
                  (subgroup_generated G s,(e:A->B->B))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [REWRITE_TAC[submodule_generated; PAIR_EQ] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `module k (subgroup_generated G s,(e:A->B->B))` ASSUME_TAC
    THENL [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `subgroup_generated G (s:B->bool)`; `e:A->B->B`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:B->bool` THEN
    SUBGOAL_THEN `(b:B->bool) SUBSET s` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o
        CONJUNCT1 o GEN_REWRITE_RULE I [module_basis]) THEN
      MATCH_MP_TAC(SET_RULE `(t:B->bool) = u ==> b SUBSET t ==> b SUBSET u`)
          THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                     `b:B->bool`]
        MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [module_basis]);
      MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN ASM_REWRITE_TAC[]]) in
  let imfg_rbas = prove
   (`!n:num. ~(n = 0)
       ==> ?b:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
           complex)#((1->num)->complex)->bool))->bool)->bool.
             FINITE b /\ b SUBSET {om:(((((1->num)->complex)#((1->num)->complex)
                 ->bool)->(((1->num)->complex)#((1->num)->complex)->bool))->
                 bool) | om IN group_carrier (FST (kahler_module (complex_ring,
                 (x0_function_field_full complex_ring n)) (laurent_const
                 complex_ring))) /\
     (!w. curve_place (complex_ring,(x0_function_field_full complex_ring n))
         (laurent_const complex_ring) w
          ==> ?f. f IN w /\ om = SND (kahler_module (complex_ring,
              (x0_function_field_full complex_ring n)) (laurent_const
              complex_ring)) f
                   (kahler_d (complex_ring,(x0_function_field_full complex_ring
                       n)) (laurent_const complex_ring)
                     (curve_uniformizer (x0_function_field_full complex_ring n)
                         w)))} /\
             CARD b = curve_genus (complex_ring,(x0_function_field_full
                 complex_ring n)) (laurent_const complex_ring) /\
             !c:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
                 complex)#((1->num)->complex)->bool))->bool)->complex.
                group_sum (FST (kahler_module (complex_ring,
                    (x0_function_field_full complex_ring n)) (laurent_const
                    complex_ring))) b
                  (\x. SND (kahler_module (complex_ring,(x0_function_field_full
                      complex_ring n)) (laurent_const complex_ring))
                      (laurent_const complex_ring (c x)) x) =
                group_id (FST (kahler_module (complex_ring,
                    (x0_function_field_full complex_ring n)) (laurent_const
                    complex_ring)))
                ==> !x. x IN b ==> c x = Cx(&0)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `field_extension (complex_ring,(x0_function_field_full complex_ring n))
         (laurent_const complex_ring)`
    ASSUME_TAC THENL
     [SIMP_TAC[X0_FULL_FIELD_EXTENSION; FIELD_COMPLEX_RING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `(x0_function_field_full complex_ring n)`;
        `laurent_const complex_ring`]
      CURVE_REGULAR_DIFFERENTIALS_DIMENSION) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
      X0_FULL_FINITELY_GENERATED; X0_FULL_CURVE_OVER;
      X0_FULL_CANONICAL_DIVISOR] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `FST (kahler_module (complex_ring,
        (x0_function_field_full complex_ring n)) (laurent_const complex_ring))`;
      `\c y. SND (kahler_module (complex_ring,(x0_function_field_full
          complex_ring n)) (laurent_const complex_ring)) (laurent_const
          complex_ring c) y`; `{om:(((((1->num)->complex)#((1->num)->complex)->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool) | om IN
          group_carrier (FST (kahler_module (complex_ring,
          (x0_function_field_full complex_ring n)) (laurent_const complex_ring))
          ) /\
     (!w. curve_place (complex_ring,(x0_function_field_full complex_ring n))
         (laurent_const complex_ring) w
          ==> ?f. f IN w /\ om = SND (kahler_module (complex_ring,
              (x0_function_field_full complex_ring n)) (laurent_const
              complex_ring)) f
                   (kahler_d (complex_ring,(x0_function_field_full complex_ring
                       n)) (laurent_const complex_ring)
                     (curve_uniformizer (x0_function_field_full complex_ring n)
                         w)))}`] imfg_fbas) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; KAHLER_MODULE_RESTRICT_SCALARS;
                 CURVE_REGULAR_DIFFS_SUBMODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(((((1->num)->complex)#((1->num)->complex)->
        bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)
        ->complex)#((1->num)->complex)->bool))->bool)->bool` THEN
        ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    X_GEN_TAC `c:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool))->bool)->complex` THEN DISCH_TAC
        THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:(((((1->num)->complex)#((1->num)->complex)
        ->bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool)->bool`;
        `c:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool))->bool)->complex`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [module_independent]) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; COMPLEX_RING_CLAUSES; IN_UNIV]) in
  let imfg_cl0 = prove
   (`!(n:num) (i:int).
       ~(n = 0)
       ==> laurent_coeff complex_ring i
            (ring_mul (laurent_field complex_ring)
              (curve_kahler_coeff (complex_ring,(x0_function_field_full
                  complex_ring n)) (laurent_const complex_ring)
                (modular_jq complex_ring) (group_id (FST (kahler_module
                    (complex_ring,(x0_function_field_full complex_ring n))
                    (laurent_const complex_ring)))))
              (laurent_theta complex_ring (modular_jq complex_ring))) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `(x0_function_field_full complex_ring n)`;
        `laurent_const complex_ring`; `(modular_jq complex_ring)`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; FIELD_COMPLEX_RING;
                 X0_FULL_JQ_TRANSCENDENTAL; X0_FULL_SEPARABLE_OVER_JQ] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0 (x0_function_field_full complex_ring n)` o
        CONJUNCT2) THEN
    SIMP_TAC[RING_0; KAHLER_MODULE_SMUL_0; KAHLER_D_IN_CARRIER;
             X0_FULL_FIELD_EXTENSION; FIELD_COMPLEX_RING; X0_FULL_MODULAR_JQ]
                 THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ring_0 (x0_function_field_full complex_ring n) = ring_0
        (laurent_field complex_ring)` SUBST1_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
        THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`complex_ring`; `(modular_jq complex_ring)`] LAURENT_THETA)
        THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    MP_TAC(ISPECL [`complex_ring`; `ring_0 (laurent_field complex_ring)`;
        `ring_0 (laurent_field complex_ring)`; `i:int`]
      LAURENT_COEFF_ADD) THEN
    SIMP_TAC[FIELD_COMPLEX_RING; RING_0; RING_ADD_LZERO; COMPLEX_RING_CLAUSES]
        THEN
    CONV_TAC COMPLEX_RING) in
  let imfg_lcm = prove
   (`!(k:A ring) c (w:((1->num)->A)#((1->num)->A)->bool) i.
          field k /\ c IN ring_carrier k /\ w IN ring_carrier(laurent_field k)
          ==> laurent_coeff k i
                (ring_mul (laurent_field k) (laurent_const k c) w) =
              ring_mul k c (laurent_coeff k i w)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                   `w:((1->num)->A)#((1->num)->A)->bool`;
                   `num_of_int(abs b)`; `i:int`] LAURENT_COEFF_MUL) THEN
    SUBGOAL_THEN `&(num_of_int(abs b)) = abs(b:int)` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THENL
       [COND_CASES_TAC THEN
        ASM_MESON_TAC[INT_ARITH `!j b:int. j < --abs b ==> ~(j = &0)`];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) {j:int | --abs b <= j /\ j <= i + abs b}
        (\j. if j = &0
             then ring_mul k (c:A)
                    (laurent_coeff k i (w:((1->num)->A)#((1->num)->A)->bool))
             else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER; INT_SUB_RZERO];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `laurent_coeff k i (w:((1->num)->A)#((1->num)->A)->bool) =
                    ring_0 k` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_RZERO]]]) in
  let imfg_cl1 = prove
   (`!(n:num) (y:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
       complex)#((1->num)->complex)->bool))->bool)) (om:(((((1->num)->complex)#
       ((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
       bool))->bool)) (a:complex) (i:int).
       ~(n = 0) /\ y IN group_carrier (FST (kahler_module (complex_ring,
           (x0_function_field_full complex_ring n)) (laurent_const complex_ring)
           )) /\ om IN group_carrier (FST (kahler_module (complex_ring,
           (x0_function_field_full complex_ring n)) (laurent_const complex_ring)
           ))
       ==> laurent_coeff complex_ring i
            (ring_mul (laurent_field complex_ring)
              (curve_kahler_coeff (complex_ring,(x0_function_field_full
                  complex_ring n)) (laurent_const complex_ring)
                (modular_jq complex_ring) (group_mul (FST (kahler_module
                    (complex_ring,(x0_function_field_full complex_ring n))
                    (laurent_const complex_ring))) (SND (kahler_module
                    (complex_ring,(x0_function_field_full complex_ring n))
                    (laurent_const complex_ring)) (laurent_const complex_ring a)
                    y)
                       om))
              (laurent_theta complex_ring (modular_jq complex_ring))) =
           a * laurent_coeff complex_ring i
                (ring_mul (laurent_field complex_ring)
                  (curve_kahler_coeff (complex_ring,(x0_function_field_full
                      complex_ring n))
                    (laurent_const complex_ring) (modular_jq complex_ring) y)
                  (laurent_theta complex_ring (modular_jq complex_ring))) +
           laurent_coeff complex_ring i
                (ring_mul (laurent_field complex_ring)
                  (curve_kahler_coeff (complex_ring,(x0_function_field_full
                      complex_ring n))
                    (laurent_const complex_ring) (modular_jq complex_ring) om)
                  (laurent_theta complex_ring (modular_jq complex_ring)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `laurent_const complex_ring a IN ring_carrier
        (x0_function_field_full complex_ring n)` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; field_extension; ring_monomorphism;
                  ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN ring_carrier (x0_function_field_full complex_ring n)
        ==> z IN ring_carrier (laurent_field complex_ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; subfield_of; subring_of; SUBSET] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `(x0_function_field_full complex_ring n)`;
        `laurent_const complex_ring a`; `y:(((((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool)
        `;
                   `om:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                       num)->complex)#((1->num)->complex)->bool))->bool)`]
                       X0_DIFF_QEXP_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ring_add (x0_function_field_full complex_ring n) = ring_add
        (laurent_field complex_ring) /\ ring_mul (x0_function_field_full
        complex_ring n) = ring_mul (laurent_field complex_ring)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
        THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`complex_ring`; `(modular_jq complex_ring)`] LAURENT_THETA)
        THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `th = laurent_theta complex_ring (modular_jq complex_ring)` THEN
    ABBREV_TAC `cy = curve_kahler_coeff (complex_ring,(x0_function_field_full
        complex_ring n))
                       (laurent_const complex_ring) (modular_jq complex_ring) y`
                           THEN
    ABBREV_TAC `co = curve_kahler_coeff (complex_ring,(x0_function_field_full
        complex_ring n))
                       (laurent_const complex_ring) (modular_jq complex_ring)
                           om` THEN
    SUBGOAL_THEN `cy IN ring_carrier (laurent_field complex_ring) /\ co IN
        ring_carrier (laurent_field complex_ring) /\
                  laurent_const complex_ring a IN ring_carrier (laurent_field
                      complex_ring)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["cy"; "co"] THEN
      ASM_SMT_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL; GSYM RING_MUL_ASSOC;
                 LAURENT_COEFF_ADD; FIELD_COMPLEX_RING; imfg_lcm; IN_UNIV;
                 COMPLEX_RING_CLAUSES]) in
  let imfg_clin = prove
   (`!(n:num) (c:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
       complex)#((1->num)->complex)->bool))->bool)->complex) (i:int).
       ~(n = 0)
       ==> !b. FINITE b
               ==> b SUBSET group_carrier (FST (kahler_module (complex_ring,
                   (x0_function_field_full complex_ring n)) (laurent_const
                   complex_ring)))
               ==> laurent_coeff complex_ring i
                    (ring_mul (laurent_field complex_ring)
                      (curve_kahler_coeff (complex_ring,(x0_function_field_full
                          complex_ring n))
                        (laurent_const complex_ring) (modular_jq complex_ring)
                        (group_sum (FST (kahler_module (complex_ring,
                            (x0_function_field_full complex_ring n))
                            (laurent_const complex_ring))) b
                          (\x. SND (kahler_module (complex_ring,
                              (x0_function_field_full complex_ring n))
                              (laurent_const complex_ring)) (laurent_const
                              complex_ring (c x)) x)))
                      (laurent_theta complex_ring (modular_jq complex_ring))) =
                   vsum b (\x. c x * laurent_coeff complex_ring i
                            (ring_mul (laurent_field complex_ring)
                              (curve_kahler_coeff (complex_ring,
                                  (x0_function_field_full complex_ring n))
                                (laurent_const complex_ring) (modular_jq
                                    complex_ring) x)
                              (laurent_theta complex_ring (modular_jq
                                  complex_ring))))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!a. laurent_const complex_ring a IN ring_carrier
        (x0_function_field_full complex_ring n)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; field_extension; ring_monomorphism;
                  ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group (FST (kahler_module (complex_ring,
        (x0_function_field_full complex_ring n)) (laurent_const complex_ring)))`
        ASSUME_TAC THENL
     [ACCEPT_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP (ISPECL
       [`complex_ring`; `(x0_function_field_full complex_ring n)`;
           `laurent_const complex_ring`] KAHLER_MODULE_PAIR));
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS); VSUM_CLAUSES;
                   COMPLEX_VEC_0;
                   imfg_cl0];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:(((((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool))->bool)`; `s:(((((1->
        num)->complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
        num)->complex)->bool))->bool)->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`FST (kahler_module (complex_ring,(x0_function_field_full
        complex_ring n)) (laurent_const complex_ring))`; `y:(((((1->num)->
        complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->
        complex)->bool))->bool)`; `s:(((((1->num)->complex)#((1->num)->complex)
        ->bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool)->bool`;
      `\x:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
          complex)#((1->num)->complex)->bool))->bool). SND (kahler_module
          (complex_ring,(x0_function_field_full complex_ring n)) (laurent_const
          complex_ring)) (laurent_const complex_ring (c x)) x`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; KAHLER_MODULE_SMUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; imfg_cl1; GROUP_SUM]) in
  let imfg_zero = prove
   (`!(n:num)
    (b:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
       complex)#((1->num)->complex)->bool))->bool)->bool) (fm:(((((1->num)->
       complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->
       complex)->bool))->bool)->complex->complex) (c:(((((1->num)->complex)#
       ((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
       bool))->bool)->complex).
       ~(n = 0) /\ FINITE b /\ b SUBSET group_carrier (FST (kahler_module
           (complex_ring,(x0_function_field_full complex_ring n))
               (laurent_const
           complex_ring))) /\
       (!x. x IN b
            ==> cusp_form 2 (congruence_subgroup_0 n) (fm x) /\
                !i:int. laurent_coeff complex_ring i
                         (ring_mul (laurent_field complex_ring)
                           (curve_kahler_coeff (complex_ring,
                               (x0_function_field_full complex_ring n))
                             (laurent_const complex_ring) (modular_jq
                                 complex_ring) x)
                           (laurent_theta complex_ring
                            (modular_jq complex_ring)
                               )) =
                        if &0 <= i then qcoefficient (&1) (fm x) (num_of_int i)
                        else Cx(&0)) /\
       (!z. z IN upper_halfplane ==> vsum b (\x. c x * fm x z) = Cx(&0))
       ==> group_sum (FST (kahler_module (complex_ring,(x0_function_field_full
           complex_ring n)) (laurent_const complex_ring))) b
             (\x. SND (kahler_module (complex_ring,(x0_function_field_full
                 complex_ring n)) (laurent_const complex_ring)) (laurent_const
                 complex_ring (c x)) x) =
           group_id (FST (kahler_module (complex_ring,(x0_function_field_full
               complex_ring n)) (laurent_const complex_ring)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!m. vsum b
        (\x. c x * qcoefficient (&1) ((fm:(((((1->num)->complex)#
        ((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
        bool))->bool)->complex->complex) x) m) =
                      Cx(&0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`2`; `n:num`; `fm:(((((1->num)->complex)#((1->num)->
         complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))->
         bool)->complex->complex`; `c:(((((1->num)->complex)#((1->num)->complex)
         ->bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool)->
         complex`;
                     `b:(((((1->num)->complex)#((1->num)->complex)->bool)->
                         (((1->num)->complex)#((1->num)->complex)->bool))->bool)
                         ->bool`] QCOEFF_VSUM_GAMMA0) THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
      SUBGOAL_THEN `qcoefficient (&1) (\z. vsum b (\x. c x * (fm:(((((1->num)->
          complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->
          complex)->bool))->bool)->complex->complex) x z)) =
                    (\m. Cx(&0))` SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01;
           COMPLEX_MUL_LZERO] THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
        REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
        THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`complex_ring`; `(modular_jq complex_ring)`] LAURENT_THETA)
        THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!om:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
         complex)#((1->num)->complex)->bool))->bool). ring_mul (laurent_field
         complex_ring) (curve_kahler_coeff (complex_ring,(x0_function_field_full
         complex_ring n))
                  (laurent_const complex_ring) (modular_jq complex_ring) om)
                (laurent_theta complex_ring (modular_jq complex_ring)) IN
                    ring_carrier (laurent_field complex_ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; subfield_of; subring_of; SUBSET] THEN
      MESON_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC X0_DIFF_QEXP_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `(x0_function_field_full complex_ring n)`]
        THEN
    ASM_REWRITE_TAC[GROUP_SUM; GROUP_ID] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN X_GEN_TAC `i:int` THEN
    ASM_SIMP_TAC[imfg_clin; imfg_cl0] THEN
    ASM_CASES_TAC `&0 <= (i:int)` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]) in
  prove
   (`!N:num. ~(N = 0) ==> gamma0_genus_formula_le_dim_s2 N`,
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[gamma0_genus_formula_le_dim_s2] THEN
    MP_TAC(SPEC `n:num` imfg_rbas) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(((((1->num)->complex)#((1->num)->complex)->
        bool)->(((1->num)->complex)#((1->num)->complex)->bool))->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "ind"))))) THEN
    X_CHOOSE_TAC `fm:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool))->bool)->complex->complex`
     (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
       (REWRITE_RULE[ASSUME `~(n = 0)`] (SPEC `n:num` X0_REGDIFF_CUSP_FORM)))
           THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
    SUBGOAL_THEN `(b:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool))->bool)->bool) SUBSET
        group_carrier (FST (kahler_module (complex_ring,(x0_function_field_full
        complex_ring n)) (laurent_const complex_ring)))` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN b
          ==> cusp_form 2 (congruence_subgroup_0 n)
              ((fm:(((((1->num)->complex)#((1->num)->
              complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))
              ->bool)->complex->complex) x) /\
              !i:int. laurent_coeff complex_ring i
                       (ring_mul (laurent_field complex_ring)
                         (curve_kahler_coeff (complex_ring,
                             (x0_function_field_full complex_ring n))
                           (laurent_const complex_ring) (modular_jq
                               complex_ring) x)
                         (laurent_theta complex_ring
                          (modular_jq complex_ring)))
                             =
                      if &0 <= i then qcoefficient (&1) (fm x) (num_of_int i)
                      else Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)
         ->complex)#((1->num)->complex)->bool))->bool)` THEN DISCH_TAC THEN
         FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN b /\ y IN b /\
                        (fm:(((((1->num)->complex)#((1->num)->complex)->bool)->
                            (((1->num)->complex)#((1->num)->complex)->bool))->
                            bool)->complex->complex) x = fm y ==> x = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC X0_DIFF_QEXP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `(x0_function_field_full complex_ring n)`]
          THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`complex_ring`; `(modular_jq complex_ring)`] LAURENT_THETA)
          THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN
      MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; subfield_of; subring_of; SUBSET] THEN
      ASM_SMT_TAC[CURVE_KAHLER_COEFF_IN_CARRIER; RING_MUL];
      ALL_TAC] THEN
    EXISTS_TAC `IMAGE (fm:(((((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool))->bool)->complex->
        complex) b` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; CARD_IMAGE_INJ; imfg_gen] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`fm:(((((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))->bool)->complex->
          complex`; `b:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->
          num)->complex)#((1->num)->complex)->bool))->bool)->bool`]
          CARD_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[imfg_gen]]
          THEN
    X_GEN_TAC `c:(complex->complex)->complex` THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
      `\x:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
          complex)#((1->num)->complex)->bool))->bool). (c:(complex->complex)->
          complex) ((fm:(((((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))->bool)->complex->
          complex) x)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC imfg_zero THEN
    EXISTS_TAC `fm:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)
        ->complex)#((1->num)->complex)->bool))->bool)->complex->complex` THEN
        ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    MP_TAC(ISPECL [`fm:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool))->bool)->complex->complex`;
      `\f:complex->complex. (c:(complex->complex)->complex) f * f z`;
      `b:(((((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->complex)
          #((1->num)->complex)->bool))->bool)->bool`] VSUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[]);;
