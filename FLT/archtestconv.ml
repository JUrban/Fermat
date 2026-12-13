(* ========================================================================= *)
(* Integrals of archimedean test factors against compactly supported         *)
(* continuous functions on GL_2 of the infinite adeles. One top-level        *)
(* theorem; its helpers are local lets of its proof (one top-level user      *)
(* each): directional derivatives along the lines x + s u in the adelic      *)
(* GL2 (homogeneity, additivity, finite real combinations, the               *)
(* decomposition along fixed symmetric directions), differentiation under    *)
(* the integral sign for right convolutions                                  *)
(* (HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL of FLT/measureconv.ml), the       *)
(* family of right convolutions and their compact supports.                  *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/ring_of_integers.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/measureconv.ml";;

(* ------------------------------------------------------------------------- *)
(* If fa is an archimedean test factor of the number field l and g is        *)
(* continuous on GL_2(A_l,inf) and vanishes off a compact set c, then        *)
(* x -> integral of fa(x a) * g(a) for a Haar measure mu on GL_2(A_l,inf)    *)
(* is again an archimedean test factor (smooth along every line x + s u      *)
(* with derivatives in a finite family, compact support).                    *)
(* ------------------------------------------------------------------------- *)

let IS_ARCH_TEST_FACTOR_INTEGRAL_MUL =
  (* copy of CONTINUOUS_MAP_COMPLEX_MUL of FLT/heckechar.ml *)
  let continuous_map_complex_mul = prove
   (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    (* FLT/infinite_adele_mixed.ml *)
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) in
  (* two-parameter additivity of a directional derivative (real^1) *)
  let add_direction_core = prove
   (`!(ff:real^1->real^1->complex) (gg:real^1->real^1->complex) (a:complex)
      (d:real).
       &0 < d /\
       (!s r. norm s < d /\ norm r < d
              ==> ((\r'. ff s r') has_vector_derivative gg s r) (at r)) /\
       (!e. &0 < e
            ==> ?k. &0 < k /\
                    !s r. norm s < k /\ norm r < k
                          ==> norm(gg s r - gg (vec 0) (vec 0)) < e) /\
       ((\s. ff s (vec 0)) has_vector_derivative a) (at (vec 0))
       ==> ((\t. ff t t) has_vector_derivative (a + gg (vec 0) (vec 0)))
           (at (vec 0))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "D")
      (CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "A")))) THEN
    SUBGOAL_THEN `!w:complex. linear (\h:real^1. drop h % w)` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
      VECTOR_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(w:complex) B. norm w <= B ==> onorm(\h:real^1. drop h % w) <= B`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `\h:real^1. drop h % (w:complex)` ONORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      X_GEN_TAC `x:real^1` THEN REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT] THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REMOVE_THEN "A" (MP_TAC o GEN_REWRITE_RULE I [has_vector_derivative]) THEN
    REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K1"))) THEN
    REMOVE_THEN "C" (MP_TAC o SPEC `e / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min (d:real) (min (k1:real) (k2:real))` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `y:real^1` THEN REWRITE_TAC[VECTOR_SUB_RZERO] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\r:real^1. (ff:real^1->real^1->complex) y r -
                  drop r % (gg:real^1->real^1->complex) (vec 0) (vec 0)`;
      `\r:real^1 h:real^1. drop h % ((gg:real^1->real^1->complex) y r -
                                     gg (vec 0) (vec 0))`;
      `segment[vec 0:real^1,y]`; `e / &2`] DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_SEGMENT] THEN BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN
      (SUBGOAL_THEN `norm(r:real^1) <= norm(y:real^1)` ASSUME_TAC THENL
        [MP_TAC(ISPECL [`vec 0:real^1`; `y:real^1`; `r:real^1`]
           SEGMENT_BOUND) THEN
         ASM_REWRITE_TAC[VECTOR_SUB_RZERO] THEN REAL_ARITH_TAC;
         ALL_TAC]) THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
         [REMOVE_THEN "D" (MP_TAC o SPECL [`y:real^1`; `r:real^1`]) THEN
          REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC;
          REWRITE_TAC[has_vector_derivative] THEN
          MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN ASM_REWRITE_TAC[]];
        FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:real^1`; `vec 0:real^1`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO;
                VECTOR_SUB_RZERO] THEN DISCH_TAC THEN
    REMOVE_THEN "K1" (MP_TAC o SPEC `y:real^1`) THEN
    REWRITE_TAC[VECTOR_SUB_RZERO] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(ff:real^1->real^1->complex) y y - ff (vec 0) (vec 0) -
      drop y % (a + (gg:real^1->real^1->complex) (vec 0) (vec 0)) =
      ((ff y y - drop y % gg (vec 0) (vec 0)) - ff y (vec 0)) +
      (ff y (vec 0) - ff (vec 0) (vec 0) - drop y % a)`
    SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NORM_TRIANGLE_LE THEN ASM_REAL_ARITH_TAC) in
  (* real-affine combinations of infinite adeles are adeles *)
  let arch_lin_entry_in_carrier = prove
   (`!(l:B ring) (x:(B->complex)->complex) (u:(B->complex)->complex) (s:real).
       x IN ring_carrier(infinite_adele_ring l) /\
       u IN ring_carrier(infinite_adele_ring l)
       ==> RESTRICTION (complex_embeddings l) (\e. x e + Cx s * u e) IN
           ring_carrier(infinite_adele_ring l)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_UNIV;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REWRITE_RULE[IN]
        RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD; CNJ_MUL;
        CNJ_CX]) in
  (* entries of the inverse of an adelic GL2 matrix at an embedding *)
  let infinite_adele_gl2_inv_entry_eval = prove
   (`!(k:A ring) (m:((A->complex)->complex)^2^2) (e:A->complex).
       m IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
       e IN complex_embeddings k
       ==> ((ring_matrix_inv (infinite_adele_ring k) m)$1$1) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) * (m$2$2) e /\
           ((ring_matrix_inv (infinite_adele_ring k) m)$1$2) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) *
           --((m$1$2) e) /\
           ((ring_matrix_inv (infinite_adele_ring k) m)$2$1) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) *
           --((m$2$1) e) /\
           ((ring_matrix_inv (infinite_adele_ring k) m)$2$2) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) * (m$1$1) e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM] (ASSUME
     `(m:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring(k:A ring)))`)) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(m:((A->complex)->complex)^2^2)$1$1 IN ring_carrier(infinite_adele_ring
         k) /\
      m$1$2 IN ring_carrier(infinite_adele_ring k) /\
      m$2$1 IN ring_carrier(infinite_adele_ring k) /\
      m$2$2 IN ring_carrier(infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`;
      `(m:((A->complex)->complex)^2^2)$1$1`;
          `(m:((A->complex)->complex)^2^2)$1$2`;
      `(m:((A->complex)->complex)^2^2)$2$1`;
          `(m:((A->complex)->complex)^2^2)$2$2`]
     RING_MATRIX_INV_MAT2) THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`;
      `(m:((A->complex)->complex)^2^2)$1$1`;
          `(m:((A->complex)->complex)^2^2)$1$2`;
      `(m:((A->complex)->complex)^2^2)$2$1`;
          `(m:((A->complex)->complex)^2^2)$2$2`]
     RING_MATRIX_DET_MAT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mat2 ((m:((A->complex)->complex)^2^2)$1$1) (m$1$2) (m$2$1) (m$2$2) =
      m`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_mat2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_mat2] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    SUBGOAL_THEN
     `(!x y. ring_mul (infinite_adele_ring (k:A ring)) x y (e:A->complex) =
             x e * y e) /\
      (!x y. ring_sub (infinite_adele_ring k) x y e = x e - y e) /\
      (!x. ring_neg (infinite_adele_ring k) x e = --(x e))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INFINITE_ADELE_RING; INFINITE_ADELE_RING_SUB;
                      RESTRICTION];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_INV_EVAL] THEN
    REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG]) in
  (* maps into the adelic GL2: continuous entries suffice *)
  let continuous_map_into_infinite_adele_gl2 =
    let CT = REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN ORELSE
                     MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB ORELSE
                     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN ORELSE
                     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV) THEN
                    REPEAT CONJ_TAC) THEN
             ASM_SIMP_TAC[ARITH] in
    let TOPSPACE_IAT = prove
     (`!(l:B ring). topspace(infinite_adele_topology l) =
                    ring_carrier(infinite_adele_ring l)`,
      GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY]
          THEN
      MATCH_MP_TAC(SET_RULE
       `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                  INFINITE_ADELE_RING] THEN
      SET_TAC[]) in
    prove
   (`!(tp:C topology) (k:A ring) (f:C->((A->complex)->complex)^2^2).
       (!x. x IN topspace tp
            ==> f x IN
                group_carrier(general_linear_group(infinite_adele_ring k))) /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> continuous_map (tp,infinite_adele_topology k) (\x. f x$i$j))
       ==> continuous_map
            (tp,general_linear_topology (infinite_adele_ring k)
                                        (infinite_adele_topology k)) f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E")) THEN
    MP_TAC(ISPECL [`tp:C topology`; `infinite_adele_ring(k:A ring)`;
                   `infinite_adele_topology(k:A ring)`;
                   `f:C->((A->complex)->complex)^2^2`]
           CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
    REWRITE_TAC[TOPSPACE_IAT; DIMINDEX_2] THEN
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [USE_THEN "E" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_group(infinite_adele_ring(k:A ring))
           :(((A->complex)->complex)^2^2)group`;
        `(f:C->((A->complex)->complex)^2^2) x`] GROUP_INV) THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]
          THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p q. 1 <= p /\ p <= 2 /\ 1 <= q /\ q <= 2
            ==> continuous_map (tp,euclidean)
                  (\x. ((f:C->((A->complex)->complex)^2^2) x$p$q) s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REMOVE_THEN "E" (MP_TAC o SPECL [`p:num`; `q:num`]) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `s:A->complex` o CONJUNCT2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN topspace tp
          ==> ~(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f x$2$2) s -
              (f x$1$2) s * (f x$2$1) s = Cx(&0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(f:C->((A->complex)->complex)^2^2) x`]
             IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE) THEN
      ASM_SIMP_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2;
                   COMPLEX_RING_MATRIX_DET_MAT2];
      ALL_TAC] THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     (f x$2$2) s`;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     --((f x$1$2) s)`;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     --((f x$2$1) s)`;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     (f x$1$1) s`] THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[infinite_adele_gl2_inv_entry_eval]; CT])) in
  (* near the origin, y + s v + r w stays in the adelic GL2 *)
  let arch_lin2_gl2_open = prove
   (`!(l:B ring) lin (y:((B->complex)->complex)^2^2)
      (v:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ?ob. open ob /\ vec 0 IN ob /\
               !z:real^2. z IN ob
                          ==> lin (lin y v (z$1)) w (z$2) IN
                              group_carrier
                               (general_linear_group(infinite_adele_ring l))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC
     `INTERS (IMAGE (\e. {z:real^2 |
        (((((y:((B->complex)->complex)^2^2)$1$1) e + Cx(basis 1 dot z) *
            ((v:((B->complex)->complex)^2^2)$1$1) e) + Cx(basis 2 dot z) *
            ((w:((B->complex)->complex)^2^2)$1$1) e) *
            ((((y:((B->complex)->complex)^2^2)$2$2) e + Cx(basis 1 dot z) *
            ((v:((B->complex)->complex)^2^2)$2$2) e) + Cx(basis 2 dot z) *
            ((w:((B->complex)->complex)^2^2)$2$2) e) -
            ((((y:((B->complex)->complex)^2^2)$1$2) e + Cx(basis 1 dot z) *
                ((v:((B->complex)->complex)^2^2)$1$2) e) + Cx(basis 2 dot z) *
                ((w:((B->complex)->complex)^2^2)$1$2) e) *
                ((((y:((B->complex)->complex)^2^2)$2$1) e + Cx(basis 1 dot z)
                * ((v:((B->complex)->complex)^2^2)$2$1) e) + Cx(basis 2 dot z)
                * ((w:((B->complex)->complex)^2^2)$2$1) e)) IN (:complex) DIFF
                {Cx(&0)}}) (complex_embeddings (l:B ring)))` THEN
    MP_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]
     (ASSUME `(y:((B->complex)->complex)^2^2) IN
              group_carrier(general_linear_group(infinite_adele_ring l))`)) THEN
    SIMP_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2;
        COMPLEX_RING_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTERS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS; FORALL_IN_IMAGE]
          THEN
      X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN X_GEN_TAC `z:real^2` THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_SUB ORELSE MATCH_MP_TAC CONTINUOUS_ADD
          ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_CX_DOT];
      REWRITE_TAC[INTERS_IMAGE; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      REWRITE_TAC[DOT_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[INTERS_IMAGE; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!(x:((B->complex)->complex)^2^2) u s i j.
          1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==>
            ((lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->real
                   ->((B->complex)->complex)^2^2) x u s)$i$j =
              RESTRICTION (complex_embeddings (l:B ring))
                (\e. (x$i$j) e + Cx s * (u$i$j) e)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]; ALL_TAC] THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; ring_matrix;
                  DIMINDEX_2] THEN
      SIMP_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2;
          COMPLEX_RING_MATRIX_DET_MAT2] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC arch_lin_entry_in_carrier THEN ASM_SIMP_TAC[ETA_AX] THEN
        MATCH_MP_TAC arch_lin_entry_in_carrier THEN ASM_SIMP_TAC[ETA_AX];
        X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:B->complex` o
          check (fun th -> is_forall(concl th) &&
                           can (find_term ((=) `basis 1 dot (z:real^2)`))
                               (concl th))) THEN
        ASM_SIMP_TAC[ARITH; RESTRICTION; DOT_BASIS; DIMINDEX_2]]]) in
  (* homogeneity of a directional derivative *)
  let arch_deriv_scale_direction = prove
   (`!(lin:A->A->real->A) (q:A->complex) (x:A) (v:A) (cv:A) (c:real)
      (dv:complex).
       (!s. lin x cv s = lin x v (c * s)) /\
       ((\t. q(lin x v (drop t))) has_vector_derivative dv) (at (lift(&0)))
       ==> ((\t. q(lin x cv (drop t))) has_vector_derivative (c % dv))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LIFT_NUM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\t:real^1. (q:A->complex)((lin:A->A->real->A) x v (c * drop t))) =
      (\t. q(lin x v (drop t))) o (\t. c % t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN BETA_TAC THEN
      REWRITE_TAC[DROP_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `c % (dv:complex) = drop(c % vec 1:real^1) % dv`
    SUBST1_TAC THENL
     [REWRITE_TAC[DROP_CMUL; DROP_VEC; REAL_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC VECTOR_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID];
      BETA_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
      FIRST_ASSUM ACCEPT_TAC]) in
  (* additivity of directional derivatives (abstract form) *)
  let arch_deriv_add_direction = prove
   (`!(top:A topology) (lin:A->A->real->A) (q:A->complex) (dw:A->complex)
      (a:complex) (y:A) (v:A) (w:A) (vw:A).
       y IN topspace top /\
       (!x u s r. lin (lin x u s) u r = lin x u (s + r)) /\
       (!x u s u'. lin (lin x u s) u' (&0) = lin x u s) /\
       (!u. lin y u (&0) = y) /\
       (!s. lin y vw s = lin (lin y v s) w s) /\
       (?d. &0 < d /\
            !s r. abs s < d /\ abs r < d
                  ==> lin (lin y v s) w r IN topspace top) /\
       (!e. &0 < e
            ==> ?k. &0 < k /\
                    !s r. abs s < k /\ abs r < k
                          ==> norm(dw(lin (lin y v s) w r) - dw y) < e) /\
       ((\t. q(lin y v (drop t))) has_vector_derivative a) (at (lift(&0))) /\
       (!x. x IN topspace top
            ==> ((\t. q(lin x w (drop t))) has_vector_derivative dw x)
                (at (lift(&0))))
       ==> ((\t. q(lin y vw (drop t))) has_vector_derivative (a + dw y))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LIFT_NUM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "C")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W"))))))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(dw:A->complex) (y:A) =
      dw((lin:A->A->real->A) (lin y v (drop(vec 0:real^1))) w (drop(vec
          0:real^1)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[DROP_VEC]; ALL_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`\(s:real^1) (r:real^1). (q:A->complex)((lin:A->A->real->A) (lin y v
         (drop s)) w (drop r))`;
      `\(s:real^1) (r:real^1). (dw:A->complex)((lin:A->A->real->A) (lin y v
          (drop s)) w (drop r))`]
     add_direction_core)) THEN
    EXISTS_TAC `d:real` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:real^1`; `r:real^1`] THEN
      REWRITE_TAC[NORM_1] THEN STRIP_TAC THEN
      USE_THEN "W" (MP_TAC o SPEC `(lin:A->A->real->A) (lin y v (drop s)) w
          (drop r)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `(\r':real^1. (q:A->complex)((lin:A->A->real->A) (lin y v (drop s)) w
           (drop r'))) =
        (\t. q(lin (lin (lin y v (drop s)) w (drop r)) w (drop t))) o
        (\r'. r' - r)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_SUB] THEN BETA_TAC THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ARITH `!a b:real. a + (b - a) = b`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(dw:A->complex)((lin:A->A->real->A) (lin y v (drop s)) w (drop r)) =
        drop(vec 1 - vec 0:real^1) % dw(lin (lin y v (drop s)) w (drop r))`
      SUBST1_TAC THENL
       [REWRITE_TAC[DROP_SUB; DROP_VEC; REAL_SUB_RZERO; VECTOR_MUL_LID];
        ALL_TAC] THEN
      MATCH_MP_TAC VECTOR_DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
        REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST];
        BETA_TAC THEN REWRITE_TAC[VECTOR_SUB_REFL] THEN
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[NORM_1; DROP_VEC] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      REMOVE_THEN "C" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k:real` THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[DROP_VEC]]) in
  (* a zero step along any direction fixes an adele matrix *)
  let arch_lin_zero = prove
   (`!(l:B ring) (y:((B->complex)->complex)^2^2)
      (u:((B->complex)->complex)^2^2).
       ring_matrix (infinite_adele_ring l) y
       ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                           (\e. (y$i$j) e + Cx(&0) * (u$i$j) e))
            :((B->complex)->complex)^2^2) = y`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `((y:((B->complex)->complex)^2^2)$i$j)`]
           INFINITE_ADELE_EXTENSIONAL) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]) in
  (* continuity along y + s v + r w at s = r = 0 *)
  let arch_lin2_continuous_at0 = prove
   (`!(l:B ring) lin (y:((B->complex)->complex)^2^2)
      (v:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2)
      (h:((B->complex)->complex)^2^2->complex).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l)) /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
                         (infinite_adele_topology l),euclidean) h
       ==> !e. &0 < e
               ==> ?k. &0 < k /\
                       !s r. abs s < k /\ abs r < k
                             ==> norm(h(lin (lin y v s) w r) - h y) < e`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lin") STRIP_ASSUME_TAC)) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`;
                   `y:((B->complex)->complex)^2^2`;
                       `v:((B->complex)->complex)^2^2`;
                       `w:((B->complex)->complex)^2^2`] arch_lin2_gl2_open) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ob:real^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "obin")))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!u:((B->complex)->complex)^2^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y u (&0) = y`
     (LABEL_TAC "lin0") THENL
     [USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[arch_lin_zero]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (subtopology euclidean ob,
                      general_linear_topology (infinite_adele_ring l)
                        (infinite_adele_topology l))
        (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC continuous_map_into_infinite_adele_gl2 THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        USE_THEN "obin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES;
                  TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        REPEAT(MATCH_MP_TAC arch_lin_entry_in_carrier THEN
               REWRITE_TAC[ETA_AX] THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t:B->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!x:real^2. x$1 = basis 1 dot x /\ x$2 = basis 2 dot x`
       (fun th -> REWRITE_TAC[th]) THENL
       [SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH]; ALL_TAC] THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_CX_DOT];
      ALL_TAC] THEN
    SUBGOAL_THEN `((h:((B->complex)->complex)^2^2->complex) o (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2)))
            continuous_on ob` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (infinite_adele_ring l)
                    (infinite_adele_topology l):
                        (((B->complex)->complex)^2^2)topology` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `((h:((B->complex)->complex)^2^2->complex) o (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2)))
            continuous at (vec 0)` MP_TAC THENL
     [MP_TAC(ISPECL [`(h:((B->complex)->complex)^2^2->complex) o (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2))`;
            `ob:real^2-> bool`]
             CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[continuous_at; o_THM; DIST_0; VEC_COMPONENT] THEN
    USE_THEN "lin0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:real`; `r:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[s;r]:real^2`) THEN
    REWRITE_TAC[VECTOR_2; dist] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `vector[s;r]:real^2` NORM_LE_L1) THEN
    REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC) in
  (* additivity of directional derivatives in the adelic GL2 *)
  let arch_deriv_add_direction_gl2 =
    let LINTAC =
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
      ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC[CX_ADD; ARITH] THEN CONV_TAC COMPLEX_RING in
    prove
   (`!(l:B ring) lin (d:(((B->complex)->complex)^2^2->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
      (y:((B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2)
          (w:((B->complex)->complex)^2^2) (vw:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                e IN complex_embeddings l
                ==> (vw$i$j) e = (v$i$j) e + (w$i$j) e)
       ==> ((\t. q(lin y vw (drop t))) has_vector_derivative
            (vector_derivative (\t. q(lin y v (drop t))) (at (lift(&0))) +
             vector_derivative (\t. q(lin y w (drop t))) (at (lift(&0)))))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    USE_THEN "fam" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(MP (SPEC `v:((B->complex)->complex)^2^2` (CONJUNCT2 th)) (ASSUME
       `!i j. (v:((B->complex)->complex)^2^2)$i$j IN
           ring_carrier(infinite_adele_ring l)`)) THEN
      MP_TAC(MP (SPEC `w:((B->complex)->complex)^2^2` (CONJUNCT2 th)) (ASSUME
       `!i j. (w:((B->complex)->complex)^2^2)$i$j IN
           ring_carrier(infinite_adele_ring l)`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dfw") (LABEL_TAC "dwin")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dfv") (K ALL_TAC)) THEN
    USE_THEN "dwin" (fun th ->
      let dw = lhand(concl th) in
      USE_THEN "fam" (fun fth ->
        LABEL_TAC "dwc" (CONJUNCT1 (MP (SPEC dw fth) th))) THEN
      MP_TAC(ISPECL [`general_linear_topology (infinite_adele_ring l)
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `q:((B-> complex)->
            complex)^2^2-> complex`; dw;
        `vector_derivative (\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y v (drop t)))
                           (at (lift(&0)))`;
        `y:((B->complex)->complex)^2^2`; `v:((B->complex)->complex)^2^2`;
            `w:((B->complex)->complex)^2^2`; `vw:((B->complex)->complex)^2^2`]
            arch_deriv_add_direction) THEN
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `y:((B-> complex)->
            complex)^2^2`; `v:((B-> complex)-> complex)^2^2`; `w:((B->
            complex)-> complex)^2^2`; dw]
                    arch_lin2_continuous_at0)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN FIRST_ASSUM ACCEPT_TAC;
      LINTAC;
      LINTAC;
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[arch_lin_zero];
      LINTAC;
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `y:((B-> complex)->
            complex)^2^2`; `v:((B-> complex)-> complex)^2^2`; `w:((B->
            complex)-> complex)^2^2`]
                    arch_lin2_gl2_open) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_THEN(X_CHOOSE_THEN `ob:real^2->bool` (CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "obin")))) THEN
      REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
      DISCH_THEN(MP_TAC o SPEC `vec 0:real^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`s:real`; `r:real`] THEN STRIP_TAC THEN
      USE_THEN "obin" (MP_TAC o SPEC `vector[s;r]:real^2`) THEN
      REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL_0] THEN
      MP_TAC(ISPEC `vector[s;r]:real^2` NORM_LE_L1) THEN
      REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dfv" (MP_TAC o SPEC `y:((B->complex)->complex)^2^2`) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[VECTOR_DERIVATIVE_WORKS];
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      USE_THEN "dfw" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[VECTOR_DERIVATIVE_WORKS]]) in
  (* in-range entries in S give all entries in S *)
  let arch_matrix_entries_all = prove
   (`!(S:A->bool) (m:A^2^2).
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> m$i$j IN S)
       ==> !i j. m$i$j IN S`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `i:num`
     (INST_TYPE [`:A^2`,`:A`; `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    MP_TAC(ISPEC `j:num` (INST_TYPE [`:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]) in
  (* finite real combinations of infinite adeles are adeles *)
  let arch_adele_vsum = prove
   (`!(l:B ring) (R:C->bool) (c:C->real) (z:C->(B->complex)->complex).
       FINITE R /\
       (!r. r IN R ==> z r IN ring_carrier(infinite_adele_ring l))
       ==> RESTRICTION (complex_embeddings l)
             (\e. vsum R (\r. Cx(c r) * z r e)) IN
           ring_carrier(infinite_adele_ring l)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `r:C` THEN DISCH_TAC THEN REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_SIMP_TAC[]) in
  (* the derivative along a finite real combination of directions *)
  let arch_deriv_vsum_direction =
    let LINTAC ths =
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
      ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC(ths @ [CX_ADD; CX_MUL; COMPLEX_VEC_0; ARITH]) THEN
      CONV_TAC COMPLEX_RING in
    prove
   (`!(l:B ring) lin (d:(((B->complex)->complex)^2^2->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex) (y:((B->complex)->complex)^2^2)
      (R:C->bool) (W:C->((B->complex)->complex)^2^2) (c:C->real).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       FINITE R /\
       (!r i j. r IN R
                ==> ((W r)$i$j) IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. q(lin y ((lambda i j. RESTRICTION (complex_embeddings l)
                             (\e. vsum R (\r. Cx(c r) * ((W r)$i$j) e))):
                                 ((B->complex)->complex)^2^2)
                      (drop t)))
            has_vector_derivative
            vsum R (\r. Cx(c r) *
                        vector_derivative (\t. q(lin y (W r) (drop t)))
                                          (at (lift(&0)))))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    UNDISCH_TAC `FINITE(R:C->bool)` THEN
    SPEC_TAC(`R:C->bool`,`R:C->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES] THEN DISCH_THEN(K ALL_TAC) THEN
      SUBGOAL_THEN
       `!t.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y ((lambda i j. RESTRICTION
            (complex_embeddings l) (\e. vec 0)):((B-> complex)-> complex)^2^2)
            t = y`
       (fun th -> REWRITE_TAC[th; HAS_VECTOR_DERIVATIVE_CONST]) THEN
      X_GEN_TAC `t:real` THEN
      GEN_REWRITE_TAC RAND_CONV
       [GSYM(MP (ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`;
           `y:((B->complex)->complex)^2^2`] arch_lin_zero)
               (ASSUME `ring_matrix (infinite_adele_ring l)
                   (y:((B->complex)->complex)^2^2)`))] THEN
      LINTAC [];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`r0:C`; `R:C->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(LABEL_TAC "wins") THEN
    SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE(R:C->bool)`;
             ASSUME `~((r0:C) IN R)`] THEN
    SUBGOAL_THEN `!r i j. r IN R ==> ((W:C->((B->complex)->complex)^2^2)
        r)$i$j IN
                            ring_carrier(infinite_adele_ring l)` ASSUME_TAC
                                THENL
     [REPEAT STRIP_TAC THEN USE_THEN "wins" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN `!i j. ((W:C->((B->complex)->complex)^2^2) r0)$i$j IN
                        ring_carrier(infinite_adele_ring l)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN USE_THEN "wins" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    USE_THEN "ih" (fun ih -> LABEL_TAC "ew" (MATCH_MP VECTOR_DERIVATIVE_AT
      (MP ih (ASSUME `!r i j. r IN R ==> ((W:C->((B->complex)->complex)^2^2)
          r)$i$j IN
                            ring_carrier(infinite_adele_ring l)`)))) THEN
    MP_TAC(ISPECL
        [`lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `q:((B-> complex)->
            complex)^2^2-> complex`; `y:((B-> complex)-> complex)^2^2`;
            `(W:C-> ((B-> complex)-> complex)^2^2) r0`;
      `(lambda i j. RESTRICTION (complex_embeddings l) (\e. Cx((c:C->real) r0)
          * (((W:C->((B->complex)->complex)^2^2) r0)$i$j) e)):
          ((B->complex)->complex)^2^2`; `(c:C->real) r0`;
      `vector_derivative (\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y ((W:C-> ((B-> complex)-> complex)^2^2)
            r0)
         (drop t))) (at (lift(&0)))`] arch_deriv_scale_direction) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [LINTAC [];
        USE_THEN "fam" (MP_TAC o SPEC
            `q:((B->complex)->complex)^2^2->complex`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `(W:C->((B->complex)->complex)^2^2) r0` o
            CONJUNCT2) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `y:((B->complex)->complex)^2^2` o CONJUNCT1)
            THEN
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[VECTOR_DERIVATIVE_WORKS]];
      DISCH_THEN(LABEL_TAC "ev" o MATCH_MP VECTOR_DERIVATIVE_AT)] THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:(((B-> complex)->
            complex)^2^2-> complex)-> bool`;
      `q:((B->complex)->complex)^2^2->complex`;
          `y:((B->complex)->complex)^2^2`; `(lambda i j. RESTRICTION
          (complex_embeddings l) (\e. Cx((c:C->real) r0) *
          (((W:C->((B->complex)->complex)^2^2) r0)$i$j) e)):
          ((B->complex)->complex)^2^2`; `(lambda i j. RESTRICTION
          (complex_embeddings l) (\e. vsum (R:C->bool) (\r. Cx((c:C->real) r)
          * (((W:C->((B->complex)->complex)^2^2) r)$i$j) e))):
          ((B->complex)->complex)^2^2`; `(lambda i j. RESTRICTION
          (complex_embeddings l) (\e. Cx((c:C->real) r0) *
          (((W:C->((B->complex)->complex)^2^2) r0)$i$j) e + vsum (R:C->bool)
          (\r. Cx(c r) * ((W r)$i$j) e))):((B->complex)->complex)^2^2`]
      arch_deriv_add_direction_gl2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC arch_matrix_entries_all THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES; CNJ_MUL; CNJ_CX] THEN
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC arch_matrix_entries_all THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC arch_adele_vsum THEN ASM_SIMP_TAC[ETA_AX];
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION]];
      ALL_TAC] THEN
    USE_THEN "ev" (fun ev -> USE_THEN "ew" (fun ew ->
      DISCH_THEN(MP_TAC o REWRITE_RULE[ev; ew; COMPLEX_CMUL]))) THEN
    REWRITE_TAC[]) in
  (* the adele with value b at s and cnj b at the conjugate embedding *)
  let arch_sym_adele = prove
   (`!(l:B ring) (s:B->complex) (b:complex).
       s IN complex_embeddings l
       ==> RESTRICTION (complex_embeddings l)
             (\t. (if t = s then b else Cx(&0)) +
                  (if t = RESTRICTION (ring_carrier l) (cnj o s)
                   then cnj b else Cx(&0))) IN
           ring_carrier(infinite_adele_ring l)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `t:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(RESTRICTION (ring_carrier l) (cnj o t) = (s:B->complex) <=>
       t = RESTRICTION (ring_carrier l) (cnj o s)) /\
      (RESTRICTION (ring_carrier l) (cnj o t) =
       RESTRICTION (ring_carrier l) (cnj o (s:B->complex)) <=> t = s)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    SPEC_TAC(`t = RESTRICTION (ring_carrier l) (cnj o (s:B->complex))`,
             `p:bool`) THEN
    SPEC_TAC(`t:B->complex = s`,`q:bool`) THEN
    REPEAT GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
    BOOL_CASES_TAC `q:bool` THEN
    REWRITE_TAC[CNJ_ADD; CNJ_CNJ; CNJ_CX] THEN CONV_TAC COMPLEX_RING) in
  (* an infinite adele as a real combination of symmetric adeles *)
  let arch_adele_sym_decomp =
    let DELTA = prove
     (`!(E:A->bool) e (G:A->complex).
         e IN E ==> vsum E (\s. if s = e then G s else Cx(&0)) = G e`,
      REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum E (\s:A. if s = e then (G:A->complex) e else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA]]) in
    prove
   (`!(l:B ring) (z:(B->complex)->complex) (e:B->complex).
       number_field l /\ z IN ring_carrier(infinite_adele_ring l) /\
       e IN complex_embeddings l
       ==> z e =
           vsum (complex_embeddings l)
            (\s. Cx(Re(z s) / &2) *
                 ((if e = s then Cx(&1) else Cx(&0)) +
                  (if e = RESTRICTION (ring_carrier l) (cnj o s)
                   then cnj(Cx(&1)) else Cx(&0))) +
                 Cx(Im(z s) / &2) *
                 ((if e = s then ii else Cx(&0)) +
                  (if e = RESTRICTION (ring_carrier l) (cnj o s)
                   then cnj ii else Cx(&0))))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (complex_embeddings l)
        (\s. (if s = e
              then (Cx(Re((z:(B->complex)->complex) s)) + ii * Cx(Im(z s))) /
                   Cx(&2)
              else Cx(&0)) +
             (if s = RESTRICTION (ring_carrier l) (cnj o (e:B->complex))
              then (Cx(Re(z s)) - ii * Cx(Im(z s))) / Cx(&2)
              else Cx(&0)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[VSUM_ADD; FINITE_COMPLEX_EMBEDDINGS; DELTA;
                   COMPLEX_EMBEDDINGS_CNJ] THEN
      ASM_SIMP_TAC[INFINITE_ADELE_CNJ; RE_CNJ; IM_CNJ; CX_NEG] THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `(e = RESTRICTION (ring_carrier l) (cnj o s) <=>
       s = RESTRICTION (ring_carrier l) (cnj o (e:B->complex))) /\
      (e = s <=> s = e)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    SPEC_TAC(`s = RESTRICTION (ring_carrier l) (cnj o (e:B->complex))`,
             `p:bool`) THEN
    SPEC_TAC(`s:B->complex = e`,`q:bool`) THEN
    REPEAT GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
    BOOL_CASES_TAC `q:bool` THEN
    REWRITE_TAC[CNJ_CX; CNJ_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD) in
  (* an adele matrix as one finite real combination of directions *)
  let arch_matrix_sym_decomp =
    let NEST = prove
     (`!(P:A->bool) (Q:C->bool) (f:A#C->real^N).
         FINITE P /\ FINITE Q
         ==> vsum (P CROSS Q) f = vsum P (\p. vsum Q (\q. f(p,q)))`,
      (* Multivariate/vectors.ml *)
      ACCEPT_TAC VSUM_CROSS) in
    prove
   (`!(l:B ring) (u:((B->complex)->complex)^2^2) i j (e:B->complex).
       number_field l /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN complex_embeddings l
       ==> (u$i$j) e =
           vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))
            (\r. Cx((if SND(FST r)
                     then Re((u$FST(SND r)$SND(SND r)) (FST(FST r)))
                     else Im((u$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2) *
                 (((lambda i j. RESTRICTION (complex_embeddings l)
                     (\t. (if t = FST(FST r)
                           then (if SND r = (i,j)
                                 then (if SND(FST r) then Cx(&1) else ii)
                                 else Cx(&0))
                           else Cx(&0)) +
                          (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
                              r))
                           then cnj(if SND r = (i,j)
                                    then (if SND(FST r) then Cx(&1) else ii)
                                    else Cx(&0))
                           else Cx(&0)))):((B->complex)->complex)^2^2)$i$j) e)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(u:((B->complex)->complex)^2^2)$i$j`;
        `e:B->complex`]
                  arch_adele_sym_decomp) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
    ASM_SIMP_TAC[NEST; FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS;
                 FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[VSUM_2; FST; SND] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; VSUM_SING] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ; COND_ID; CNJ_CX; COMPLEX_VEC_0] THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]) in
  (* the derivative along any direction, by the decomposition *)
  let arch_deriv_direction_decomp =
    let LINTAC =
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
      ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC[ARITH] THEN CONV_TAC COMPLEX_RING in
    prove
   (`!(l:B ring) lin (d:(((B->complex)->complex)^2^2->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
       (y:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. q(lin y u (drop t))) has_vector_derivative
            vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
                (1..2)))
             (\r. Cx((if SND(FST r) then
                 Re(((u:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                 (FST(FST r))) else Im((u$FST(SND r)$SND(SND r)) (FST(FST
                 r)))) / &2) *
                  vector_derivative (\t. q(lin y ((lambda i j. RESTRICTION
                      (complex_embeddings l) (\t. (if t = FST(FST r) then (if
                      SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
                      else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
                      (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r =
                      (i,j) then (if SND(FST r) then Cx(&1) else ii) else
                      Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2)
                      (drop t)))
                                    (at (lift(&0)))))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `!U:((B->complex)->complex)^2^2. (!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j
         <= 2 /\
                      e IN complex_embeddings l
                      ==> (U$i$j) e = ((u:((B->complex)->complex)^2^2)$i$j) e)
             ==> !t.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y U t = lin y u t`
     (LABEL_TAC "gen") THENL
     [GEN_TAC THEN DISCH_TAC THEN LINTAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
              e IN complex_embeddings l
              ==> (((lambda i j. RESTRICTION (complex_embeddings l) (\e. vsum
                  ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
                  (1..2))) (\r. Cx((if SND(FST r) then
                  Re(((u:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                  (FST(FST r))) else Im((u$FST(SND r)$SND(SND r)) (FST(FST
                  r)))) / &2) * (((lambda i j. RESTRICTION (complex_embeddings
                  l) (\t. (if t = FST(FST r) then (if SND r = (i,j) then (if
                  SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) +
                  (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                  cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
                  ii) else Cx(&0)) else Cx(&0)))):
                  ((B->complex)->complex)^2^2)$i$j) e))):
                  ((B->complex)->complex)^2^2)$i$j) e =
                  ((u:((B->complex)->complex)^2^2)$i$j) e`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `u:((B->complex)->complex)^2^2`; `i:num`;
          `j:num`;
                     `e:B->complex`] arch_matrix_sym_decomp) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun ueq -> USE_THEN "gen" (fun gen ->
      LABEL_TAC "ueq" (MATCH_MP gen ueq))) THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:(((B-> complex)->
            complex)^2^2-> complex)-> bool`;
                   `q:((B->complex)->complex)^2^2->complex`;
                       `y:((B->complex)->complex)^2^2`; `((complex_embeddings
                       (l:B ring) CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))`;
                       `(\r:((B->complex)#bool)#(num#num). (lambda i j.
                       RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST
                       r) then (if SND r = (i,j) then (if SND(FST r) then
                       Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t =
                       RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                       cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
                       else ii) else Cx(&0)) else Cx(&0)))):
                       ((B->complex)->complex)^2^2)`; `(\r:((B->complex)#bool)#
                       (num#num). (if SND(FST r) then
                       Re(((u:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r))) else Im((u$FST(SND r)$SND(SND r))
                       (FST(FST r)))) / &2)`]
                  arch_deriv_vsum_direction) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                     FINITE_COMPLEX_EMBEDDINGS];
        REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`s:B->complex`; `b:bool`; `i0:num`; `j0:num`] THEN
        STRIP_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC arch_sym_adele THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN USE_THEN "ueq" (fun th -> REWRITE_TAC[th])) in
  (* products of adele matrices, entrywise at the embeddings *)
  let arch_ring_matrix_mul_eval = prove
   (`!(l:B ring) (a:((B->complex)->complex)^2^2)
       (h:((B->complex)->complex)^2^2).
       ring_matrix (infinite_adele_ring l) a /\
       ring_matrix (infinite_adele_ring l) h
       ==> ring_matrix_mul (infinite_adele_ring l) a h =
           (lambda i j. RESTRICTION (complex_embeddings l)
              (\e. (a$i$1) e * (h$1$j) e + (a$i$2) e * (h$2$j) e))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; ring_matrix_mul] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH] THEN
    REWRITE_TAC[infinite_adele_ring; SUBRING_GENERATED; PRODUCT_RING] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; RESTRICTION; FUN_EQ_THM; BETA_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  (* products with points of the line lin x u *)
  let arch_gl2_mul_lin = prove
   (`!(l:B ring) lin (x:((B->complex)->complex)^2^2)
      (u:((B->complex)->complex)^2^2) (a:((B->complex)->complex)^2^2) s.
       (!x u s. (lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
                     real->((B->complex)->complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       lin x u s IN group_carrier(general_linear_group(infinite_adele_ring l))
           /\
       a IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
       ==> group_mul (general_linear_group(infinite_adele_ring l)) (lin x u s)
           a =
           lin (group_mul (general_linear_group(infinite_adele_ring l)) x a)
               (ring_matrix_mul (infinite_adele_ring l) u a) s`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
                    (u:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ring_matrix]; ALL_TAC] THEN
    ASM_SIMP_TAC[arch_ring_matrix_mul_eval] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
    ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in
  (* the line lin x u stays in the adelic GL2 near 0 *)
  let arch_lin_compact_bound = prove
   (`!(l:B ring) lin (x:((B->complex)->complex)^2^2)
      (u:((B->complex)->complex)^2^2) (k:((B->complex)->complex)^2^2->bool)
      (p:((B->complex)->complex)^2^2->complex).
       number_field l /\
       (!x u s. (lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
                     real->((B->complex)->complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       topological_group (general_linear_group(infinite_adele_ring l)
                           :(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring l)
            (infinite_adele_topology l)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l)) /\
       compact_in (general_linear_topology (infinite_adele_ring l)
                     (infinite_adele_topology l)) k /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
                         (infinite_adele_topology l),euclidean) p
       ==> ?r b. &0 < r /\
                 (!s. abs s <= r
                      ==> lin x u s IN
                          group_carrier
                           (general_linear_group(infinite_adele_ring l))) /\
                 (!s a. abs s <= r /\ a IN k
                        ==> norm(p(group_mul
                                    (general_linear_group(infinite_adele_ring
                                        l))
                                    (lin x u s) a)) <= b)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lin") STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`l:B ring`;
      `lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
           real->((B->complex)->complex)^2^2`;
      `x:((B->complex)->complex)^2^2`; `u:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] arch_lin2_gl2_open) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ob:real^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "obin")))) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
                    (x:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_matrix (infinite_adele_ring l)
                     (x:((B->complex)->complex)^2^2)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!s. ring_matrix (infinite_adele_ring l)
                        ((lin:((B->complex)->complex)^2^2->
                              ((B->complex)->complex)^2^2->
                              real->((B->complex)->complex)^2^2) x u s)`
     (LABEL_TAC "rm") THENL
     [GEN_TAC THEN USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      MATCH_MP_TAC arch_lin_entry_in_carrier THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. abs s < r1
          ==> (lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
                   real->((B->complex)->complex)^2^2) x u s IN
              group_carrier(general_linear_group(infinite_adele_ring l))`
     (LABEL_TAC "inG") THENL
     [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      USE_THEN "obin" (MP_TAC o SPEC `vector[s; &0]:real^2`) THEN
      REWRITE_TAC[VECTOR_2] THEN
      SUBGOAL_THEN
       `(lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
             real->((B->complex)->complex)^2^2) (lin x u s) u (&0) =
        lin x u s` SUBST1_TAC THENL
       [USE_THEN "lin" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
        MATCH_MP_TAC arch_lin_zero THEN
        FIRST_ASSUM MATCH_ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL_0] THEN
      MP_TAC(ISPEC `vector[s; &0]:real^2` NORM_LE_L1) THEN
      REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map
       (subtopology euclidean (interval[--lift(r1 / &2),lift(r1 / &2)]),
        general_linear_topology (infinite_adele_ring l)
          (infinite_adele_topology l))
       (\t:real^1. (lin:((B->complex)->complex)^2^2->
                        ((B->complex)->complex)^2^2->
                        real->((B->complex)->complex)^2^2) x u (drop t))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC continuous_map_into_infinite_adele_gl2 THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP] THEN DISCH_TAC THEN
        USE_THEN "inG" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES;
                  TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        MATCH_MP_TAC arch_lin_entry_in_carrier THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t:B->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `z:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!z:real^1. drop z = basis 1 dot z`
       (fun th -> REWRITE_TAC[th]) THENL
       [SIMP_TAC[DOT_BASIS; DIMINDEX_1; LE_REFL; drop]; ALL_TAC] THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_CX_DOT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`prod_topology
        (subtopology euclidean (interval[--lift(r1 / &2),lift(r1 / &2)]))
        (general_linear_topology (infinite_adele_ring(l:B ring))
           (infinite_adele_topology l))
       :(real^1#((B->complex)->complex)^2^2)topology`;
      `euclidean:(complex)topology`;
      `(p:((B->complex)->complex)^2^2->complex) o
       (\z:real^1#((B->complex)->complex)^2^2.
          group_mul (general_linear_group(infinite_adele_ring(l:B ring)))
           ((lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
                 real->((B->complex)->complex)^2^2) x u (drop(FST z)))
           (SND z))`;
      `interval[--lift(r1 / &2),lift(r1 / &2)] CROSS
       (k:((B->complex)->complex)^2^2->bool)`] IMAGE_COMPACT_IN) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_SUBTOPOLOGY;
                    COMPACT_IN_EUCLIDEAN; COMPACT_INTERVAL; SUBSET_REFL] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (infinite_adele_ring l)
                    (infinite_adele_topology l)
                  :(((B->complex)->complex)^2^2)topology` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\z:real^1#((B->complex)->complex)^2^2.
          (lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
               real->((B->complex)->complex)^2^2) x u (drop(FST z))) =
        (\t:real^1. lin x u (drop t)) o FST` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `subtopology euclidean (interval[--lift(r1 / &2),lift(r1 / &2)])` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                o_THM; FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`r1 / &2`; `b:real`] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      USE_THEN "inG" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`s:real`; `a:((B->complex)->complex)^2^2`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`lift s`; `a:((B->complex)->complex)^2^2`]) THEN
      ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; DROP_NEG] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]) in
  (* continuous functions with compact support are integrable *)
  let arch_haar_integrable_compact_support =
    let mmr = prove
     (`!(m:A measure_space) (e:A->bool) (g:A->real).
            e IN measure_sets m
            ==> (measure_measurable (restrict_measure m e) (lift o g) <=>
                 measure_measurable m (lift o (\x. if x IN e then g x else
                     &0)))`,
      (* FLT/haarquotient.ml *)
      ACCEPT_TAC MEASURE_MEASURABLE_RESTRICT) in
  (* Local twin of MEASURE_REAL_INTEGRAL_RESTRICT (FLT/haarquotient.ml:217). *)
    let mrir = prove
     (`!(m:A measure_space) (e:A->bool) (g:A->real).
            e IN measure_sets m
            ==> (measure_real_integrable (restrict_measure m e) g <=>
                 measure_real_integrable m (\x. if x IN e then g x else &0)) /\
                measure_real_integral (restrict_measure m e) g =
                measure_real_integral m (\x. if x IN e then g x else &0)`,
      (* FLT/haarquotient.ml *)
      ACCEPT_TAC MEASURE_REAL_INTEGRAL_RESTRICT) in
    (* Integrals of h vanishing off e over restrict_measure m e (complex). *)
    let cr = prove
     (`!(m:A measure_space) e (h:A->complex).
            e IN measure_sets m /\
            (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = Cx(&0))
            ==> (measure_integrable (restrict_measure m e) h <=>
                 measure_integrable m h) /\
                measure_integral (restrict_measure m e) h = measure_integral m
                    h`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!i. (measure_real_integrable (restrict_measure (m:A measure_space) e)
               (\x. (h:A->complex) x$i) <=>
             measure_real_integrable m (\x. h x$i)) /\
            measure_real_integral (restrict_measure m e) (\x. h x$i) =
            measure_real_integral m (\x. h x$i)`
      ASSUME_TAC THENL
       [X_GEN_TAC `i:num` THEN
        MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                       `\x. (h:A->complex) x$i`] mrir) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT];
        ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
    (* restrict_measure m k for compact k: carrier k, finite, open pieces. *)
    let rk = prove
     (`!G top (m:A measure_space) k.
            haar_measure G top m /\ compact_in top k
            ==> k IN measure_sets m /\
                measure_carrier(restrict_measure m k) = k /\
                measure_carrier(restrict_measure m k) IN
                  measure_finite(restrict_measure m k) /\
                (!u. open_in top u
                     ==> {x | x IN measure_carrier(restrict_measure m k) /\
                              x IN u} IN measure_sets(restrict_measure m k))`,
      REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `borel_in (top:A topology) k` ASSUME_TAC THENL
       [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`] RESTRICT_MEASURE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM INTER; INTER_SUBSET] THEN
      ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]) in
    prove
     (`!G top (m:A measure_space) (f:A->complex) k.
          haar_measure G top m /\
          continuous_map (top,euclidean) f /\
          compact_in top k /\
          (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
          ==> measure_integrable m f`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `k:A->bool`] rk) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `f:A->complex`] cr) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_conj o concl) o
          GEN_REWRITE_RULE I [haar_measure]) THEN
        REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
      MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL]) in
  (* the entries of a matrix product are continuous *)
  let arch_matrix_mul_entry_continuous = prove
   (`!(l:B ring) (u:((B->complex)->complex)^2^2) i j (s:B->complex).
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l)) /\
       s IN complex_embeddings l /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> continuous_map (general_linear_topology (infinite_adele_ring l)
                             (infinite_adele_topology l),euclidean)
             (\a. ((ring_matrix_mul (infinite_adele_ring l) u a)$i$j) s)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace(infinite_adele_topology l) =
                  ring_carrier(infinite_adele_ring (l:B ring))` ASSUME_TAC THENL
     [REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
      MATCH_MP_TAC(SET_RULE
       `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                  INFINITE_ADELE_RING] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!r1 c1. 1 <= r1 /\ r1 <= 2 /\ 1 <= c1 /\ c1 <= 2
            ==> continuous_map (general_linear_topology (infinite_adele_ring l)
                                  (infinite_adele_topology l),euclidean)
                  (\a:((B->complex)->complex)^2^2. (a$r1$c1) s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\a:((B->complex)->complex)^2^2. (a$r1$c1) s) =
                    (\z. z s) o (\a. a$r1$c1)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `infinite_adele_topology (l:B ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL;
                   CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; DIMINDEX_2];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\a:((B->complex)->complex)^2^2.
                  ((u:((B->complex)->complex)^2^2)$i$1) s * (a$1$j) s +
                  (u$i$2) s * (a$2$j) s` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
                      (a:((B->complex)->complex)^2^2) /\
                    ring_matrix (infinite_adele_ring l)
                      (u:((B->complex)->complex)^2^2)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE];
          ASM_REWRITE_TAC[ring_matrix]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[arch_ring_matrix_mul_eval; LAMBDA_BETA; DIMINDEX_2;
                   RESTRICTION];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
    ASM_SIMP_TAC[LE_REFL; ARITH; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
                 IN_UNIV]) in
  (* shifts of the line lin z w by a real parameter *)
  let arch_lin_shift = prove
   (`!(l:B ring) lin (z:((B->complex)->complex)^2^2)
      (w:((B->complex)->complex)^2^2) s0 t.
       (!x u s. (lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
                     real->((B->complex)->complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e)))
       ==> lin (lin z w s0) w t = lin z w (s0 + t)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
    ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
    ASM_REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING) in
  (* the decomposition coefficients: continuous, bounded on compacts *)
  let arch_cc_cont_bound = prove
   (`!(l:B ring) (u:((B->complex)->complex)^2^2)
      (k:((B->complex)->complex)^2^2->bool).
       number_field l /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l)) /\
       compact_in (general_linear_topology (infinite_adele_ring l)
                     (infinite_adele_topology l)) k
       ==> (!r. r IN (complex_embeddings l CROSS {T,F}) CROSS
                     ((1..2) CROSS (1..2))
                ==> continuous_map
                      (general_linear_topology (infinite_adele_ring l)
                         (infinite_adele_topology l),euclidean)
                      (\a. Cx((if SND(FST r)
                               then Re(((ring_matrix_mul (infinite_adele_ring l)
                                           u a)$FST(SND r)$SND(SND r))
                                       (FST(FST r)))
                               else Im(((ring_matrix_mul (infinite_adele_ring l)
                                           u a)$FST(SND r)$SND(SND r))
                                       (FST(FST r)))) / &2))) /\
           (?C. !a r. a IN k /\
                      r IN (complex_embeddings l CROSS {T,F}) CROSS
                           ((1..2) CROSS (1..2))
                      ==> abs((if SND(FST r)
                               then Re(((ring_matrix_mul (infinite_adele_ring l)
                                           u a)$FST(SND r)$SND(SND r))
                                       (FST(FST r)))
                               else Im(((ring_matrix_mul (infinite_adele_ring l)
                                           u a)$FST(SND r)$SND(SND r))
                                       (FST(FST r)))) / &2) <= C)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!r. r IN (complex_embeddings (l:B ring) CROSS {T,F}) CROSS
               ((1..2) CROSS (1..2))
          ==> continuous_map
                (general_linear_topology (infinite_adele_ring l)
                   (infinite_adele_topology l),euclidean)
                (\a. ((ring_matrix_mul (infinite_adele_ring l)
                         (u:((B->complex)->complex)^2^2)
                         (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r))
                     (FST(FST r)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; FST; SND] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC arch_matrix_mul_entry_continuous THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:((B->complex)->complex)^2^2->complex.
        continuous_map
          (general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology l),euclidean) f
        ==> continuous_map
              (general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology l),euclidean)
              (\a. Cx(Re(f a) / &2)) /\
            continuous_map
              (general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology l),euclidean)
              (\a. Cx(Im(f a) / &2))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\a. Cx(Re((f:((B->complex)->complex)^2^2->complex) a) / &2)) =
          (\z. Cx(&1 / &2) * (Cx o Re) z) o f`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; GSYM CX_MUL; CX_INJ] THEN
          REAL_ARITH_TAC;
          ALL_TAC];
        SUBGOAL_THEN
         `(\a. Cx(Im((f:((B->complex)->complex)^2^2->complex) a) / &2)) =
          (\z. Cx(&1 / &2) * (Cx o Im) z) o f`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; GSYM CX_MUL; CX_INJ] THEN
          REAL_ARITH_TAC;
          ALL_TAC]] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:complex topology` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_ON_CX_RE; CONTINUOUS_ON_CX_IM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:((B->complex)#bool)#(num#num)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_CASES_TAC `SND(FST(r:((B->complex)#bool)#(num#num)))` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. r IN (complex_embeddings (l:B ring) CROSS {T,F}) CROSS
               ((1..2) CROSS (1..2))
          ==> ?C. !a. a IN k
                      ==> norm(((ring_matrix_mul (infinite_adele_ring l)
                                  (u:((B->complex)->complex)^2^2)
                         (a:((B->complex)->complex)^2^2))$FST(SND r)
                                 $SND(SND r)) (FST(FST r))) <= C`
    MP_TAC THENL
     [X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:((B->complex)#bool)#(num#num)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`;
        `euclidean:complex topology`;
        `\a. ((ring_matrix_mul (infinite_adele_ring (l:B ring))
                 (u:((B->complex)->complex)^2^2)
                         (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r))
             (FST(FST(r:((B->complex)#bool)#(num#num))))`;
        `k:((B->complex)->complex)^2^2->bool`] IMAGE_COMPACT_IN) THEN
      ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:((B->complex)#bool)#(num#num)->real`) THEN
    MP_TAC(ISPECL [`B:((B->complex)#bool)#(num#num)->real`;
                   `(complex_embeddings (l:B ring) CROSS {T,F}) CROSS
                    ((1..2) CROSS (1..2))`] UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                 FINITE_COMPLEX_EMBEDDINGS] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(B:((B->complex)#bool)#(num#num)->real) r` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(((ring_matrix_mul (infinite_adele_ring (l:B ring))
                         (u:((B->complex)->complex)^2^2)
                         (a:((B->complex)->complex)^2^2))$FST(SND r)
                        $SND(SND r)) (FST(FST(r:((B->complex)#bool)#(num#
                            num)))))` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `((ring_matrix_mul (infinite_adele_ring (l:B ring))
                     (u:((B->complex)->complex)^2^2)
                         (a:((B->complex)->complex)^2^2))$FST(SND r)
                    $SND(SND r)) (FST(FST(r:((B->complex)#bool)#(num#num))))`
           COMPLEX_NORM_GE_RE_IM) THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC) in
  (* the decomposed derivative along lin y w at any real point *)
  let arch_lin_deriv_at_point = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
      (y:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2) s0.
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       lin y w s0 IN group_carrier(general_linear_group(infinite_adele_ring
           l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. q(lin y w (drop t))) has_vector_derivative
            vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
                (1..2))) (\r. Cx((if SND(FST r) then
                Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                (FST(FST r))) else Im(((w:((B->complex)->complex)^2^2)$FST(SND
                r)$SND(SND r)) (FST(FST r)))) / &2) * vector_derivative (\t.
                q(lin (lin (y:((B->complex)->complex)^2^2)
                (w:((B->complex)->complex)^2^2) (s0:real)) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST r)
                then (if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
                ii) else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
                (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r = (i,j)
                then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
                Cx(&0)))):((B->complex)->complex)^2^2) (drop t))) (at
                (lift(&0)))))
           (at (lift s0))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`;
                   `q:((B->complex)->complex)^2^2->complex`;
        `(lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y w s0`;
                   `w:((B->complex)->complex)^2^2`]
                       arch_deriv_direction_decomp) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y w (drop t))) =
      (\t. q(lin (lin y w s0) w (drop t))) o (\t. t - lift s0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `t:real^1` THEN
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `y:((B-> complex)->
            complex)^2^2`; `w:((B-> complex)-> complex)^2^2`; `s0:real`;
                     `drop(t - lift s0)`] arch_lin_shift) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[DROP_SUB; LIFT_DROP; REAL_ARITH `!a b:real. a + (b - a) = b`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t:real^1. t - lift s0`;
                   `\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (lin y w s0) w (drop t))`;
                   `vec 1:real^1`;
                   `vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2)
                       CROSS (1..2))) (\r. Cx((if SND(FST r) then
                       Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r))) else
                       Im(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r)))) / &2) * vector_derivative (\t. q(lin
                       (lin (y:((B->complex)->complex)^2^2)
                       (w:((B->complex)->complex)^2^2) (s0:real)) ((lambda i
                       j. RESTRICTION (complex_embeddings l) (\t. (if t =
                       FST(FST r) then (if SND r = (i,j) then (if SND(FST r)
                       then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t
                       = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                       cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
                       else ii) else Cx(&0)) else Cx(&0)))):
                       ((B->complex)->complex)^2^2) (drop t))) (at
                       (lift(&0))))`; `lift s0`] VECTOR_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `vec 1:real^1 = vec 1 - vec 0` SUBST1_TAC THENL
       [REWRITE_TAC[VECTOR_SUB_RZERO]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST];
      REWRITE_TAC[VECTOR_SUB_REFL; GSYM LIFT_NUM] THEN FIRST_ASSUM
          ACCEPT_TAC]) in
  (* a Lipschitz bound along the line lin y w (mean value bound) *)
  let arch_lin_lipschitz = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
      (y:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2) r0 K.
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!s. abs s <= r0
            ==> lin y w s IN
                group_carrier(general_linear_group(infinite_adele_ring l))) /\
       (!s. abs s <= r0
            ==> norm(vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2)
                CROSS (1..2))) (\r. Cx((if SND(FST r) then
                Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                (FST(FST r))) else Im(((w:((B->complex)->complex)^2^2)$FST(SND
                r)$SND(SND r)) (FST(FST r)))) / &2) * vector_derivative (\t.
                q(lin (lin (y:((B->complex)->complex)^2^2)
                (w:((B->complex)->complex)^2^2) (s:real)) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST r)
                then (if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
                ii) else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
                (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r = (i,j)
                then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
                Cx(&0)))):((B->complex)->complex)^2^2) (drop t))) (at
                (lift(&0))))) <= K)
       ==> !t. abs t < r0 ==> norm(q(lin y w t) - q(lin y w (&0))) <= K * abs
           t`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\z:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y w (drop z))`;
                   `\z:real^1. vsum ((complex_embeddings l CROSS {T,F}) CROSS
                       ((1..2) CROSS (1..2))) (\r. Cx((if SND(FST r) then
                       Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r))) else
                       Im(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r)))) / &2) * vector_derivative (\t. q(lin
                       (lin (y:((B->complex)->complex)^2^2)
                       (w:((B->complex)->complex)^2^2) (drop(z:real^1)))
                       ((lambda i j. RESTRICTION (complex_embeddings l) (\t.
                       (if t = FST(FST r) then (if SND r = (i,j) then (if
                       SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
                       Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
                       FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST
                       r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
                       ((B->complex)->complex)^2^2) (drop t))) (at
                       (lift(&0))))`;
                   `ball(vec 0:real^1,r0)`; `K:real`]
                       VECTOR_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_BALL; IN_BALL_0; NORM_1] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:real^1` THEN DISCH_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
        MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`;
                       `q:((B->complex)->complex)^2^2->complex`;
                           `y:((B->complex)->complex)^2^2`;
                           `w:((B->complex)->complex)^2^2`; `drop(z:real^1)`]
                      arch_lin_deriv_at_point) THEN
        REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE
         (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC));
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN(MP_TAC o SPECL [`lift t`; `vec 0:real^1`]) THEN
      REWRITE_TAC[LIFT_DROP; DROP_VEC; DROP_SUB; REAL_SUB_RZERO; REAL_ABS_NUM]
          THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN ACCEPT_TAC]]) in
  (* a norm bound of the decomposed derivative *)
  let arch_dec_bound = prove
   (`!(l:B ring) (w:((B->complex)->complex)^2^2)
       (q:((B->complex)->complex)^2^2->complex)
       (z:((B->complex)->complex)^2^2) C.
       number_field l /\
       (!r. r IN ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
           (1..2))) ==> abs((if SND(FST r) then
           Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r)) (FST(FST
           r))) else Im(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
           r)) (FST(FST r)))) / &2) <= C)
       ==> norm(vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
           (1..2))) (\r. Cx((if SND(FST r) then
           Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r)) (FST(FST
           r))) else Im(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
           r)) (FST(FST r)))) / &2) * vector_derivative (\t.
           (q:((B->complex)->complex)^2^2->complex)(lin
           (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
           (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,
           j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
           Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r))
           then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
           else Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2) (drop t)))
           (at (lift(&0))))) <= abs C * norm(vsum ((complex_embeddings l CROSS
           {T,F}) CROSS ((1..2) CROSS (1..2))) (\r. Cx(norm(vector_derivative
           (\t. (q:((B->complex)->complex)^2^2->complex)(lin
           (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
           (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,
           j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
           Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r))
           then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
           else Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2) (drop t)))
           (at (lift(&0)))))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                   FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX] THEN
    MP_TAC(ISPECL [`\r:((B->complex)#bool)#(num#num). Cx((if SND(FST r) then
        Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r)) (FST(FST
        r))) else Im(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
        (FST(FST r)))) / &2) * vector_derivative (\t.
        (q:((B->complex)->complex)^2^2->complex)(lin
        (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
        (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,j)
        then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) +
        (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then cnj(if
        SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
        else Cx(&0)))):((B->complex)->complex)^2^2) (drop t))) (at (lift(&0)))`;
                   `((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2)
                       CROSS (1..2)))`] VSUM_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> (x:real) <= y ==> x <= z`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2)
        CROSS (1..2))) (\r. abs(C:real) * norm(vector_derivative (\t.
        (q:((B->complex)->complex)^2^2->complex)(lin
        (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
        (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,j)
        then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) +
        (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then cnj(if
        SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
        else Cx(&0)))):((B->complex)->complex)^2^2) (drop t))) (at
        (lift(&0)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C:real` THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC]) in
  (* the derivative of a right convolution along lin x u at 0 *)
  let arch_right_conv_has_deriv = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (mu:(((B->complex)->complex)^2^2)measure_space)
      (q:((B->complex)->complex)^2^2->complex)
          (h:((B->complex)->complex)^2^2->complex)
          (c:((B->complex)->complex)^2^2->bool)
      (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
            (infinite_adele_topology l)) mu /\
       q IN d /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
                         (infinite_adele_topology l),euclidean) h /\
       compact_in (general_linear_topology (infinite_adele_ring l)
                     (infinite_adele_topology l)) c /\
       (!a. a IN topspace(general_linear_topology (infinite_adele_ring l)
                            (infinite_adele_topology l)) /\ ~(a IN c)
            ==> h a = Cx(&0)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. right_convolution (general_linear_group(infinite_adele_ring l))
                   mu q h (lin x u (drop t))) has_vector_derivative
            measure_integral mu (\a. vsum ((complex_embeddings l CROSS {T,F})
                CROSS ((1..2) CROSS (1..2))) (\r. Cx((if SND(FST r) then
                Re(((ring_matrix_mul (infinite_adele_ring l) u a)$FST(SND
                r)$SND(SND r)) (FST(FST r))) else Im(((ring_matrix_mul
                (infinite_adele_ring l) u a)$FST(SND r)$SND(SND r)) (FST(FST
                r)))) / &2) * vector_derivative (\t. q(lin (group_mul
                (general_linear_group(infinite_adele_ring l)) x a) ((lambda i
                j. RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST r)
                then (if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
                ii) else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
                (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r = (i,j)
                then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
                Cx(&0)))):((B->complex)->complex)^2^2) (drop t))) (at
                (lift(&0)))) * h a))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `topological_group (general_linear_group(infinite_adele_ring
        (l:B ring)):(((B->complex)->complex)^2^2)group)
        (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              ASSUME_TAC THENL
     [MP_TAC(ASSUME `haar_measure (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (mu:(((B->complex)->complex)^2^2)measure_space)`) THEN
      REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier
        (mu:(((B->complex)->complex)^2^2)measure_space) = group_carrier
        (general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `haar_measure (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (mu:(((B->complex)->complex)^2^2)measure_space)`) THEN
      REWRITE_TAC[haar_measure; radon_measure;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t:real^1. dist(t,lift(&0)) = abs(drop t)` (LABEL_TAC "dist")
    THENL [REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO];
           ALL_TAC] THEN
    SUBGOAL_THEN
     `!(g0:((B->complex)->complex)^2^2)
         (Q:((B->complex)->complex)^2^2->complex).
        g0 IN group_carrier (general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group) /\ continuous_map
            ((general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) Q
        ==> continuous_map ((general_linear_topology (infinite_adele_ring (l:B
            ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) (\a. Q(group_mul
              (general_linear_group(infinite_adele_ring (l:B ring)):
              (((B->complex)->complex)^2^2)group) g0 a))`
    (LABEL_TAC "tr") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\a. (Q:((B->complex)->complex)^2^2->complex)(group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) g0 a)) =
                    Q o (\a. group_mul
                        (general_linear_group(infinite_adele_ring (l:B ring)):
                        (((B->complex)->complex)^2^2)group) g0 a)` SUBST1_TAC
                        THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
          `(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)`; `(general_linear_topology
          (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `\a:((B->complex)->complex)^2^2.
              (g0:((B->complex)->complex)^2^2)`;
                     `\a:((B->complex)->complex)^2^2. a`]
                         CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_THEN MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Fn:((B->complex)->complex)^2^2->complex. continuous_map
         ((general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) Fn
          ==> continuous_map ((general_linear_topology (infinite_adele_ring
              (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) (\z. Cx(norm(Fn z)))`
    (LABEL_TAC "cxn") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(\z. Cx(norm((Fn:((B->complex)->complex)^2^2->complex)
          z))) = (\w. Cx(norm w)) o Fn`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:complex topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
          CONTINUOUS_ON_CX_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2)))` (LABEL_TAC "fin") THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                   FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    SUBGOAL_THEN `!r. r IN ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2))) ==> !i j. (((lambda i j. RESTRICTION
        (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,j)
        then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) +
        (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then cnj(if
        SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
        else Cx(&0)))):((B->complex)->complex)^2^2))$i$j IN
        ring_carrier(infinite_adele_ring l)`
    (LABEL_TAC "wwa") THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`s:B->complex`; `b:bool`; `i0:num`; `j0:num`] THEN
      STRIP_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC arch_sym_adele THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!(a:((B->complex)->complex)^2^2) i j. (ring_matrix_mul
        (infinite_adele_ring (l:B ring))
                     (u:((B->complex)->complex)^2^2) a)$i$j IN
                         ring_carrier(infinite_adele_ring l)`
    (LABEL_TAC "went") THENL
     [GEN_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
      MP_TAC(ISPECL [`infinite_adele_ring (l:B ring)`;
          `u:((B->complex)->complex)^2^2`; `a:((B->complex)->complex)^2^2`]
                    RING_MATRIX_MUL) THEN
      SIMP_TAC[ring_matrix; DIMINDEX_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. r IN ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2)
         CROSS (1..2))) ==> continuous_map ((general_linear_topology
         (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) (\z. vector_derivative (\t.
              (q:((B->complex)->complex)^2^2->complex)(lin
              (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
              (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r =
              (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
              Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
              r)) then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
              else ii) else Cx(&0)) else Cx(&0)))):
              ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0))))`
    (LABEL_TAC "dvc") THENL
     [X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o SPEC
          `(q:((B->complex)->complex)^2^2->complex)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `((lambda i j. RESTRICTION (complex_embeddings
          l) (\t. (if t = FST(FST r) then (if SND r = (i,j) then (if SND(FST
          r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t =
          RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r =
          (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
          Cx(&0)))):((B->complex)->complex)^2^2)` o CONJUNCT2) THEN
      ANTS_TAC THENL
       [USE_THEN "wwa" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o SPEC
       `\z:((B->complex)->complex)^2^2. vector_derivative (\t.
           (q:((B->complex)->complex)^2^2->complex)(lin
           (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
           (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,
           j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
           Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r))
           then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
           else Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2) (drop t)))
           (at (lift(&0)))`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map ((general_linear_topology
        (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) (\z:((B->complex)->complex)^2^2. vsum
              ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2) CROSS
              (1..2))) (\r. Cx(norm(vector_derivative (\t.
              (q:((B->complex)->complex)^2^2->complex)(lin
              (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
              (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r =
              (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
              Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
              r)) then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
              else ii) else Cx(&0)) else Cx(&0)))):
              ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0)))))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2)
              CROSS (1..2)))`;
                     `\(z:((B->complex)->complex)^2^2) (r:((B->complex)#bool)#
                         (num#num)).
                         Cx(norm(vector_derivative (\t.
                             (q:((B->complex)->complex)^2^2->complex)(lin
                             (z:((B->complex)->complex)^2^2) ((lambda i j.
                             RESTRICTION (complex_embeddings l) (\t. (if t =
                             FST(FST r) then (if SND r = (i,j) then (if
                             SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
                             Cx(&0)) + (if t = RESTRICTION (ring_carrier l)
                             (cnj o FST(FST r)) then cnj(if SND r = (i,j) then
                             (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
                             else Cx(&0)))):((B->complex)->complex)^2^2) (drop
                             t))) (at (lift(&0)))))`] CONTINUOUS_MAP_VSUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      USE_THEN "cxn" (MP_TAC o SPEC `\z:((B->complex)->complex)^2^2.
          vector_derivative (\t. (q:((B->complex)->complex)^2^2->complex)(lin
          (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
          (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,
          j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
          Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r))
          then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
          else Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2) (drop t)))
          (at (lift(&0)))`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "dvc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
        `(lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2)`; `x:((B-> complex)->
            complex)^2^2`; `u:((B-> complex)-> complex)^2^2`; `c:((B->
            complex)-> complex)^2^2-> bool`;
                   `\z:((B->complex)->complex)^2^2. vsum ((complex_embeddings
                       (l:B ring) CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))
                       (\r. Cx(norm(vector_derivative (\t.
                       (q:((B->complex)->complex)^2^2->complex)(lin
                       (z:((B->complex)->complex)^2^2) ((lambda i j.
                       RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST
                       r) then (if SND r = (i,j) then (if SND(FST r) then
                       Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t =
                       RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                       cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
                       else ii) else Cx(&0)) else Cx(&0)))):
                       ((B->complex)->complex)^2^2) (drop t))) (at
                       (lift(&0))))))`] arch_lin_compact_bound) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:real` (X_CHOOSE_THEN `B:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r0g")
       (LABEL_TAC "Bb"))))) THEN
    MP_TAC(ISPECL [`l:B ring`; `u:((B->complex)->complex)^2^2`;
        `c:((B->complex)->complex)^2^2->bool`] arch_cc_cont_bound) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ccc")
     (X_CHOOSE_THEN `C:real` (LABEL_TAC "Cb"))) THEN
    SUBGOAL_THEN
     `!(a:((B->complex)->complex)^2^2) s. a IN group_carrier
         (general_linear_group(infinite_adele_ring (l:B ring)):
         (((B->complex)->complex)^2^2)group) /\ abs s <= r0
            ==> group_mul (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group)
        ((lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s) a =
                lin (group_mul (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group) x a)
                    (ring_matrix_mul (infinite_adele_ring l) u a) s`
    (LABEL_TAC "gl") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC arch_gl2_mul_lin THEN
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (USE_THEN "r0g" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
      ALL_TAC] THEN
    REWRITE_TAC[right_convolution] THEN
    MP_TAC(ISPECL
     [`mu:(((B->complex)->complex)^2^2)measure_space`;
      `\(t:real^1) (a:((B->complex)->complex)^2^2).
          (q:((B->complex)->complex)^2^2->complex)(group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)
        ((lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u (drop t)) a) * (h:((B->
            complex)-> complex)^2^2-> complex) a`;
      `\a:((B->complex)->complex)^2^2. vsum ((complex_embeddings l CROSS {T,
          F}) CROSS ((1..2) CROSS (1..2))) (\r. Cx((if SND(FST r) then
          Re(((ring_matrix_mul (infinite_adele_ring (l:B ring))
          (u:((B->complex)->complex)^2^2)
          (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
          r))) else Im(((ring_matrix_mul (infinite_adele_ring (l:B ring))
          (u:((B->complex)->complex)^2^2)
          (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
          r)))) / &2) * vector_derivative (\t.
          (q:((B->complex)->complex)^2^2->complex)(lin ((group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (x:((B->complex)->complex)^2^2)
          (a:((B->complex)->complex)^2^2))) ((lambda i j. RESTRICTION
          (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r = (i,
          j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
          Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r))
          then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
          else Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2) (drop t)))
          (at (lift(&0)))) * (h:((B->complex)->complex)^2^2->complex) a`;
      `\a:((B->complex)->complex)^2^2. abs C * B *
          norm((h:((B->complex)->complex)^2^2->complex) a)`; `lift(&0)`;
          `r0:real`]
     HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      (* integrable along the line *)
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)`; `(general_linear_topology
          (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `mu:(((B->complex)->complex)^2^2)measure_space`;
        `\a:((B->complex)->complex)^2^2.
            (q:((B->complex)->complex)^2^2->complex)(group_mul
            (general_linear_group(infinite_adele_ring (l:B ring)):
            (((B->complex)->complex)^2^2)group)
        ((lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u (drop t)) a) * (h:((B->
            complex)-> complex)^2^2-> complex) a`;
        `c:((B->complex)->complex)^2^2->bool`]
            arch_haar_integrable_compact_support) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC continuous_map_complex_mul THEN
        CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        USE_THEN "tr" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "r0g" MATCH_MP_TAC THEN
          UNDISCH_TAC `dist(t:real^1,lift(&0)) < r0` THEN
          USE_THEN "dist" (fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
          USE_THEN "fam" (MP_TAC o SPEC
              `(q:((B->complex)->complex)^2^2->complex)`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN BETA_TAC
            THEN
        SUBGOAL_THEN `(h:((B->complex)->complex)^2^2->complex) a = Cx(&0)`
            SUBST1_TAC THENL
         [ASM_SIMP_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO]]];
      (* the derivative integrand is integrable *)
      MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)`; `(general_linear_topology
          (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `mu:(((B->complex)->complex)^2^2)measure_space`;
        `\a:((B->complex)->complex)^2^2. vsum ((complex_embeddings l CROSS {T,
            F}) CROSS ((1..2) CROSS (1..2))) (\r. Cx((if SND(FST r) then
            Re(((ring_matrix_mul (infinite_adele_ring (l:B ring))
            (u:((B->complex)->complex)^2^2)
            (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
            r))) else Im(((ring_matrix_mul (infinite_adele_ring (l:B ring))
            (u:((B->complex)->complex)^2^2)
            (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
            r)))) / &2) * vector_derivative (\t.
            (q:((B->complex)->complex)^2^2->complex)(lin ((group_mul
            (general_linear_group(infinite_adele_ring (l:B ring)):
            (((B->complex)->complex)^2^2)group)
            (x:((B->complex)->complex)^2^2) (a:((B->complex)->complex)^2^2)))
            ((lambda i j. RESTRICTION (complex_embeddings l) (\t. (if t =
            FST(FST r) then (if SND r = (i,j) then (if SND(FST r) then Cx(&1)
            else ii) else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
            (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r = (i,j) then
            (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
            ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0)))) *
            (h:((B->complex)->complex)^2^2->complex) a`;
        `c:((B->complex)->complex)^2^2->bool`]
            arch_haar_integrable_compact_support) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC continuous_map_complex_mul THEN
        CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (l:B
            ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2)
              CROSS (1..2)))`;
          `\(a:((B->complex)->complex)^2^2) (r:((B->complex)#bool)#(num#num)).
              Cx((if SND(FST r) then Re(((ring_matrix_mul (infinite_adele_ring
                  (l:B ring)) (u:((B->complex)->complex)^2^2)
                  (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r))
                  (FST(FST r))) else Im(((ring_matrix_mul (infinite_adele_ring
                  (l:B ring)) (u:((B->complex)->complex)^2^2)
                  (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r))
                  (FST(FST r)))) / &2) * vector_derivative (\t.
                  (q:((B->complex)->complex)^2^2->complex)(lin ((group_mul
                  (general_linear_group(infinite_adele_ring (l:B ring)):
                  (((B->complex)->complex)^2^2)group)
                  (x:((B->complex)->complex)^2^2)
                  (a:((B->complex)->complex)^2^2))) ((lambda i j. RESTRICTION
                  (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND
                  r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
                  Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l)
                  (cnj o FST(FST r)) then cnj(if SND r = (i,j) then (if
                  SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
                  ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0)))`]
                  CONTINUOUS_MAP_VSUM) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
        MATCH_MP_TAC continuous_map_complex_mul THEN CONJ_TAC THENL
         [USE_THEN "ccc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "tr" (MP_TAC o SPECL [`x:((B->complex)->complex)^2^2`;
              `\z:((B->complex)->complex)^2^2. vector_derivative (\t.
              (q:((B->complex)->complex)^2^2->complex)(lin
              (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
              (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r =
              (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
              Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
              r)) then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
              else ii) else Cx(&0)) else Cx(&0)))):
              ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0)))`]) THEN
          REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "dvc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN BETA_TAC
            THEN
        SUBGOAL_THEN `(h:((B->complex)->complex)^2^2->complex) a = Cx(&0)`
            SUBST1_TAC THENL
         [ASM_SIMP_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO]]];
      (* the dominating function is integrable *)
      SUBGOAL_THEN `measure_integrable
          (mu:(((B->complex)->complex)^2^2)measure_space)
                      (\a. Cx(abs C * B *
                          norm((h:((B->complex)->complex)^2^2->complex) a)))`
                          MP_TAC THENL
       [MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (l:B ring)):
           (((B->complex)->complex)^2^2)group)`; `(general_linear_topology
           (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `mu:(((B->complex)->complex)^2^2)measure_space`;
          `\a:((B->complex)->complex)^2^2. Cx(abs C * B *
              norm((h:((B->complex)->complex)^2^2->complex) a))`;
          `c:((B->complex)->complex)^2^2->bool`]
              arch_haar_integrable_compact_support) THEN
        DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[CX_MUL] THEN
          MATCH_MP_TAC continuous_map_complex_mul THEN CONJ_TAC THENL
           [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
            ALL_TAC] THEN
          MATCH_MP_TAC continuous_map_complex_mul THEN CONJ_TAC THENL
           [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
            USE_THEN "cxn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
              BETA_TAC THEN
          SUBGOAL_THEN `(h:((B->complex)->complex)^2^2->complex) a = Cx(&0)`
              SUBST1_TAC THENL
           [ASM_SIMP_TAC[];
            REWRITE_TAC[COMPLEX_NORM_0; REAL_MUL_RZERO]]];
        REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
        DISCH_THEN(MP_TAC o SPEC `1`) THEN
        REWRITE_TAC[ARITH; GSYM RE_DEF; RE_CX] THEN DISCH_THEN ACCEPT_TAC];
      (* the Lipschitz bound *)
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC
          `a:((B->complex)->complex)^2^2` THEN
      DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `(a:((B->complex)->complex)^2^2) IN group_carrier
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)` ASSUME_TAC THENL
       [UNDISCH_TAC `(a:((B->complex)->complex)^2^2) IN measure_carrier
           (mu:(((B->complex)->complex)^2^2)measure_space)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t:real^1` THEN USE_THEN "dist" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_TAC THEN
      REWRITE_TAC[LIFT_DROP; LIFT_NUM; VECTOR_SUB_RZERO; NORM_1] THEN
      ASM_CASES_TAC `(a:((B->complex)->complex)^2^2) IN c` THENL
       [USE_THEN "gl" (MP_TAC o SPECL [`a:((B->complex)->complex)^2^2`; `drop
           t`]) THEN
        ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
            ASM_REAL_ARITH_TAC];
                        DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "gl" (MP_TAC o SPECL [`a:((B->complex)->complex)^2^2`;
            `&0:real`]) THEN
        ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
            ASM_REAL_ARITH_TAC];
                        DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN
        MP_TAC(ISPECL [`l:B ring`;
        `(lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2)`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`;
                       `(q:((B->complex)->complex)^2^2->complex)`; `(group_mul
                           (general_linear_group(infinite_adele_ring (l:B
                           ring)):(((B->complex)->complex)^2^2)group)
                           (x:((B->complex)->complex)^2^2)
                           (a:((B->complex)->complex)^2^2))`;
                       `ring_matrix_mul (infinite_adele_ring (l:B ring))
                           (u:((B->complex)->complex)^2^2)
                           (a:((B->complex)->complex)^2^2)`;
                       `r0:real`; `abs(C:real) * (B:real)`]
                           arch_lin_lipschitz) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM
               ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC; USE_THEN "went" MATCH_ACCEPT_TAC;
            X_GEN_TAC `s:real` THEN DISCH_TAC THEN
            USE_THEN "gl" (MP_TAC o SPECL [`a:((B->complex)->complex)^2^2`;
                `s:real`]) THEN
            ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                            DISCH_THEN(SUBST1_TAC o SYM)] THEN
            MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
             [USE_THEN "r0g" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC];
            X_GEN_TAC `s:real` THEN DISCH_TAC THEN
            MATCH_MP_TAC REAL_LE_TRANS THEN
            EXISTS_TAC `abs C * norm((\z:((B->complex)->complex)^2^2. vsum
                ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2)
                CROSS (1..2))) (\r. Cx(norm(vector_derivative (\t.
                (q:((B->complex)->complex)^2^2->complex)(lin
                (z:((B->complex)->complex)^2^2) ((lambda i j. RESTRICTION
                (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r
                = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
                else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
                FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
                Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
                ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0)))))))
        ((lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (group_mul
            (general_linear_group(infinite_adele_ring (l:B ring)):(((B->
            complex)-> complex)^2^2)group) (x:((B-> complex)-> complex)^2^2)
            (a:((B-> complex)-> complex)^2^2))
                           (ring_matrix_mul (infinite_adele_ring l) u a) s))`
                               THEN
            CONJ_TAC THENL
             [REWRITE_TAC[] THEN MATCH_MP_TAC arch_dec_bound THEN
              CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
              X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
              USE_THEN "Cb" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM
                  ACCEPT_TAC;
              MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
              USE_THEN "gl" (MP_TAC o SPECL [`a:((B->complex)->complex)^2^2`;
                  `s:real`]) THEN
              ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                              DISCH_THEN(SUBST1_TAC o SYM)] THEN
              USE_THEN "Bb" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM
                  ACCEPT_TAC]];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `drop t`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
        MP_TAC(ISPEC `(h:((B->complex)->complex)^2^2->complex) a` NORM_POS_LE)
            THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `((abs C * B) * abs(drop t)) *
            norm((h:((B->complex)->complex)^2^2->complex) a)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REAL_ARITH_TAC];
        SUBGOAL_THEN `(h:((B->complex)->complex)^2^2->complex) a = Cx(&0)`
            SUBST1_TAC THENL
         [ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COMPLEX_NORM_0;
                    REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_LE_REFL]];
      (* the pointwise derivative *)
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC
          `a:((B->complex)->complex)^2^2` THEN
      DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `(a:((B->complex)->complex)^2^2) IN group_carrier
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)` ASSUME_TAC THENL
       [UNDISCH_TAC `(a:((B->complex)->complex)^2^2) IN measure_carrier
           (mu:(((B->complex)->complex)^2^2)measure_space)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
      EXISTS_TAC `\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (group_mul
            (general_linear_group(infinite_adele_ring (l:B ring)):(((B->
            complex)-> complex)^2^2)group) (x:((B-> complex)-> complex)^2^2)
            (a:((B-> complex)-> complex)^2^2))
                     (ring_matrix_mul (infinite_adele_ring l) u a) (drop t)) *
                         (h:((B->complex)->complex)^2^2->complex) a` THEN
      EXISTS_TAC `r0:real` THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `t:real^1` THEN USE_THEN "dist" (fun th -> REWRITE_TAC[th])
            THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "gl" (MP_TAC o SPECL [`a:((B->complex)->complex)^2^2`; `drop
            t`]) THEN
        ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
            ASM_REAL_ARITH_TAC];
                        DISCH_THEN SUBST1_TAC THEN REFL_TAC];
        MP_TAC(ISPECL [`l:B ring`;
        `(lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2)`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`;
                       `(q:((B->complex)->complex)^2^2->complex)`; `(group_mul
                           (general_linear_group(infinite_adele_ring (l:B
                           ring)):(((B->complex)->complex)^2^2)group)
                           (x:((B->complex)->complex)^2^2)
                           (a:((B->complex)->complex)^2^2))`;
                       `ring_matrix_mul (infinite_adele_ring (l:B ring))
                           (u:((B->complex)->complex)^2^2)
                           (a:((B->complex)->complex)^2^2)`]
                      arch_deriv_direction_decomp) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE USE_THEN "went" MATCH_ACCEPT_TAC ORELSE
           (MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));
          DISCH_TAC] THEN
        MP_TAC(ISPECL [`( * ):complex->complex->complex`;
          `\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (group_mul
            (general_linear_group(infinite_adele_ring (l:B ring)):(((B->
            complex)-> complex)^2^2)group) (x:((B-> complex)-> complex)^2^2)
            (a:((B-> complex)-> complex)^2^2))
                     (ring_matrix_mul (infinite_adele_ring l) u a) (drop t))`;
          `\t:real^1. (h:((B->complex)->complex)^2^2->complex) a`; `vsum
              ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))
              (\r. Cx((if SND(FST r) then Re(((ring_matrix_mul
              (infinite_adele_ring (l:B ring)) (u:((B->complex)->complex)^2^2)
              (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
              r))) else Im(((ring_matrix_mul (infinite_adele_ring (l:B ring))
              (u:((B->complex)->complex)^2^2)
              (a:((B->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
              r)))) / &2) * vector_derivative (\t.
              (q:((B->complex)->complex)^2^2->complex)(lin ((group_mul
              (general_linear_group(infinite_adele_ring (l:B ring)):
              (((B->complex)->complex)^2^2)group)
              (x:((B->complex)->complex)^2^2)
              (a:((B->complex)->complex)^2^2))) ((lambda i j. RESTRICTION
              (complex_embeddings l) (\t. (if t = FST(FST r) then (if SND r =
              (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
              Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
              r)) then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
              else ii) else Cx(&0)) else Cx(&0)))):
              ((B->complex)->complex)^2^2) (drop t))) (at (lift(&0))))`;
              `Cx(&0)`; `lift(&0)`]
          HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
        REWRITE_TAC[BILINEAR_COMPLEX_MUL; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]
            THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]];
          DISCH_THEN ACCEPT_TAC]]]) in
  (* integrability of a -> Q(x a) * H a for H with compact support *)
  let arch_rc_integrable = prove
   (`!(l:B ring) (mu:(((B->complex)->complex)^2^2)measure_space)
       (Q:((B->complex)->complex)^2^2->complex)
       (H:((B->complex)->complex)^2^2->complex)
      (c:((B->complex)->complex)^2^2->bool) (x:((B->complex)->complex)^2^2).
       haar_measure (general_linear_group(infinite_adele_ring l))
           (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) mu /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l),euclidean) Q /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l),euclidean) H /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) c /\
       (!a. a IN topspace(general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) /\ ~(a IN c) ==> H a = Cx(&0)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l))
       ==> measure_integrable mu (\a. Q(group_mul
           (general_linear_group(infinite_adele_ring l)) x a) * H a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topological_group (general_linear_group(infinite_adele_ring
        (l:B ring)):(((B->complex)->complex)^2^2)group)
        (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              ASSUME_TAC THENL
     [MP_TAC(ASSUME `haar_measure (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (mu:(((B->complex)->complex)^2^2)measure_space)`) THEN
      REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group)`; `(general_linear_topology
        (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `(mu:(((B->complex)->complex)^2^2)measure_space)`;
      `\a:((B->complex)->complex)^2^2.
          (Q:((B->complex)->complex)^2^2->complex)(group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (x:((B->complex)->complex)^2^2)
          a) * (H:((B->complex)->complex)^2^2->complex) a`;
      `c:((B->complex)->complex)^2^2->bool`]
          arch_haar_integrable_compact_support) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC continuous_map_complex_mul THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\a:((B->complex)->complex)^2^2.
          (Q:((B->complex)->complex)^2^2->complex)(group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (x:((B->complex)->complex)^2^2)
          a)) =
                    Q o (\a:((B->complex)->complex)^2^2. group_mul
                        (general_linear_group(infinite_adele_ring (l:B ring)):
                        (((B->complex)->complex)^2^2)group) x a)` SUBST1_TAC
                        THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
          `(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)`; `(general_linear_topology
          (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `\a:((B->complex)->complex)^2^2.
              (x:((B->complex)->complex)^2^2)`;
              `\a:((B->complex)->complex)^2^2. a`]
        CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_THEN MATCH_ACCEPT_TAC;
      REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  (* the integral as a finite vsum of right convolutions *)
  let arch_dec_integral_vsum = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (mu:(((B->complex)->complex)^2^2)measure_space)
      (q:((B->complex)->complex)^2^2->complex)
          (h:((B->complex)->complex)^2^2->complex)
          (c:((B->complex)->complex)^2^2->bool)
          (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2).
       number_field l /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu /\
       q IN d /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l),euclidean) h /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) c /\
       (!a. a IN topspace(general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) /\ ~(a IN c) ==> h a = Cx(&0)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
       ==> measure_integral mu (\a. vsum ((complex_embeddings l CROSS {T,F})
           CROSS ((1..2) CROSS (1..2))) (\r. Cx((if SND(FST r) then
           Re(((ring_matrix_mul (infinite_adele_ring l) u a)$FST(SND
           r)$SND(SND r)) (FST(FST r))) else Im(((ring_matrix_mul
           (infinite_adele_ring l) u a)$FST(SND r)$SND(SND r)) (FST(FST r))))
           / &2) * vector_derivative (\t. q(lin (group_mul
           (general_linear_group(infinite_adele_ring l)) x a) ((lambda i j.
           RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST r) then (if
           SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
           else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
           r)) then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
           ii) else Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2) (drop
           t))) (at (lift(&0)))) * h a) =
           vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
               (1..2))) (\r. right_convolution
               (general_linear_group(infinite_adele_ring l)) mu
                           (\z. vector_derivative (\t. q(lin (z) ((lambda i j.
                               RESTRICTION (complex_embeddings l) (\t. (if t =
                               FST(FST r) then (if SND r = (i,j) then (if
                               SND(FST r) then Cx(&1) else ii) else Cx(&0))
                               else Cx(&0)) + (if t = RESTRICTION
                               (ring_carrier l) (cnj o FST(FST r)) then cnj(if
                               SND r = (i,j) then (if SND(FST r) then Cx(&1)
                               else ii) else Cx(&0)) else Cx(&0)))):
                               ((B->complex)->complex)^2^2) (drop t))) (at
                               (lift(&0)))) (\a. Cx((if SND(FST r) then
                               Re(((ring_matrix_mul (infinite_adele_ring l) u
                               a)$FST(SND r)$SND(SND r)) (FST(FST r))) else
                               Im(((ring_matrix_mul (infinite_adele_ring l) u
                               a)$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2)
                               * h a) x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fam")
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `FINITE ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2)))`
     (LABEL_TAC "fin") THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                   FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    SUBGOAL_THEN `!r. r IN ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2))) ==> !i j. (((lambda i j. RESTRICTION
        (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if SND r
        = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
        Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
        cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
        Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2))$i$j IN
        ring_carrier(infinite_adele_ring l)`
    (LABEL_TAC "wwa") THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`s:B->complex`; `b:bool`; `i0:num`; `j0:num`] THEN
      STRIP_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC arch_sym_adele THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!r. r IN ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2))) ==> continuous_map ((general_linear_topology
        (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean) (\z:((B->complex)->complex)^2^2. vector_derivative
              (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0))))`
    (LABEL_TAC "dvc") THENL
     [X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(\z:((B->complex)->complex)^2^2. vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0)))) IN (d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool)` ASSUME_TAC THENL
       [USE_THEN "fam" (MP_TAC o SPEC
           `q:((B->complex)->complex)^2^2->complex`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
            ((B->complex)->complex)^2^2)` o CONJUNCT2) THEN
        ANTS_TAC THENL [USE_THEN "wwa" MATCH_MP_TAC THEN FIRST_ASSUM
            ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
        USE_THEN "fam" (MP_TAC o SPEC `\z:((B->complex)->complex)^2^2.
            vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0)))`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `u:((B->complex)->complex)^2^2`;
        `c:((B->complex)->complex)^2^2->bool`] arch_cc_cont_bound) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ccc" o CONJUNCT1) THEN
    REWRITE_TAC[right_convolution] THEN
    MP_TAC(ISPECL [`(mu:(((B->complex)->complex)^2^2)measure_space)`;
        `\(r:((B->complex)#bool)#(num#num)) (a:((B->complex)->complex)^2^2).
        vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (group_mul
            (general_linear_group(infinite_adele_ring (l:B ring)):(((B->
            complex)-> complex)^2^2)group) (x:((B-> complex)-> complex)^2^2)
            a) ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\t.
            (if t = FST(FST r) then (if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
            (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r = (i,j) then
            (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
            ((B-> complex)-> complex)^2^2) (drop t))) (at (lift(&0))) *
            (Cx((if SND(FST r) then Re(((ring_matrix_mul (infinite_adele_ring
            (l:B ring)) (u:((B-> complex)-> complex)^2^2) a)$FST(SND
            r)$SND(SND r)) (FST(FST r))) else Im(((ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (u:((B-> complex)-> complex)^2^2)
            a)$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2) * (h:((B->
            complex)-> complex)^2^2-> complex) a)`; `((complex_embeddings (l:B
            ring) CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))`]
      MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`;
          `(mu:(((B->complex)->complex)^2^2)measure_space)`;
          `\z:((B->complex)->complex)^2^2. vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0)))`; `\a:((B-> complex)->
            complex)^2^2. Cx((if SND(FST r) then Re(((ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (u:((B-> complex)-> complex)^2^2)
            a)$FST(SND r)$SND(SND r)) (FST(FST r))) else Im(((ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (u:((B-> complex)-> complex)^2^2)
            a)$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2) * (h:((B->
            complex)-> complex)^2^2-> complex) a`;
                     `c:((B->complex)->complex)^2^2->bool`;
                         `x:((B->complex)->complex)^2^2`] arch_rc_integrable)
                         THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "dvc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THENL
         [MATCH_MP_TAC continuous_map_complex_mul THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "ccc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
        `a:((B->complex)->complex)^2^2` THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[GSYM(MATCH_MP VSUM_COMPLEX_RMUL
        th)]) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `r:((B->complex)#bool)#(num#num)` THEN
        DISCH_TAC THEN
    BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]) in
  (* the vector derivative of a finite vsum *)
  let arch_has_vderiv_vsum = prove
   (`!s. FINITE s ==> !(f:A->real^1->complex) f' x.
       (!i. i IN s ==> ((f i) has_vector_derivative (f' i)) (at x))
       ==> ((\z. vsum s (\i. f i z)) has_vector_derivative (vsum s f')) (at x)`,
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[VSUM_CLAUSES] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
      MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`f:A->real^1->complex`; `f':A->complex`;
        `x:real^1`] THEN
      DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_INSERT];
        FIRST_X_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]]]) in
  (* right convolution against a finite vsum *)
  let arch_rc_vsum_right = prove
   (`!(l:B ring) (mu:(((B->complex)->complex)^2^2)measure_space) (k:I->bool)
       (Q:((B->complex)->complex)^2^2->complex)
      (h:I->((B->complex)->complex)^2^2->complex)
          (c:((B->complex)->complex)^2^2->bool) (x:((B->complex)->complex)^2^2).
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu /\
       FINITE k /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l),euclidean) Q /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) c /\
       (!i. i IN k
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) (h i) /\
                !a. a IN topspace(general_linear_topology (infinite_adele_ring
                    l) (infinite_adele_topology l)) /\ ~(a IN c) ==> h i a =
                    Cx(&0)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l))
       ==> right_convolution (general_linear_group(infinite_adele_ring l)) mu Q
             (\a. vsum k (\i. h i a)) x =
           vsum k (\i. right_convolution
               (general_linear_group(infinite_adele_ring l))
                         mu Q (h i) x)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[right_convolution] THEN
    MP_TAC(ISPECL [`(mu:(((B->complex)->complex)^2^2)measure_space)`;
      `\(i:I) (a:((B->complex)->complex)^2^2).
          (Q:((B->complex)->complex)^2^2->complex)(group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (x:((B->complex)->complex)^2^2)
          a) * (h:I->((B->complex)->complex)^2^2->complex) i a`;
      `k:I->bool`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
          THEN
      MP_TAC(ISPECL [`l:B ring`;
          `(mu:(((B->complex)->complex)^2^2)measure_space)`;
          `Q:((B->complex)->complex)^2^2->complex`;
          `(h:I->((B->complex)->complex)^2^2->complex) i`;
                     `c:((B->complex)->complex)^2^2->bool`;
                         `x:((B->complex)->complex)^2^2`] arch_rc_integrable)
                         THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]) in
  (* a finite vsum of right convolutions along lin x u: derivative *)
  let arch_rc_sum_line_deriv = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (mu:(((B->complex)->complex)^2^2)measure_space)
      (K:(((B->complex)->complex)^2^2->complex)->bool)
        (H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) (cc:((B-> complex)-> complex)^2^2-> bool)
            (x:((B-> complex)-> complex)^2^2) (u:((B-> complex)-> complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu /\
       FINITE K /\ K SUBSET d /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) cc /\
       (!q. q IN K
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) (H q) /\
                !a. a IN topspace(general_linear_topology (infinite_adele_ring
                    l) (infinite_adele_topology l)) /\ ~(a IN cc) ==> H q a =
                    Cx(&0)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. vsum K (\q. right_convolution
           (general_linear_group(infinite_adele_ring l))
                               mu q (H q) (lin x u (drop t))))
                                   has_vector_derivative
            vsum K (\q. vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2)
                CROSS (1..2))) (\r. right_convolution
                (general_linear_group(infinite_adele_ring l)) mu
                           (\z. vector_derivative (\t. q(lin (z) ((lambda i j.
                               RESTRICTION (complex_embeddings l) (\t. (if t =
                               FST(FST r) then (if SND r = (i,j) then (if
                               SND(FST r) then Cx(&1) else ii) else Cx(&0))
                               else Cx(&0)) + (if t = RESTRICTION
                               (ring_carrier l) (cnj o FST(FST r)) then cnj(if
                               SND r = (i,j) then (if SND(FST r) then Cx(&1)
                               else ii) else Cx(&0)) else Cx(&0)))):
                               ((B->complex)->complex)^2^2) (drop t))) (at
                               (lift(&0)))) (\a. Cx((if SND(FST r) then
                               Re(((ring_matrix_mul (infinite_adele_ring l) u
                               a)$FST(SND r)$SND(SND r)) (FST(FST r))) else
                               Im(((ring_matrix_mul (infinite_adele_ring l) u
                               a)$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2)
                               * H q a) x))) (at (lift(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `K:(((B->complex)->complex)^2^2->complex)->bool`
        arch_has_vderiv_vsum) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\(q:((B->complex)->complex)^2^2->complex) (t:real^1). right_convolution
         (general_linear_group(infinite_adele_ring (l:B ring)):
         (((B->complex)->complex)^2^2)group)
         (mu:(((B->complex)->complex)^2^2)measure_space) q
        ((H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q) ((lin:((B-> complex)-> complex)^2^2->
            ((B-> complex)-> complex)^2^2-> real-> ((B-> complex)->
            complex)^2^2) x u (drop t))`;
      `\q:((B->complex)->complex)^2^2->complex. vsum ((complex_embeddings (l:B
          ring) CROSS {T,F}) CROSS ((1..2) CROSS (1..2))) (\r.
          right_convolution (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group)
          (mu:(((B->complex)->complex)^2^2)measure_space)
          (\z:((B->complex)->complex)^2^2. vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0))))
         (\a:((B->complex)->complex)^2^2. Cx((if SND(FST r) then
             Re(((ring_matrix_mul (infinite_adele_ring (l:B ring))
             (u:((B->complex)->complex)^2^2) a)$FST(SND r)$SND(SND r))
             (FST(FST r))) else Im(((ring_matrix_mul (infinite_adele_ring (l:B
             ring)) (u:((B->complex)->complex)^2^2) a)$FST(SND r)$SND(SND r))
             (FST(FST r)))) / &2) *
        (H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q a) (x:((B-> complex)-> complex)^2^2))`;
      `lift(&0)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:((B->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:((B->complex)->complex)^2^2->complex) IN d` ASSUME_TAC
        THENL
     [MP_TAC(ASSUME `(K:(((B->complex)->complex)^2^2->complex)->bool) SUBSET
         d`) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM
          ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`; `(mu:(((B-> complex)->
            complex)^2^2)measure_space)`;
      `q:((B->complex)->complex)^2^2->complex`;
        `(H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q`; `cc:((B-> complex)-> complex)^2^2->
            bool`; `x:((B-> complex)-> complex)^2^2`; `u:((B-> complex)->
            complex)^2^2`]
      arch_dec_integral_vsum) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`; `(mu:(((B-> complex)->
            complex)^2^2)measure_space)`;
      `q:((B->complex)->complex)^2^2->complex`;
        `(H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q`; `cc:((B-> complex)-> complex)^2^2->
            bool`; `x:((B-> complex)-> complex)^2^2`; `u:((B-> complex)->
            complex)^2^2`]
      arch_right_conv_has_deriv) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[]]) in
  (* regrouping a finite vsum along a map PHI *)
  let arch_rc_regroup = prove
   (`!(l:B ring) (mu:(((B->complex)->complex)^2^2)measure_space)
       (K:(((B->complex)->complex)^2^2->complex)->bool) (S:J->bool)
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (W:(((B-> complex)-> complex)^2^2->
            complex)-> J-> ((B-> complex)-> complex)^2^2-> complex)
      (cc:((B->complex)->complex)^2^2->bool) (x:((B->complex)->complex)^2^2).
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu /\
       FINITE K /\ FINITE S /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) cc /\
       (!q r. q IN K /\ r IN S
              ==> continuous_map (general_linear_topology (infinite_adele_ring
                  l) (infinite_adele_topology l),euclidean) (PHI q r) /\
                  continuous_map (general_linear_topology (infinite_adele_ring
                      l) (infinite_adele_topology l),euclidean) (W q r) /\
                  !a. a IN topspace(general_linear_topology
                      (infinite_adele_ring l) (infinite_adele_topology l)) /\
                      ~(a IN cc) ==> W q r a = Cx(&0)) /\
       x IN group_carrier(general_linear_group(infinite_adele_ring l))
       ==> vsum K (\q. vsum S (\r. right_convolution
                                    (general_linear_group(infinite_adele_ring
                                        l)) mu
                                    (PHI q r) (W q r) x)) =
           vsum (IMAGE (\pr. PHI (FST pr) (SND pr)) (K CROSS S))
             (\y. right_convolution (general_linear_group(infinite_adele_ring
                 l)) mu y
                    (\a. vsum {pr | pr IN K CROSS S /\ PHI (FST pr) (SND pr) =
                        y}
                              (\pr. W (FST pr) (SND pr) a)) x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`K:(((B->complex)->complex)^2^2->complex)->bool`;
        `\q:((B->complex)->complex)^2^2->complex. (S:J->bool)`;
      `\(q:((B->complex)->complex)^2^2->complex) (r:J). right_convolution
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)
          (mu:(((B->complex)->complex)^2^2)measure_space)
        ((PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) q r) ((W:(((B-> complex)-> complex)^2^2->
            complex)-> J-> ((B-> complex)-> complex)^2^2-> complex) q r)
            (x:((B-> complex)-> complex)^2^2)`]
      VSUM_VSUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM CROSS]
        THEN
    SUBGOAL_THEN `FINITE ((K:(((B->complex)->complex)^2^2->complex)->bool)
        CROSS (S:J->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
      [MATCH_MP (ISPEC `\pr:(((B->complex)->complex)^2^2->complex)#J.
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr)`
                 VSUM_IMAGE_GEN) th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
        `y:((B->complex)->complex)^2^2->complex` THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[IN_IMAGE; EXISTS_PAIR_THM; FST; SND;
        IN_CROSS]) THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:((B->complex)->complex)^2^2->complex`
        (X_CHOOSE_THEN `r0:J`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN BETA_TAC THEN
    SUBGOAL_THEN `continuous_map (general_linear_topology (infinite_adele_ring
        l) (infinite_adele_topology l),euclidean)
        ((PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (q0:((B-> complex)-> complex)^2^2->
            complex) (r0:J))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`q0:((B->complex)->complex)^2^2->complex`;
         `r0:J`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
        `(mu:(((B->complex)->complex)^2^2)measure_space)`;
      `{pr | pr IN (K:(((B->complex)->complex)^2^2->complex)->bool) CROSS
          (S:J->bool) /\
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) =
             PHI (q0:((B->complex)->complex)^2^2->complex) (r0:J)}`;
        `(PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (q0:((B-> complex)-> complex)^2^2->
            complex) (r0:J)`;
      `\(pr:(((B->complex)->complex)^2^2->complex)#J)
          (a:((B->complex)->complex)^2^2).
        (W:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) a`;
      `cc:((B->complex)->complex)^2^2->bool`; `x:((B->complex)->complex)^2^2`]
          arch_rc_vsum_right) THEN
    REWRITE_TAC[] THEN BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `(K:(((B->complex)->complex)^2^2->complex)->bool) CROSS
            (S:J->bool)` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
        BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN MAP_EVERY X_GEN_TAC
            [`q1:((B->complex)->complex)^2^2->complex`; `r1:J`] THEN STRIP_TAC
            THEN
        FIRST_ASSUM(MP_TAC o SPECL [`q1:((B->complex)->complex)^2^2->complex`;
            `r1:J`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND; ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`q1:((B->complex)->complex)^2^2->complex`; `r1:J`]
        THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]) in
  (* regrouping a family of finite vsums (fibre weights) *)
  let arch_rc_regroup_family = prove
   (`!(l:B ring) (mu:(((B->complex)->complex)^2^2)measure_space)
       (K:(((B->complex)->complex)^2^2->complex)->bool) (S:J->bool)
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (W:(((B-> complex)-> complex)^2^2->
            complex)-> J-> ((B-> complex)-> complex)^2^2-> complex)
      (cc:((B->complex)->complex)^2^2->bool)
          (d:((((B->complex)->complex)^2^2)->complex)->bool).
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu /\
       FINITE K /\ FINITE S /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) cc /\
       (!q r. q IN K /\ r IN S
              ==> PHI q r IN d /\
                  continuous_map (general_linear_topology (infinite_adele_ring
                      l) (infinite_adele_topology l),euclidean) (PHI q r) /\
                  continuous_map (general_linear_topology (infinite_adele_ring
                      l) (infinite_adele_topology l),euclidean) (W q r) /\
                  !a. a IN topspace(general_linear_topology
                      (infinite_adele_ring l) (infinite_adele_topology l)) /\
                      ~(a IN cc) ==> W q r a = Cx(&0))
       ==> ?K' H'. FINITE K' /\ K' SUBSET d /\
                   (!q. q IN K'
                        ==> continuous_map (general_linear_topology
                            (infinite_adele_ring l) (infinite_adele_topology
                            l),euclidean) (H' q) /\
                            !a. a IN topspace(general_linear_topology
                                (infinite_adele_ring l)
                                (infinite_adele_topology l)) /\ ~(a IN cc) ==>
                                H' q a = Cx(&0)) /\
                   !x. x IN
                       group_carrier(general_linear_group(infinite_adele_ring
                       l))
                       ==> vsum K (\q. vsum S (\r. right_convolution
                                (general_linear_group(infinite_adele_ring l)) mu
                                          (PHI q r) (W q r) x)) =
                           vsum K' (\q. right_convolution
                                (general_linear_group(infinite_adele_ring l)) mu
                                          q (H' q) x)`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `IMAGE (\pr:(((B->complex)->complex)^2^2->complex)#J.
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr))
                      ((K:(((B->complex)->complex)^2^2->complex)->bool) CROSS
                          (S:J->bool))` THEN
    EXISTS_TAC `\(y:((B->complex)->complex)^2^2->complex)
        (a:((B->complex)->complex)^2^2).
       vsum {pr | pr IN (K:(((B->complex)->complex)^2^2->complex)->bool) CROSS
           (S:J->bool) /\
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) = y}
            (\pr.
        (W:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) a)` THEN
    BETA_TAC THEN
    SUBGOAL_THEN `FINITE ((K:(((B->complex)->complex)^2^2->complex)->bool)
        CROSS (S:J->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`q1:((B->complex)->complex)^2^2->complex`; `r1:J`]
          THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`q1:((B->complex)->complex)^2^2->complex`;
          `r1:J`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`q1:((B->complex)->complex)^2^2->complex`; `r1:J`]
          THEN STRIP_TAC THEN
      SUBGOAL_THEN `FINITE {pr | pr IN
          (K:(((B->complex)->complex)^2^2->complex)->bool) CROSS (S:J->bool) /\
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) = PHI q1 r1}`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `(K:(((B->complex)->complex)^2^2->complex)->bool) CROSS
            (S:J->bool)` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (l:B
           ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
          `{pr | pr IN (K:(((B->complex)->complex)^2^2->complex)->bool) CROSS
              (S:J->bool) /\
        (PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) = PHI q1 r1}`;
          `\(a:((B->complex)->complex)^2^2)
              (pr:(((B->complex)->complex)^2^2->complex)#J).
        (W:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex) (FST pr) (SND pr) a`]
          CONTINUOUS_MAP_VSUM) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
        BETA_TAC THEN REWRITE_TAC[FST; SND; ETA_AX] THEN
        MAP_EVERY X_GEN_TAC [`q2:((B->complex)->complex)^2^2->complex`;
            `r2:J`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`q2:((B->complex)->complex)^2^2->complex`;
            `r2:J`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
        BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`q2:((B->complex)->complex)^2^2->complex`;
            `r2:J`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`q2:((B->complex)->complex)^2^2->complex`;
            `r2:J`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[COMPLEX_VEC_0]]];
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`;
          `(mu:(((B->complex)->complex)^2^2)measure_space)`;
          `K:(((B->complex)->complex)^2^2->complex)->bool`; `S:J->bool`;
        `PHI:(((B-> complex)-> complex)^2^2-> complex)-> J-> ((B-> complex)->
            complex)^2^2-> complex`; `W:(((B-> complex)-> complex)^2^2->
            complex)-> J-> ((B-> complex)-> complex)^2^2-> complex`;
                     `cc:((B->complex)->complex)^2^2->bool`;
                         `x:((B->complex)->complex)^2^2`] arch_rc_regroup) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`q:((B->complex)->complex)^2^2->complex`;
            `r:J`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        DISCH_THEN ACCEPT_TAC]]) in
  (* right convolutions of a family stay in a family *)
  let arch_rc_family = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (mu:(((B->complex)->complex)^2^2)measure_space).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu
       ==> ?d'. (!q g c. q IN d /\
                         continuous_map (general_linear_topology
                             (infinite_adele_ring l) (infinite_adele_topology
                             l),euclidean) g /\
                         compact_in (general_linear_topology
                             (infinite_adele_ring l) (infinite_adele_topology
                             l)) c /\
                         (!a. a IN topspace(general_linear_topology
                             (infinite_adele_ring l) (infinite_adele_topology
                             l)) /\ ~(a IN c) ==> g a = Cx(&0))
                         ==> right_convolution
                             (general_linear_group(infinite_adele_ring l))
                               mu q g IN d') /\
                (!q. q IN d'
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d')`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
      (CONJUNCTS_THEN2 (LABEL_TAC "fam") ASSUME_TAC))) THEN
    SUBGOAL_THEN `FINITE ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2)))` (LABEL_TAC "fin") THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                   FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    EXISTS_TAC `{p:((B->complex)->complex)^2^2->complex | ?K H cc. FINITE K /\
        K SUBSET (d:((((B->complex)->complex)^2^2)->complex)->bool) /\
       compact_in (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              cc /\
       (!q. q IN K ==> continuous_map ((general_linear_topology
           (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology),
              euclidean)
        ((H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q) /\
                       !a. a IN topspace (general_linear_topology
                           (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              /\ ~(a IN cc) ==> H q a = Cx(&0)) /\
       !x. x IN topspace (general_linear_topology (infinite_adele_ring (l:B
           ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              ==> p x = vsum K (\q. right_convolution
              (general_linear_group(infinite_adele_ring (l:B ring)):
              (((B->complex)->complex)^2^2)group)
              (mu:(((B->complex)->complex)^2^2)measure_space) q (H q) x)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`{q:((B->complex)->complex)^2^2->complex}`;
          `\q':((B->complex)->complex)^2^2->complex.
          (g:((B->complex)->complex)^2^2->complex)`;
          `c:((B->complex)->complex)^2^2->bool`] THEN
      REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
      BETA_TAC THEN REWRITE_TAC[VSUM_SING] THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `p:((B->complex)->complex)^2^2->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `K:(((B->complex)->complex)^2^2->complex)->bool`
        (X_CHOOSE_THEN
`H:(((B->complex)->complex)^2^2->complex)->((B->complex)->complex)^2^2->complex`
      (X_CHOOSE_THEN `cc:((B->complex)->complex)^2^2->bool` (CONJUNCTS_THEN2
          ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hk")
           (LABEL_TAC "pe")))))))) THEN
    SUBGOAL_THEN `!q:((B->complex)->complex)^2^2->complex. q IN K ==> q IN d`
        (LABEL_TAC "kd") THENL
     [MP_TAC(ASSUME `(K:(((B->complex)->complex)^2^2->complex)->bool) SUBSET
         d`) THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:((B->complex)->complex)^2^2. vsum K (\q.
          right_convolution (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group)
          (mu:(((B->complex)->complex)^2^2)measure_space) q
        ((H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q) x)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN BETA_TAC
           THEN CONV_TAC SYM_CONV THEN
        USE_THEN "pe" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `K:(((B->complex)->complex)^2^2->complex)->bool`;
        `\(x:((B->complex)->complex)^2^2)
            (q:((B->complex)->complex)^2^2->complex). right_convolution
            (general_linear_group(infinite_adele_ring (l:B ring)):
            (((B->complex)->complex)^2^2)group)
            (mu:(((B->complex)->complex)^2^2)measure_space) q
        ((H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q) x`]
        CONTINUOUS_MAP_VSUM) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `q:((B->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
          REWRITE_TAC[ETA_AX] THEN
      USE_THEN "hk" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`)
          THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RIGHT_CONVOLUTION THEN EXISTS_TAC
          `cc:((B->complex)->complex)^2^2->bool` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "fam" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`)
          THEN
      ANTS_TAC THENL [USE_THEN "kd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!r. r IN ((complex_embeddings (l:B ring) CROSS {T,F}) CROSS
        ((1..2) CROSS (1..2))) ==> !i j. (((lambda i j. RESTRICTION
        (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if SND r
        = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
        Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
        cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
        Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2))$i$j IN
        ring_carrier(infinite_adele_ring l)`
    (LABEL_TAC "wwa") THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`s:B->complex`; `b:bool`; `i0:num`; `j0:num`] THEN
      STRIP_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC arch_sym_adele THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `u:((B->complex)->complex)^2^2`;
        `cc:((B->complex)->complex)^2^2->bool`] arch_cc_cont_bound) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "ccc" o CONJUNCT1) THEN
    SUBGOAL_THEN `topological_group (general_linear_group(infinite_adele_ring
        (l:B ring)):(((B->complex)->complex)^2^2)group)
        (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              ASSUME_TAC THENL
     [MP_TAC(ASSUME `haar_measure (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (mu:(((B->complex)->complex)^2^2)measure_space)`) THEN
      REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:((B->complex)->complex)^2^2. x IN topspace
        (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
                  ==> ((\t:real^1.
        (p:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) x u (drop t))) has_vector_derivative
                       vsum K (\q. vsum ((complex_embeddings (l:B ring) CROSS
                           {T,F}) CROSS ((1..2) CROSS (1..2))) (\r.
                           right_convolution
                           (general_linear_group(infinite_adele_ring (l:B
                           ring)):(((B->complex)->complex)^2^2)group)
                           (mu:(((B->complex)->complex)^2^2)measure_space)
                           (\z:((B->complex)->complex)^2^2. vector_derivative
                           (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0)))) (\a:((B-> complex)->
            complex)^2^2. Cx((if SND(FST r) then Re(((ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (u:((B-> complex)-> complex)^2^2)
            a)$FST(SND r)$SND(SND r)) (FST(FST r))) else Im(((ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (u:((B-> complex)-> complex)^2^2)
            a)$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2) * (H:(((B->
            complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q a) (x:((B-> complex)-> complex)^2^2))))
            (at (lift(&0)))` (LABEL_TAC "dsum") THENL
     [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY])
          THEN
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `x:((B-> complex)->
            complex)^2^2`; `u:((B-> complex)-> complex)^2^2`; `cc:((B->
            complex)-> complex)^2^2-> bool`;
                     `\z:((B->complex)->complex)^2^2. Cx(&0)`]
                         arch_lin_compact_bound) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `b:real`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rr") (K
            ALL_TAC))))) THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
      EXISTS_TAC `\t:real^1. vsum K (\q. right_convolution
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group)
          (mu:(((B->complex)->complex)^2^2)measure_space) q
        ((H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q) ((lin:((B-> complex)-> complex)^2^2->
            ((B-> complex)-> complex)^2^2-> real-> ((B-> complex)->
            complex)^2^2) x u (drop t)))` THEN
      EXISTS_TAC `r:real` THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC
            SYM_CONV THEN
        USE_THEN "pe" MATCH_MP_TAC THEN
            REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        USE_THEN "rr" MATCH_MP_TAC THEN
        UNDISCH_TAC `dist(t:real^1,lift(&0)) < r` THEN
        REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
            REAL_ARITH_TAC;
        MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`; `(mu:(((B-> complex)->
            complex)^2^2)measure_space)`;
          `K:(((B->complex)->complex)^2^2->complex)->bool`;
        `H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex`; `cc:((B-> complex)-> complex)^2^2-> bool`;
            `x:((B-> complex)-> complex)^2^2`; `u:((B-> complex)->
            complex)^2^2`]
          arch_rc_sum_line_deriv) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN ACCEPT_TAC]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      USE_THEN "dsum" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[VECTOR_DERIVATIVE_WORKS; MATCH_MP
          VECTOR_DERIVATIVE_AT th; th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
        `(mu:(((B->complex)->complex)^2^2)measure_space)`;
        `K:(((B->complex)->complex)^2^2->complex)->bool`;
        `((complex_embeddings (l:B ring) CROSS {T,F}) CROSS ((1..2) CROSS
        (1..2)))`; `(\(q:((B->complex)->complex)^2^2->complex)
        (r:((B->complex)#bool)#(num#num)) (z:((B->complex)->complex)^2^2).
        vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0))))`; `(\(q:((B-> complex)->
            complex)^2^2-> complex) (r:((B-> complex)#bool)#(num#num))
            (a:((B-> complex)-> complex)^2^2). Cx((if SND(FST r) then
            Re(((ring_matrix_mul (infinite_adele_ring (l:B ring)) (u:((B->
            complex)-> complex)^2^2) a)$FST(SND r)$SND(SND r)) (FST(FST r)))
            else Im(((ring_matrix_mul (infinite_adele_ring (l:B ring))
            (u:((B-> complex)-> complex)^2^2) a)$FST(SND r)$SND(SND r))
            (FST(FST r)))) / &2) * (H:(((B-> complex)-> complex)^2^2->
            complex)-> ((B-> complex)-> complex)^2^2-> complex) q a)`;
                   `cc:((B->complex)->complex)^2^2->bool`;
                       `d:((((B->complex)->complex)^2^2)->complex)->bool`]
                       arch_rc_regroup_family) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY X_GEN_TAC [`q:((B->complex)->complex)^2^2->complex`;
          `r:((B->complex)#bool)#(num#num)`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(q:((B->complex)->complex)^2^2->complex) IN d` ASSUME_TAC
          THENL
       [USE_THEN "kd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(\z:((B->complex)->complex)^2^2. vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0)))) IN (d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool)` ASSUME_TAC THENL
       [USE_THEN "fam" (MP_TAC o SPEC
           `q:((B->complex)->complex)^2^2->complex`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):
            ((B->complex)->complex)^2^2)` o CONJUNCT2) THEN
        ANTS_TAC THENL [USE_THEN "wwa" MATCH_MP_TAC THEN FIRST_ASSUM
            ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
        ALL_TAC] THEN
      USE_THEN "hk" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`)
          THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fam" (MP_TAC o SPEC `\z:((B->complex)->complex)^2^2.
            vector_derivative (\t.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (z) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else
            Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier l) (cnj o
            FST(FST r)) then cnj(if SND r = (i,j) then (if SND(FST r) then
            Cx(&1) else ii) else Cx(&0)) else Cx(&0)))):((B-> complex)->
            complex)^2^2) (drop t))) (at (lift(&0)))`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        MATCH_MP_TAC continuous_map_complex_mul THEN CONJ_TAC THENL
         [USE_THEN "ccc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC];
        X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
        SUBGOAL_THEN
        `(H:(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex) q a = Cx(&0)` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[COMPLEX_MUL_RZERO]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `K':(((B->complex)->complex)^2^2->complex)->bool`
        (X_CHOOSE_THEN
        `H':(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rg")))))) THEN
    MAP_EVERY EXISTS_TAC [`K':(((B->complex)->complex)^2^2->complex)->bool`;
        `H':(((B-> complex)-> complex)^2^2-> complex)-> ((B-> complex)->
            complex)^2^2-> complex`; `cc:((B-> complex)-> complex)^2^2->
            bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "dsum" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
    USE_THEN "rg" MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN topspace
        (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) in
  (* right convolutions with compact support have compact support *)
  let arch_rc_compact_support = prove
   (`!(l:B ring) (mu:(((B->complex)->complex)^2^2)measure_space)
       (f:((B->complex)->complex)^2^2->complex)
       (g:((B->complex)->complex)^2^2->complex)
       (c1:((B->complex)->complex)^2^2->bool)
       (c2:((B->complex)->complex)^2^2->bool).
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)) mu /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) c1 /\
       (!a. a IN topspace(general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) /\ ~(a IN c1) ==> f a = Cx(&0)) /\
       compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) c2 /\
       (!a. a IN topspace(general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) /\ ~(a IN c2) ==> g a = Cx(&0))
       ==> ?c. compact_in (general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l)) c /\
               !x. x IN topspace(general_linear_topology (infinite_adele_ring
                   l) (infinite_adele_topology l)) /\ ~(x IN c)
                   ==> right_convolution
                       (general_linear_group(infinite_adele_ring l)) mu f g x =
                       Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topological_group (general_linear_group(infinite_adele_ring
        (l:B ring)):(((B->complex)->complex)^2^2)group)
        (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              ASSUME_TAC THENL
     [MP_TAC(ASSUME `haar_measure (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (mu:(((B->complex)->complex)^2^2)measure_space)`) THEN
      REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier
        (mu:(((B->complex)->complex)^2^2)measure_space) = group_carrier
        (general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `haar_measure (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group)
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (mu:(((B->complex)->complex)^2^2)measure_space)`) THEN
      REWRITE_TAC[haar_measure; radon_measure;
          TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `IMAGE (\z:((B->complex)->complex)^2^2#
        ((B->complex)->complex)^2^2. group_mul
        (general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group) (FST z) (group_inv
        (general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group) (SND z)))
        ((c1:((B->complex)->complex)^2^2->bool) CROSS
        (c2:((B->complex)->complex)^2^2->bool))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `prod_topology
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
              (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
      ALL_TAC] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:((B->complex)->complex)^2^2) IN group_carrier
        (general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group)` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN topspace
         (general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
              THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    REWRITE_TAC[right_convolution] THEN
    MP_TAC(ISPECL [`(mu:(((B->complex)->complex)^2^2)measure_space)`;
        `\a:((B->complex)->complex)^2^2.
        (f:((B->complex)->complex)^2^2->complex)(group_mul
        (general_linear_group(infinite_adele_ring (l:B ring)):
        (((B->complex)->complex)^2^2)group) x a) *
        (g:((B->complex)->complex)^2^2->complex) a`]
      MEASURE_INTEGRAL_ZERO_ON) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[COMPLEX_VEC_0]] THEN
    X_GEN_TAC `a:((B->complex)->complex)^2^2` THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN
    ASM_CASES_TAC `(a:((B->complex)->complex)^2^2) IN c2` THENL
     [DISJ1_TAC THEN FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
        CHANGED_TAC(REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY])) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((x:((B->complex)->complex)^2^2) IN IMAGE
          (\z:((B->complex)->complex)^2^2#((B->complex)->complex)^2^2.
          group_mul (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (FST z) (group_inv
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (SND z)))
          ((c1:((B->complex)->complex)^2^2->bool) CROSS
          (c2:((B->complex)->complex)^2^2->bool)))` THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY EXISTS_TAC [`group_mul
          (general_linear_group(infinite_adele_ring (l:B ring)):
          (((B->complex)->complex)^2^2)group) (x:((B->complex)->complex)^2^2)
          a`; `a:((B->complex)->complex)^2^2`] THEN
      BETA_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
          GROUP_MUL_RID];
      DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]) in
  prove
   (`!(l:B ring) (mu:(((B->complex)->complex)^2^2)measure_space)
     (fa:((B->complex)->complex)^2^2->complex)
     (g:((B->complex)->complex)^2^2->complex)
     (c:((B->complex)->complex)^2^2->bool).
       number_field l /\
       haar_measure (general_linear_group(infinite_adele_ring l))
         (general_linear_topology (infinite_adele_ring l)
            (infinite_adele_topology l)) mu /\
       is_arch_test_factor l fa /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
                         (infinite_adele_topology l),euclidean) g /\
       compact_in (general_linear_topology (infinite_adele_ring l)
                     (infinite_adele_topology l)) c /\
       (!x. x IN topspace (general_linear_topology (infinite_adele_ring l)
                             (infinite_adele_topology l)) /\ ~(x IN c)
            ==> g x = Cx(&0))
       ==> is_arch_test_factor l
             (\x. measure_integral mu
                    (\a. fa(group_mul (general_linear_group
                                        (infinite_adele_ring l)) x a) * g a))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF]
        THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN
          `d:((((B->complex)->complex)^2^2)->complex)->bool` STRIP_ASSUME_TAC)
                       (X_CHOOSE_THEN `c1:((B->complex)->complex)^2^2->bool`
                           STRIP_ASSUME_TAC))
      STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`l:B ring`; `\(x:((B->complex)->complex)^2^2)
        (u:((B->complex)->complex)^2^2) (s:real). (lambda i j. RESTRICTION
        (complex_embeddings (l:B ring)) (\e. (x$i$j) e + Cx s * (u$i$j) e)):
        ((B->complex)->complex)^2^2`;
        `d:((((B->complex)->complex)^2^2)->complex)->bool`;
        `(mu:(((B->complex)->complex)^2^2)measure_space)`] arch_rc_family) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dd:((((B->complex)->complex)^2^2)->complex)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "one") (LABEL_TAC "famd"))) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `dd:((((B->complex)->complex)^2^2)->complex)->bool` THEN
         CONJ_TAC THENL
       [SUBGOAL_THEN `(\x:((B->complex)->complex)^2^2. measure_integral
           (mu:(((B->complex)->complex)^2^2)measure_space) (\a.
           (fa:((B->complex)->complex)^2^2->complex)(group_mul
           (general_linear_group(infinite_adele_ring (l:B ring)):
           (((B->complex)->complex)^2^2)group) x a) *
           (g:((B->complex)->complex)^2^2->complex) a)) =
                      right_convolution
                          (general_linear_group(infinite_adele_ring (l:B
                          ring)):(((B->complex)->complex)^2^2)group)
                          (mu:(((B->complex)->complex)^2^2)measure_space) fa
                          g` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; right_convolution]; ALL_TAC] THEN
        USE_THEN "one" MATCH_MP_TAC THEN EXISTS_TAC
            `c:((B->complex)->complex)^2^2->bool` THEN ASM_REWRITE_TAC[];
        USE_THEN "famd" ACCEPT_TAC];
      MP_TAC(ISPECL [`l:B ring`;
          `(mu:(((B->complex)->complex)^2^2)measure_space)`;
          `fa:((B->complex)->complex)^2^2->complex`;
          `g:((B->complex)->complex)^2^2->complex`;
          `c1:((B->complex)->complex)^2^2->bool`;
          `c:((B->complex)->complex)^2^2->bool`]
        arch_rc_compact_support) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:((B->complex)->complex)^2^2->bool`
          STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c0:((B->complex)->complex)^2^2->bool` THEN ASM_REWRITE_TAC[]
          THEN
      X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN BETA_TAC
          THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:((B->complex)->complex)^2^2`) THEN
          ASM_REWRITE_TAC[right_convolution]]);;
