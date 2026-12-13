(* ========================================================================= *)
(* The adelic L2 bound on the Lebesgue box over the rationals: for a Haar    *)
(* measure m on GL2(A_Q), a function on GL2(A_Q), square integrable on the   *)
(* centre-cut Siegel set, gives an absolutely integrable function on the     *)
(* box [0,1] x [1/2,inf) of the upper half plane.                            *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/hensel.ml";;
needs "Algebra/completion.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cusprealization.ml";;
needs "FLT/complexaux.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haargl2.ml";;
needs "FLT/adele_glhaar.ml";;
needs "FLT/realmatrices.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/adelic_height.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/adelic_strong_approx.ml";;
needs "FLT/cuspgeneral.ml";;
needs "FLT/adele_haarexist.ml";;

(* ------------------------------------------------------------------------- *)
(* Let m be a Haar measure on GL2 of the adeles of Q. Let f on GL2(A_Q)      *)
(* scale by t under the scalar t > 0 at the real place w, have its norm      *)
(* right-invariant under SO(2) at w, be right-invariant under the level one  *)
(* subgroup of a nonzero ideal L (with trivial archimedean part), and be     *)
(* Borel and square integrable on the centre-cut Siegel set; let y be in     *)
(* the level zero subgroup. With g z the Iwasawa section at the point z = x  *)
(* + i t of the upper half plane,                                            *)
(* |f(g z (1,y)) / Im z|^2 / t is absolutely integrable on the box           *)
(* 0 <= x <= 1, t >= 1/2. Its helpers are local lets: the parameter form     *)
(* (Haar measures ma, mf and nu on GL2 of the infinite and of the finite     *)
(* adeles and on SO(2) in GL2(R) as parameters, here chosen by the Haar      *)
(* existence theorems of FLT/adele_haarexist.ml) and its 72 helpers.         *)
(* ------------------------------------------------------------------------- *)

let RAT_ADELE_L2_BOX_INTEGRABLE_HAAR =
  let ARCH_GL_INCL_REAL_MATRIX = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2).
          w IN real_infinite_places k /\
          (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(c$i$j))
          ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
    ABBREV_TAC `e = infinite_place_embedding k (w:A->real)` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2;
                 adele_ring; PROD_RING; IN_CROSS; INFINITE_ADELE_RING;
                 IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
                 RING_0; RING_1] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC; COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    ASM_CASES_TAC `g:A->complex = e` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[REAL_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) = e)`
     (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(g:A->complex = e)` THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ];
      COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX]]) in
  let ARCH_GL_INCL_REAL_MUL = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2) (c':complex^2^2).
          w IN real_infinite_places k /\
          (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(c$i$j)) /\
          (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(c'$i$j))
          ==> arch_gl_incl_at k w (ring_matrix_mul complex_ring c c') =
              ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w c)
                              (arch_gl_incl_at k w c')`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k) (arch_gl_incl_at k (w:A->real) c) /\
      ring_matrix (adele_ring k) (arch_gl_incl_at k (w:A->real) c')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
    REWRITE_TAC[arch_gl_incl_at] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING;
                    COMPLEX_RING_CLAUSES;
                    PAIR_EQ; RESTRICTION_EXTENSION; ARITH_EQ] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
                 RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1;
                 RING_MATRIX_MUL_2; COMPLEX_RING_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC COMPLEX_RING) in
  let ARCH_GL_INCL_REAL_GL = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2).
          w IN real_infinite_places k /\
          (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(c$i$j)) /\
          ~(ring_matrix_det complex_ring c = Cx(&0))
          ==> arch_gl_incl_at k w c IN
              group_carrier(general_linear_group(adele_ring k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) (arch_gl_incl_at k (w:A->real) c)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; ARITH; LE_REFL] THEN
    REWRITE_TAC[arch_gl_incl_at] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
      THEN
    REWRITE_TAC[adele_ring; PROD_RING; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; RING_0; RING_1;
             RING_UNIT_1] THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
    REWRITE_TAC[ring_sub; PROD_RING; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[RING_NEG_0; RING_ADD_RZERO; RING_1; RING_UNIT_1] THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
    SUBGOAL_THEN
     `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 =
      ring_matrix_det complex_ring c` ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; complex_sub];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (i,j) -> MP_TAC(SPECL [i;j] th))
       [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`]) THEN
    REWRITE_TAC[ARITH; LE_REFL] THEN
    SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH; adele_ring;
             PROD_RING; IN_CROSS] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG];
     X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
     ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[GSYM complex_sub] THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
      [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_NEG; GSYM CNJ_ADD] THEN
       DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
       REWRITE_TAC[CNJ_CNJ; CNJ_CX; GSYM complex_sub] THEN ASM_REWRITE_TAC[];
       REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
       REAL_ARITH_TAC]]]) in
  let FIN_ARCH_COMMUTE_GEN = prove
   (`!(k:A ring) (w:A->real)
      (x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
      (C:complex^2^2).
       number_field k /\ w IN real_infinite_places k /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> x$i$j IN ring_carrier(finite_adele_ring(ring_of_integers k)))
                  /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(C$i$j))
       ==> ring_matrix_mul (adele_ring k)
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          x$i$j)
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            (arch_gl_incl_at k w C) =
           ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w C)
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          x$i$j)
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) (arch_gl_incl_at k (w:A->real) C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     (x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                         $i$j)
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      REPEAT STRIP_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$1$1 IN
        ring_carrier(finite_adele_ring(ring_of_integers k)) /\
      x$1$2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
      x$2$1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
      x$2$2 IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
    REWRITE_TAC[arch_gl_incl_at] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ; FST; SND;
                ARITH_EQ] THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; RING_MUL_LID;
                 RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_0; RING_1; COMPLEX_MUL_LID;
                 COMPLEX_MUL_RID; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                 COMPLEX_ADD_RID; COMPLEX_ADD_LID]) in
  let HAS_REAL_INTEGRAL_T_WINDOW = prove
   (`!y. &0 < y
         ==> ((\t. t) has_real_integral (&3 / (&4 * y)))
             {t | &0 < t /\ &1 / &2 <= t pow 2 * y /\ t pow 2 * y <= &2}`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `a = sqrt(&1 / (&2 * y))` THEN
    ABBREV_TAC `b = sqrt(&2 / y)` THEN
    SUBGOAL_THEN `&0 < a /\ a pow 2 = &1 / (&2 * y)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LE_INV_EQ; REAL_LT_MUL; REAL_LT_IMP_LE;
                   REAL_OF_NUM_LT; ARITH; REAL_LE_MUL; REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < b /\ b pow 2 = &2 / y` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_OF_NUM_LT;
                   ARITH; REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:real. (&1 / &2 <= s * y <=> a pow 2 <= s) /\
               (s * y <= &2 <=> s <= b pow 2)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_LT_MUL;
                   REAL_OF_NUM_LT; ARITH] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{t | &0 < t /\ &1 / &2 <= t pow 2 * y /\ t pow 2 * y <= &2} =
      real_interval[a,b]`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `t:real` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
      EQ_TAC THEN STRIP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
        ASM_SIMP_TAC[ARITH_EQ; REAL_LT_IMP_LE];
        REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t:real. t pow 2 / &2`; `\t:real. t`; `a:real`; `b:real`]
                  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
        ASM_SIMP_TAC[ARITH_EQ; REAL_LT_IMP_LE] THEN
        SUBGOAL_THEN `&1 / (&2 * y) = inv(&4) * (&2 / y) /\ &0 < &2 / y`
        MP_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `&0 < (y:real)` THEN CONV_TAC REAL_FIELD;
            ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]];
          REAL_ARITH_TAC];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_DIFF_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < (y:real)` THEN CONV_TAC REAL_FIELD) in
  let GENERAL_LINEAR_TOPOLOGY_CONTINUOUS_MATRIX_MAP = prove
   (`!(r:A ring) (r':B ring) (top:A topology) (top':B topology) (f:A->B).
          ring_homomorphism(r,r') f /\ continuous_map (top,top') f /\
          topspace top = ring_carrier r /\ topspace top' = ring_carrier r'
          ==> continuous_map
               (general_linear_topology r top:(A^N^N)topology,
                general_linear_topology r' top')
               (ring_matrix_map f)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `(f:A->B) o (\x:A^N^N. x$i$j)` THEN
      ASM_SIMP_TAC[o_THM; RING_MATRIX_MAP_COMPONENT] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `(f:A->B) o (\x:A^N^N. (ring_matrix_inv r x)$i$j)` THEN
      ASM_SIMP_TAC[o_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `x:A^N^N`]
          RING_MATRIX_MAP_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology`
            THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]]]) in
  let GENERAL_LINEAR_TOPOLOGY_HOMEOMORPHIC_MATRIX_MAPS = prove
   (`!(r:A ring) (r':B ring) (top:A topology) (top':B topology)
      (f:A->B) (g:B->A).
          ring_isomorphisms(r,r') (f,g) /\ homeomorphic_maps (top,top') (f,g) /\
          topspace top = ring_carrier r /\ topspace top' = ring_carrier r'
          ==> group_isomorphisms
               (general_linear_group r:(A^N^N)group,general_linear_group r')
               (ring_matrix_map f,ring_matrix_map g) /\
              homeomorphic_maps
               (general_linear_topology r top:(A^N^N)topology,
                general_linear_topology r' top')
               (ring_matrix_map f,ring_matrix_map g)`,
    let lemma = prove
     (`!(r:C ring) (f:C->D) (g:D->C) (m:C^N^N).
          ring_matrix r m /\ (!x. x IN ring_carrier r ==> g(f x) = x)
          ==> ring_matrix_map g (ring_matrix_map f m) = m`,
      REPEAT STRIP_TAC THEN
      SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[]) in
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; homeomorphic_maps] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[group_isomorphisms; GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN
        ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN NO_TAC) THEN
    MATCH_MP_TAC GENERAL_LINEAR_TOPOLOGY_CONTINUOUS_MATRIX_MAP THEN
    ASM_REWRITE_TAC[]) in
  let RAT_COMPLEX_EMBEDDINGS_SING = prove
   (`complex_embeddings rational_field =
     {RESTRICTION (ring_carrier rational_field) Cx}`,
    REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `s:real->complex` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
        REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:real` THEN
      COND_CASES_TAC THENL
       [MATCH_MP_TAC RAT_COMPLEX_EMBEDDING_CX THEN
        RULE_ASSUM_TAC(REWRITE_RULE[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
        THEN
      REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  RESTRICTION; IN_UNIV] THEN
      SIMP_TAC[RATIONAL_CLOSED; CX_NEG; CX_ADD; CX_MUL]]) in
  let RAT_INFINITE_ADELE_CARRIER = prove
   (`!z:(real->complex)->complex.
          z IN ring_carrier(infinite_adele_ring rational_field) <=>
          z = RESTRICTION (complex_embeddings rational_field)
               (\g. Cx(Re(z(RESTRICTION (ring_carrier rational_field) Cx))))`,
    GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_RING; RAT_COMPLEX_EMBEDDINGS_SING]
        THEN
    ABBREV_TAC `e = RESTRICTION (ring_carrier rational_field) Cx` THEN
    SUBGOAL_THEN `RESTRICTION (ring_carrier rational_field) (cnj o e) = e`
    ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
      MESON_TAC[CNJ_CX];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_UNIV; IN_SING;
                FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[prove(`!s (z:A->B). EXTENSIONAL s z <=> z IN EXTENSIONAL s`,
                      REWRITE_TAC[IN]); IN_EXTENSIONAL; IN_SING] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [FUN_EQ_THM] THEN
    REWRITE_TAC[RESTRICTION; IN_SING] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [X_GEN_TAC `x:real->complex` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN
      REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; IM_CNJ] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
      REWRITE_TAC[CNJ_CX] THEN MESON_TAC[]]) in
  let RAT_INFINITE_ADELE_RING_ISOMORPHISMS = prove
   (`ring_isomorphisms (real_ring,infinite_adele_ring rational_field)
      ((\r. RESTRICTION (complex_embeddings rational_field) (\g. Cx r)),
       (\z:(real->complex)->complex.
           Re(z(RESTRICTION (ring_carrier rational_field) Cx))))`,
    MP_TAC RAT_INFINITE_ADELE_CARRIER THEN
    REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING] THEN
    ABBREV_TAC `e = RESTRICTION (ring_carrier rational_field) Cx` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!h:(real->complex)->complex. RESTRICTION {e} h e = h e`
    ASSUME_TAC THENL [REWRITE_TAC[RESTRICTION; IN_SING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:(real->complex)->complex.
          z IN ring_carrier(infinite_adele_ring rational_field)
          ==> z e = Cx(Re(z e))`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_isomorphisms; ring_homomorphism; REAL_RING_CLAUSES;
                SUBSET; FORALL_IN_IMAGE; IN_UNIV; INFINITE_ADELE_RING_SUB] THEN
    REWRITE_TAC(tl(CONJUNCTS INFINITE_ADELE_RING)) THEN
    REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING] THEN
    ASM_REWRITE_TAC[RE_CX; RESTRICTION_EXTENSION; IN_SING; FORALL_UNWIND_THM2;
                    CX_NEG; CX_ADD; CX_MUL; RE_NEG; RE_ADD] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o C AP_THM `e:real->complex`)) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th])) THEN
      REWRITE_TAC[GSYM CX_MUL; RE_CX];
      MESON_TAC[]]) in
  let RAT_INFINITE_ADELE_HOMEOMORPHIC_MAPS = prove
   (`homeomorphic_maps (euclideanreal,infinite_adele_topology rational_field)
      ((\r. RESTRICTION (complex_embeddings rational_field) (\g. Cx r)),
       (\z:(real->complex)->complex.
           Re(z(RESTRICTION (ring_carrier rational_field) Cx))))`,
    MP_TAC RAT_INFINITE_ADELE_RING_ISOMORPHISMS THEN
    REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; infinite_adele_topology] THEN
    ABBREV_TAC `e = RESTRICTION (ring_carrier rational_field) Cx` THEN
    REWRITE_TAC[ring_isomorphisms; ring_homomorphism; REAL_RING_CLAUSES;
                SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `continuous_map (euclideanreal,euclidean) Cx` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `(\v:real^1. Cx(drop v)) o lift` THEN
      REWRITE_TAC[o_THM; LIFT_DROP] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      REWRITE_TAC[CONTINUOUS_MAP_LIFT] THEN
      MP_TAC(ISPECL [`\v:real^1. Cx(drop v)`; `(:real^1)`]
        CONTINUOUS_MAP_EUCLIDEAN) THEN
      REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (euclidean,euclideanreal) Re` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `\z:complex. z$1` THEN
      REWRITE_TAC[RE_DEF] THEN
      REWRITE_TAC[BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
        (ISPEC `euclidean:(complex)topology` CONTINUOUS_MAP_ID))];
      ALL_TAC] THEN
    REWRITE_TAC[homeomorphic_maps; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL;
                IN_UNIV; IN_INTER] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; CONTINUOUS_MAP_COMPONENTWISE;
                  SUBSET; FORALL_IN_IMAGE; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                  RESTRICTION_IN_EXTENSIONAL; IN_SING] THEN
      ASM_SIMP_TAC[FORALL_UNWIND_THM2; RESTRICTION; IN_SING; ETA_AX];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `Re o (\z:(real->complex)->complex. z e)` THEN
      REWRITE_TAC[o_THM] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(complex)topology` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\g:real->complex. euclidean:(complex)topology`;
                     `{e:real->complex}`; `e:real->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[IN_SING]]) in
  let RAT_ARCH_GL_HAAR_PUSHFORWARD_REAL = prove
   (`!ma:(((real->complex)->complex)^N^N) measure_space.
          haar_measure (general_linear_group (infinite_adele_ring
              rational_field))
           (general_linear_topology (infinite_adele_ring rational_field)
             (infinite_adele_topology rational_field)) ma
          ==> haar_measure (general_linear_group real_ring)
               (general_linear_topology real_ring euclideanreal)
               (pushforward_measure
                 (ring_matrix_map
                   (\z:(real->complex)->complex.
                      Re(z(RESTRICTION (ring_carrier rational_field) Cx))))
                 (group_carrier(general_linear_group real_ring)) ma)`,
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    EXISTS_TAC `general_linear_group (infinite_adele_ring rational_field):
                (((real->complex)->complex)^N^N)group` THEN
    EXISTS_TAC `general_linear_topology (infinite_adele_ring rational_field)
                 (infinite_adele_topology rational_field):
                (((real->complex)->complex)^N^N)topology` THEN
    ASM_REWRITE_TAC[group_isomorphism; HOMEOMORPHIC_MAP_MAPS] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring rational_field`; `real_ring`;
      `infinite_adele_topology rational_field`; `euclideanreal`;
      `\z:(real->complex)->complex.
          Re(z(RESTRICTION (ring_carrier rational_field) Cx))`;
      `\r. RESTRICTION (complex_embeddings rational_field) (\g:real->complex. Cx
          r)`]
     (INST_TYPE [`:N`,`:N`] GENERAL_LINEAR_TOPOLOGY_HOMEOMORPHIC_MATRIX_MAPS))
         THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `topspace(infinite_adele_topology rational_field) =
        ring_carrier(infinite_adele_ring rational_field)`
      SUBST1_TAC THENL
       [REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                    TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_EUCLIDEAN; o_DEF] THEN
        REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
      ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM; HOMEOMORPHIC_MAPS_SYM] THEN
      REWRITE_TAC[RAT_INFINITE_ADELE_RING_ISOMORPHISMS;
                  RAT_INFINITE_ADELE_HOMEOMORPHIC_MAPS];
      STRIP_TAC THEN CONJ_TAC THEN
      EXISTS_TAC `ring_matrix_map
        (\r. RESTRICTION (complex_embeddings rational_field)
               (\g:real->complex. Cx
                   r)):real^N^N->((real->complex)->complex)^N^N` THEN
      ASM_REWRITE_TAC[]]) in
  let GL2_REAL_IWASAWA_PUSHFORWARD_CARRIER = prove
   (`!nu:(real^2^2)measure_space.
          measure_carrier nu SUBSET group_carrier(general_linear_group
              real_ring)
          ==> measure_carrier
               (pushforward_measure
                 (\q:real^3#real^2^2.
                    (vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                            vector[&0; FST q$3]]:real^2^2) ** SND q)
                 (group_carrier(general_linear_group real_ring))
                 (prod_measure
                   (density_measure
                     (restrict_measure lebesgue_measure
                       {x:real^3 | &0 < x$2 /\ &0 < x$3})
                     (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                   nu)) =
              group_carrier(general_linear_group real_ring)`,
    let rm = prove
     (`(!m:real^N^M. ring_matrix real_ring m) /\
       (!m:real^N^N. ring_matrix_det real_ring m = det m) /\
       (!x. ring_unit real_ring x <=> ~(x = &0))`,
      REWRITE_TAC[ring_matrix; ring_matrix_det;
                  ring_det; det; ring_sign; sign; REAL_RING_SUM;
                  REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV]) in
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
        measure_sets lebesgue_measure`
    ASSUME_TAC THENL
     [
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
          x}`] THEN
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^3)measure_space`; `{x:real^3 | &0 <
        x$2 /\ &0 < x$3}:real^3->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3))) continuous_on {x:real^3 |
         &0 < x$2 /\ &0 < x$3}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3)) =
        (\x. inv(x$2 pow 2) % (lift o inv o (\x:real^3. x$3)) x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `lift o (\x:real^3. inv(x$2 pow 2)) =
          lift o inv o (\x:real^3. x$2 pow 2)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_POW_EQ_0; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`restrict_measure lebesgue_measure ({x:real^3 | &0 < x$2 /\ &0 <
         x$3}:real^3->bool)`;
      `\x:real^3. inv(x$2 pow 2) * inv(x$3)`] DENSITY_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
        REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
        SUBGOAL_THEN
         `lift o (\x:real^3. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then
             inv(x$2 pow 2) * inv(x$3)
                             else &0) =
          (\x. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then (lift o
              (\x:real^3. inv(x$2 pow 2) * inv(x$3))) x
               else vec 0)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
          REWRITE_TAC[LIFT_NUM];
          ALL_TAC] THEN
        REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
            THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
            measure_sets lebesgue_measure` THEN
        REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE]];
      STRIP_TAC] THEN
    MATCH_MP_TAC(prove
     (`!(f:A->B) u (m:A measure_space).
          (!x. x IN measure_carrier m ==> f x IN u)
          ==> measure_carrier(pushforward_measure f u m) = u`,
      SMT_TAC[PUSHFORWARD_MEASURE])) THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:real^3`; `k:real^2^2`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `k IN group_carrier(general_linear_group
        real_ring:(real^2^2)group)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; rm] THEN
    REWRITE_TAC[DET_MUL] THEN REWRITE_TAC[DET_2; VECTOR_2] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_MUL_RZERO; REAL_SUB_RZERO; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]) in
  let RAT_ARCH_GL_GROUP_ISOMORPHISMS = prove
   (`group_isomorphisms
       (general_linear_group (infinite_adele_ring rational_field):
          (((real->complex)->complex)^N^N)group,
        general_linear_group real_ring:(real^N^N)group)
       (ring_matrix_map
         (\z:(real->complex)->complex.
            Re(z(RESTRICTION (ring_carrier rational_field) Cx))),
        ring_matrix_map
         (\r. RESTRICTION (complex_embeddings rational_field)
                (\g:real->complex. Cx r)))`,
    MP_TAC(ISPECL
       [`infinite_adele_ring rational_field`; `real_ring`;
        `infinite_adele_topology rational_field`; `euclideanreal`;
        `\z:(real->complex)->complex.
            Re(z(RESTRICTION (ring_carrier rational_field) Cx))`;
        `\r. RESTRICTION (complex_embeddings rational_field)
               (\g:real->complex. Cx r)`]
       (INST_TYPE [`:N`,`:N`] GENERAL_LINEAR_TOPOLOGY_HOMEOMORPHIC_MATRIX_MAPS))
           THEN
      ANTS_TAC THENL
       [SUBGOAL_THEN
         `topspace(infinite_adele_topology rational_field) =
          ring_carrier(infinite_adele_ring rational_field)`
        SUBST1_TAC THENL
         [REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                      TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_EUCLIDEAN; o_DEF] THEN
          REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
        ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM; HOMEOMORPHIC_MAPS_SYM] THEN
        REWRITE_TAC[RAT_INFINITE_ADELE_RING_ISOMORPHISMS;
                    RAT_INFINITE_ADELE_HOMEOMORPHIC_MAPS];
        SIMP_TAC[]]) in
  let RAT_ARCH_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA = prove
   (`!(ma:(((real->complex)->complex)^2^2) measure_space)
      (nu:(real^2^2)measure_space).
          haar_measure (general_linear_group (infinite_adele_ring
              rational_field))
           (general_linear_topology (infinite_adele_ring rational_field)
             (infinite_adele_topology rational_field)) ma /\
          haar_measure
           (subgroup_generated (general_linear_group real_ring)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2})
           (subtopology (general_linear_topology real_ring euclideanreal)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}) nu
          ==> ?c. &0 < c /\
                  !H:real^2^2->real.
                    borel_measurable_map
                     (general_linear_topology real_ring euclideanreal,euclidean)
                     (lift o H) /\
                    (!g. g IN group_carrier(general_linear_group real_ring)
                         ==> &0 <= H g)
                    ==> (measure_real_integrable ma
                          (H o ring_matrix_map
                            (\z:(real->complex)->complex.
                              Re(z(RESTRICTION (ring_carrier rational_field)
                                  Cx))))
                         <=>
                         measure_real_integrable
                          (pushforward_measure
                            (\q:real^3#real^2^2.
                              (vector[vector[FST q$3 * FST q$2; FST q$3 * FST
                                  q$1];
                              vector[&0; FST q$3]]:real^2^2) ** SND q)
                            (group_carrier(general_linear_group real_ring))
                            (prod_measure
                              (density_measure
                              (restrict_measure lebesgue_measure
                              {x:real^3 | &0 < x$2 /\ &0 < x$3})
                              (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                              nu)) H) /\
                        measure_real_integral ma
                          (H o ring_matrix_map
                            (\z:(real->complex)->complex.
                              Re(z(RESTRICTION (ring_carrier rational_field)
                                  Cx)))) =
                        c * measure_real_integral
                             (pushforward_measure
                              (\q:real^3#real^2^2.
                              (vector[vector[FST q$3 * FST q$2; FST q$3 * FST
                                  q$1];
                              vector[&0; FST q$3]]:real^2^2) ** SND q)
                              (group_carrier(general_linear_group real_ring))
                              (prod_measure
                              (density_measure
                              (restrict_measure lebesgue_measure
                              {x:real^3 | &0 < x$2 /\ &0 < x$3})
                              (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                              nu)) H`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
      (INST_TYPE [`:2`,`:N`] RAT_ARCH_GL_HAAR_PUSHFORWARD_REAL)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `nu:(real^2^2)measure_space` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (CONV_RULE(TOP_DEPTH_CONV let_CONV)
        EXISTS_HAAR_MEASURE_GL2_REAL_EQ_SCALE_IWASAWA))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `H:real^2^2->real` THEN STRIP_TAC THEN
    MP_TAC(INST_TYPE [`:2`,`:N`] RAT_ARCH_GL_GROUP_ISOMORPHISMS) THEN
    REWRITE_TAC[GROUP_ISOMORPHISMS; group_homomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier ma =
      group_carrier(general_linear_group (infinite_adele_ring rational_field):
                      (((real->complex)->complex)^2^2)group)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `haar_measure (general_linear_group (infinite_adele_ring rational_field))
         (general_linear_topology (infinite_adele_ring rational_field)
           (infinite_adele_topology rational_field))
         (ma:(((real->complex)->complex)^2^2) measure_space)` THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_matrix_map
        (\z:(real->complex)->complex.
           Re(z(RESTRICTION (ring_carrier rational_field) Cx))):
        ((real->complex)->complex)^2^2->real^2^2`;
      `group_carrier(general_linear_group real_ring):real^2^2->bool`;
      `ma:(((real->complex)->complex)^2^2) measure_space`;
      `H:real^2^2->real`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE THEN
    EXISTS_TAC `general_linear_topology real_ring euclideanreal:
                (real^2^2)topology` THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN REPEAT CONJ_TAC THENL
     [
      MATCH_MP_TAC GL2_REAL_IWASAWA_PUSHFORWARD_CARRIER THEN
      UNDISCH_TAC
       `haar_measure
         (subgroup_generated (general_linear_group real_ring)
           {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                         abs(det k) = &1 /\
                         !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2})
         (subtopology (general_linear_topology real_ring euclideanreal)
           {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                         abs(det k) = &1 /\
                         !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}) nu` THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_SUBTOPOLOGY;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      STRIP_TAC THEN SET_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure] o
        check (fun th -> rator(concl th) =
          `haar_measure (general_linear_group real_ring)
            (general_linear_topology real_ring euclideanreal):
            (real^2^2)measure_space->bool`)) THEN
      SIMP_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      X_GEN_TAC `s:real^2^2->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real^2^2->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure] o
        check (fun th -> rator(concl th) =
          `haar_measure (general_linear_group real_ring)
            (general_linear_topology real_ring euclideanreal):
            (real^2^2)measure_space->bool`)) THEN
      REWRITE_TAC[radon_measure] THEN ASM_SMT_TAC[]]) in
  let GL2_REAL_IWASAWA_MAP_INTO = prove
   (`!nu:(real^2^2)measure_space.
          measure_carrier nu SUBSET group_carrier(general_linear_group
              real_ring)
          ==> !q. q IN measure_carrier
                        (prod_measure
                          (density_measure
                            (restrict_measure lebesgue_measure
                              {x:real^3 | &0 < x$2 /\ &0 < x$3})
                            (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                          nu)
                  ==> (vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                              vector[&0; FST q$3]]:real^2^2) ** SND q IN
                      group_carrier(general_linear_group real_ring)`,
    let rm = prove
     (`(!m:real^N^M. ring_matrix real_ring m) /\
       (!m:real^N^N. ring_matrix_det real_ring m = det m) /\
       (!x. ring_unit real_ring x <=> ~(x = &0))`,
      REWRITE_TAC[ring_matrix; ring_matrix_det;
                  ring_det; det; ring_sign; sign; REAL_RING_SUM;
                  REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV]) in
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
        measure_sets lebesgue_measure`
    ASSUME_TAC THENL
     [
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
          x}`] THEN
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^3)measure_space`; `{x:real^3 | &0 <
        x$2 /\ &0 < x$3}:real^3->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3))) continuous_on {x:real^3 |
         &0 < x$2 /\ &0 < x$3}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3)) =
        (\x. inv(x$2 pow 2) % (lift o inv o (\x:real^3. x$3)) x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `lift o (\x:real^3. inv(x$2 pow 2)) =
          lift o inv o (\x:real^3. x$2 pow 2)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_POW_EQ_0; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`restrict_measure lebesgue_measure ({x:real^3 | &0 < x$2 /\ &0 <
         x$3}:real^3->bool)`;
      `\x:real^3. inv(x$2 pow 2) * inv(x$3)`] DENSITY_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
        REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
        SUBGOAL_THEN
         `lift o (\x:real^3. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then
             inv(x$2 pow 2) * inv(x$3)
                             else &0) =
          (\x. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then (lift o
              (\x:real^3. inv(x$2 pow 2) * inv(x$3))) x
               else vec 0)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
          REWRITE_TAC[LIFT_NUM];
          ALL_TAC] THEN
        REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
            THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
            measure_sets lebesgue_measure` THEN
        REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE]];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:real^3`; `k:real^2^2`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `k IN group_carrier(general_linear_group
        real_ring:(real^2^2)group)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; rm] THEN
    REWRITE_TAC[DET_MUL] THEN REWRITE_TAC[DET_2; VECTOR_2] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_MUL_RZERO; REAL_SUB_RZERO; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]) in
  let GL2_REAL_IWASAWA_INTEGRAL_PUSHFORWARD = prove
   (`!(nu:(real^2^2)measure_space) (H:real^2^2->real).
          measure_carrier nu SUBSET group_carrier(general_linear_group
              real_ring)
          ==> (measure_real_integrable
                (pushforward_measure
                  (\q:real^3#real^2^2.
                     (vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                             vector[&0; FST q$3]]:real^2^2) ** SND q)
                  (group_carrier(general_linear_group real_ring))
                  (prod_measure
                    (density_measure
                      (restrict_measure lebesgue_measure
                        {x:real^3 | &0 < x$2 /\ &0 < x$3})
                      (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                    nu)) H <=>
               measure_real_integrable
                (prod_measure
                  (density_measure
                    (restrict_measure lebesgue_measure
                      {x:real^3 | &0 < x$2 /\ &0 < x$3})
                    (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                  nu)
                (\q. H((vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                              vector[&0; FST q$3]]:real^2^2) ** SND q))) /\
              measure_real_integral
                (pushforward_measure
                  (\q:real^3#real^2^2.
                     (vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                             vector[&0; FST q$3]]:real^2^2) ** SND q)
                  (group_carrier(general_linear_group real_ring))
                  (prod_measure
                    (density_measure
                      (restrict_measure lebesgue_measure
                        {x:real^3 | &0 < x$2 /\ &0 < x$3})
                      (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                    nu)) H =
              measure_real_integral
                (prod_measure
                  (density_measure
                    (restrict_measure lebesgue_measure
                      {x:real^3 | &0 < x$2 /\ &0 < x$3})
                    (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                  nu)
                (\q. H((vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                              vector[&0; FST q$3]]:real^2^2) ** SND q))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\q:real^3#real^2^2.
         (vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                 vector[&0; FST q$3]]:real^2^2) ** SND q`;
      `group_carrier(general_linear_group real_ring):real^2^2->bool`;
      `prod_measure
        (density_measure
          (restrict_measure lebesgue_measure
            {x:real^3 | &0 < x$2 /\ &0 < x$3})
          (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
        (nu:(real^2^2)measure_space)`;
      `H:real^2^2->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `nu:(real^2^2)measure_space` GL2_REAL_IWASAWA_MAP_INTO) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN MESON_TAC[];
      REWRITE_TAC[o_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN SIMP_TAC[]])
          in
  let GL2_REAL_ROW_ISOMETRY_HAAR_FINITE_POS = prove
   (`!nu:(real^2^2)measure_space.
          haar_measure
           (subgroup_generated (general_linear_group real_ring)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2})
           (subtopology (general_linear_topology real_ring euclideanreal)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}) nu
          ==> measure_carrier nu IN measure_finite nu /\
              &0 < measure_value nu (measure_carrier nu)`,
    let rm = prove
     (`(!m:real^N^M. ring_matrix real_ring m) /\
       (!(m1:real^N^M) (m2:real^P^N). ring_matrix_mul real_ring m1 m2 = m1 **
           m2)
         /\
       (!m:real^N^N. ring_matrix_det real_ring m = det m) /\
       (!x. ring_unit real_ring x <=> ~(x = &0))`,
      REWRITE_TAC[ring_matrix; ring_matrix_mul; matrix_mul; ring_matrix_det;
                  ring_det; det; ring_sign; sign; REAL_RING_SUM;
                  REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV]) in
    let orth = prove
     (`!k:real^2^2.
         (!x y. (x * k$1$1 + y * k$2$1) pow 2 + (x * k$1$2 + y * k$2$2) pow 2 =
                x pow 2 + y pow 2) <=> orthogonal_matrix k`,
      GEN_TAC THEN REWRITE_TAC[ORTHOGONAL_MATRIX_ALT] THEN
      SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
               FORALL_2; SUM_2] THEN
      CONV_TAC NUM_REDUCE_CONV THEN EQ_TAC THENL
       [DISCH_TAC THEN
        FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`&1:real`; `&0:real`] th) THEN
          MP_TAC(SPECL [`&0:real`; `&1:real`] th) THEN MP_TAC(SPECL [`&1:real`;
            `&1:real`] th)) THEN
        CONV_TAC REAL_RING;
        STRIP_TAC THEN REPEAT GEN_TAC THEN
        POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
        CONV_TAC REAL_RING]) in
    let kk = prove
     (`(!k:real^2^2. k IN group_carrier(general_linear_group real_ring) <=>
                     ~(det k = &0)) /\
       {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                     abs(det k) = &1 /\
                     !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                           (x * k$1$2 + y * k$2$2) pow 2 = x pow 2 + y pow 2} =
       {k | orthogonal_matrix k} /\
       {k:real^2^2 | orthogonal_matrix k} subgroup_of general_linear_group
         real_ring /\
       group_carrier(subgroup_generated (general_linear_group real_ring)
                      {k:real^2^2 | orthogonal_matrix k}) = {k |
                          orthogonal_matrix
                        k} /\
       (!k:real^2^2. orthogonal_matrix k
                     ==> ring_matrix_inv real_ring k = transp k)`,
      SUBGOAL_THEN `!k:real^2^2. k IN group_carrier(general_linear_group
        real_ring) <=>
                              ~(det k = &0)` ASSUME_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; rm]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_1 real_ring = mat 1:real^2^2` ASSUME_TAC THENL
       [REWRITE_TAC[ring_matrix_1; mat; REAL_RING_CLAUSES]; ALL_TAC] THEN
      SUBGOAL_THEN `!k:real^2^2. orthogonal_matrix k ==> ~(det k = &0)`
          ASSUME_TAC
        THENL
       [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
        REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!k:real^2^2. orthogonal_matrix k
                     ==> group_inv (general_linear_group real_ring) k = transp
                         k`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_RINV_EQ; ORTHOGONAL_MATRIX_TRANSP] THEN
        ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; rm] THEN
        ASM_MESON_TAC[ORTHOGONAL_MATRIX]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ a /\ b /\ (b ==> c) /\ d
                         ==> p /\ a /\ b /\ c /\ d`) THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; orth] THEN ASM_REWRITE_TAC[]
          THEN
        X_GEN_TAC `k:real^2^2` THEN ASM_CASES_TAC
            `orthogonal_matrix(k:real^2^2)`
          THEN
        ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
            REAL_ARITH_TAC;
        ASM_SIMP_TAC[subgroup_of; SUBSET; IN_ELIM_THM; ORTHOGONAL_MATRIX_TRANSP]
          THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; rm] THEN
        ASM_SIMP_TAC[ORTHOGONAL_MATRIX_ID; ORTHOGONAL_MATRIX_MUL];
        SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
          THEN ASM_SIMP_TAC[]]) in
    let comp4 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                       (ISPEC `euclidean:(real^4)topology` CONTINUOUS_MAP_ID))
                           in
    let cmap = prove
     (`!s:real^4->bool.
          (!x. x IN s
               ==> orthogonal_matrix
                    (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2))
          ==> continuous_map (subtopology euclidean s,
                              general_linear_topology real_ring euclideanreal)
                (\x:real^4. vector[vector[x$1; x$2]; vector[x$3;
                    x$4]]:real^2^2)`,
      GEN_TAC THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY o snd) THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; IN_INTER; IN_UNIV]
        THEN
      CONJ_TAC THENL
       [REWRITE_TAC[CONJUNCT1 kk] THEN X_GEN_TAC `x:real^4` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real^4`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
        EXISTS_TAC `\x:real^4. (transp(vector[vector[x$1; x$2];
                              vector[x$3; x$4]]:real^2^2))$i$j`
        THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[kk; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; IN_INTER;
                       IN_UNIV];
          ALL_TAC]] THEN
      (SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[TRANSP_COMPONENT; VECTOR_2] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN REWRITE_TAC[comp4]) in
    let kc = prove
     (`compact_in (general_linear_topology real_ring euclideanreal)
                  {k:real^2^2 | orthogonal_matrix k}`,
      let ctac = REPEAT(FIRST
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
        REWRITE_TAC[comp4] THEN NO_TAC]) in
      let ltac = MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
                 EXISTS_TAC `euclideanreal` THEN
                 REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_SING] THEN ctac in
      SUBGOAL_THEN
       `{k:real^2^2 | orthogonal_matrix k} =
        IMAGE (\x:real^4. vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
         ({x:real^4 | x IN topspace euclidean /\ x$1 pow 2 + x$2 pow 2 IN {&1}}
           INTER
          {x:real^4 | x IN topspace euclidean /\ x$3 pow 2 + x$4 pow 2 IN {&1}}
            INTER
          {x:real^4 | x IN topspace euclidean /\ x$1 * x$3 + x$2 * x$4 IN
              {&0}})`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INTER;
         TOPSPACE_EUCLIDEAN;
                    IN_UNIV; IN_SING; ORTHOGONAL_MATRIX_ALT] THEN
        X_GEN_TAC `k:real^2^2` THEN EQ_TAC THENL
         [DISCH_TAC THEN
          EXISTS_TAC `vector[(k:real^2^2)$1$1; k$1$2; k$2$1; k$2$2]:real^4` THEN
          POP_ASSUM MP_TAC THEN
          SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
                   FORALL_2; SUM_2; VECTOR_2; VECTOR_4] THEN
          CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING;
          DISCH_THEN(X_CHOOSE_THEN `x:real^4` (CONJUNCTS_THEN2 SUBST1_TAC
              MP_TAC))
            THEN
          SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
                   FORALL_2; SUM_2; VECTOR_2] THEN
          CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING];
        ALL_TAC] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC
       `subtopology euclidean
         ({x:real^4 | x IN topspace euclidean /\ x$1 pow 2 + x$2 pow 2 IN {&1}}
           INTER
          {x:real^4 | x IN topspace euclidean /\ x$3 pow 2 + x$4 pow 2 IN {&1}}
            INTER
          {x:real^4 | x IN topspace euclidean /\ x$1 * x$3 + x$2 * x$4 IN
              {&0}})`
      THEN CONJ_TAC THENL
       [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEAN]
          THEN
        REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED; CLOSED_IN] THEN CONJ_TAC THENL
         [REWRITE_TAC[BOUNDED_POS; IN_INTER; IN_ELIM_THM; IN_SING] THEN
          EXISTS_TAC `&2:real` THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
          X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
          REWRITE_TAC[NORM_LE_SQUARE; DOT_4] THEN ASM_REAL_ARITH_TAC;
          REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THEN ltac];
        MATCH_MP_TAC cmap THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_SING; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    ORTHOGONAL_MATRIX_ALT] THEN
        X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
        SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
                 FORALL_2; SUM_2; VECTOR_2] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_RING]) in
    GEN_TAC THEN REWRITE_TAC[CONJUNCT1(CONJUNCT2 kk)] THEN
    REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (nu:(real^2^2)measure_space) = {k | orthogonal_matrix k}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
         THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 kk))) THEN
      REWRITE_TAC[subgroup_of] THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; kc];
      DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!x:real. &0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
      REWRITE_TAC[MEASURE_VALUE_POS] THEN
      UNDISCH_TAC
       `~measure_null (nu:(real^2^2)measure_space)
          (group_carrier(subgroup_generated (general_linear_group real_ring)
                          {k:real^2^2 | orthogonal_matrix k}))` THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 kk)))] THEN
      ASM_REWRITE_TAC[measure_null] THEN DISCH_THEN ACCEPT_TAC]) in
  let IWASAWA_DENSITY_REAL_INTEGRAL_LEBESGUE = prove
   (`!p:real^3->real.
          measure_measurable
           (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3})
           (lift o p) /\
          (!x:real^3. &0 < x$2 /\ &0 < x$3 ==> &0 <= p x)
          ==> (measure_real_integrable
                (density_measure
               (restrict_measure lebesgue_measure
                 {x:real^3 | &0 < x$2 /\ &0 < x$3})
               (\x:real^3. inv(x$2 pow 2) * inv(x$3))) p <=>
               (lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then p x * inv(x$2 pow 2) * inv(x$3)
                              else &0)) absolutely_integrable_on (:real^3)) /\
              (measure_real_integrable
                (density_measure
               (restrict_measure lebesgue_measure
                 {x:real^3 | &0 < x$2 /\ &0 < x$3})
               (\x:real^3. inv(x$2 pow 2) * inv(x$3))) p
               ==> measure_real_integral
                    (density_measure
               (restrict_measure lebesgue_measure
                 {x:real^3 | &0 < x$2 /\ &0 < x$3})
               (\x:real^3. inv(x$2 pow 2) * inv(x$3))) p =
                   drop(integral (:real^3)
                         (lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then p x * inv(x$2 pow 2) * inv(x$3)
                              else &0))))`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
        measure_sets lebesgue_measure`
    ASSUME_TAC THENL
     [
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
          x}`] THEN
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^3)measure_space`; `{x:real^3 | &0 <
        x$2 /\ &0 < x$3}:real^3->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3))) continuous_on {x:real^3 |
         &0 < x$2 /\ &0 < x$3}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3)) =
        (\x. inv(x$2 pow 2) % (lift o inv o (\x:real^3. x$3)) x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `lift o (\x:real^3. inv(x$2 pow 2)) =
          lift o inv o (\x:real^3. x$2 pow 2)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_POW_EQ_0; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`restrict_measure lebesgue_measure
        ({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool)`;
      `\x:real^3. inv(x$2 pow 2) * inv(x$3)`; `p:real^3->real`]
     MEASURE_REAL_INTEGRAL_DENSITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
      [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
        REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
        SUBGOAL_THEN
         `lift o (\x:real^3. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then
             inv(x$2 pow 2) * inv(x$3)
                             else &0) =
          (\x. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then (lift o
              (\x:real^3. inv(x$2 pow 2) * inv(x$3))) x
               else vec 0)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
          REWRITE_TAC[LIFT_NUM];
          ALL_TAC] THEN
        REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
            THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
            measure_sets lebesgue_measure` THEN
        REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    SIMP_TAC[MEASURE_REAL_INTEGRAL_LEBESGUE; MEASURE_REAL_INTEGRABLE_LEBESGUE;
             IN_ELIM_THM]) in
  let IWASAWA_DENSITY_MEASURABLE_RESTRICT = prove
   (`!p:real^3->real.
          measure_measurable
           (density_measure
                   (restrict_measure lebesgue_measure
                     {x:real^3 | &0 < x$2 /\ &0 < x$3})
                   (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
           (lift o p)
          ==> measure_measurable
               (restrict_measure lebesgue_measure
                 {x:real^3 | &0 < x$2 /\ &0 < x$3})
               (lift o p)`,
    GEN_TAC THEN
    SUBGOAL_THEN `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
        measure_sets lebesgue_measure`
    ASSUME_TAC THENL
     [
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
          x}`] THEN
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^3)measure_space`; `{x:real^3 | &0 <
        x$2 /\ &0 < x$3}:real^3->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3))) continuous_on {x:real^3 |
         &0 < x$2 /\ &0 < x$3}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3)) =
        (\x. inv(x$2 pow 2) % (lift o inv o (\x:real^3. x$3)) x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `lift o (\x:real^3. inv(x$2 pow 2)) =
          lift o inv o (\x:real^3. x$2 pow 2)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_POW_EQ_0; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`restrict_measure lebesgue_measure ({x:real^3 | &0 < x$2 /\ &0 <
         x$3}:real^3->bool)`;
      `\x:real^3. inv(x$2 pow 2) * inv(x$3)`] DENSITY_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
        REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
        SUBGOAL_THEN
         `lift o (\x:real^3. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then
             inv(x$2 pow 2) * inv(x$3)
                             else &0) =
          (\x. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then (lift o
              (\x:real^3. inv(x$2 pow 2) * inv(x$3))) x
               else vec 0)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
          REWRITE_TAC[LIFT_NUM];
          ALL_TAC] THEN
        REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
            THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
            measure_sets lebesgue_measure` THEN
        REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE]];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[measure_measurable; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `u:real^1->bool` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `!x y (t:(real^3->bool)->bool) s.
        x INTER y = x
        ==> (x SUBSET s /\ x INTER y IN t /\ x INTER y SUBSET s
             ==> x IN t /\ x SUBSET s)`) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV_EQ; REAL_POW_LT]) in
  let ADELE_GL_HAAR_INTEGRAL_EQ_SCALE_PROD_MEASURABLE = prove
   (`!(k:A ring)
      (m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) measure_space)
      (ma:(((A->complex)->complex)^N^N) measure_space)
      (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) measure_space).
       number_field k /\
       haar_measure (general_linear_group (adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m /\
       haar_measure (general_linear_group (infinite_adele_ring k))
        (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)) ma /\
       haar_measure
        (general_linear_group (finite_adele_ring (ring_of_integers k)))
        (general_linear_topology (finite_adele_ring (ring_of_integers k))
          (finite_adele_topology (ring_of_integers k))) mf
       ==> ?c. &0 < c /\
               !u:((((A->complex)->complex)^N^N)#(((A->bool)->(num->A->bool)
                   #(num->A->bool)->bool)^N^N))->real.
                 measure_measurable
                  (pushforward_measure (\g. ring_matrix_map FST
                      g,ring_matrix_map SND g)
                    (group_carrier
                      (prod_group
                        (general_linear_group (infinite_adele_ring k))
                        (general_linear_group
                          (finite_adele_ring (ring_of_integers k))))) m)
                  (lift o u) /\
                 measure_measurable (prod_measure ma mf) (lift o u)
                 ==> (measure_real_integrable m (u o (\g. ring_matrix_map FST
                     g,ring_matrix_map SND g)) <=>
                      measure_real_integrable (prod_measure ma mf) u) /\
                     measure_real_integral m (u o (\g. ring_matrix_map FST
                         g,ring_matrix_map SND g)) =
                     c * measure_real_integral (prod_measure ma mf) u`,
    let lemma_scale_real = prove
     (`!(m:A measure_space) (m':A measure_space) (a:real) (g:A->real).
         &0 < a /\ measure_carrier m' = measure_carrier m /\
         (!s. s IN measure_sets m /\ s IN measure_sets m'
              ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                  measure_value m' s = a * measure_value m s) /\
         measure_measurable m (lift o g) /\ measure_measurable m' (lift o g)
         ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
             measure_real_integral m' g = a * measure_real_integral m g`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!n:A measure_space. measure_measurable n (lift o g)
          ==> measure_measurable n (lift o (\x. abs((g:A->real) x))) /\
              measure_measurable n (lift o (\x. max (g x) (&0))) /\
              measure_measurable n (lift o (\x. max (--(g x)) (&0)))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
        ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG;
            MEASURE_MEASURABLE_REAL_CONST];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_real_integrable (m':A measure_space) g <=>
        measure_real_integrable m g`
      ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`m:A measure_space`; `m':A measure_space`; `a:real`;
                       `\x:A. abs((g:A->real) x)`]
                           MEASURE_REAL_INTEGRAL_SCALED_MEASURE_NONNEG) THEN
        ASM_SIMP_TAC[REAL_ABS_POS] THEN MESON_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `measure_real_integrable (m:A measure_space) g` THENL
       [ALL_TAC; ASM_REWRITE_TAC[measure_real_integral; REAL_MUL_RZERO]] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
        MEASURE_REAL_INTEGRAL_POSNEG) THEN
      MP_TAC(ISPECL [`m':A measure_space`; `g:A->real`]
        MEASURE_REAL_INTEGRAL_POSNEG) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m':A measure_space`; `a:real`;
                     `\x:A. max ((g:A->real) x) (&0)`]
                         MEASURE_REAL_INTEGRAL_SCALED_MEASURE_NONNEG) THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m':A measure_space`; `a:real`;
                     `\x:A. max (--((g:A->real) x)) (&0)`]
                         MEASURE_REAL_INTEGRAL_SCALED_MEASURE_NONNEG) THEN
      ASM_SIMP_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
    let pcar = prove
     (`!(f:A->B) u (m:A measure_space).
          (!x. x IN measure_carrier m ==> f x IN u)
          ==> measure_carrier (pushforward_measure f u m) = u`,
      SMT_TAC[PUSHFORWARD_MEASURE]) in
    let hcar = prove
     (`!(G:A group) top (m:A measure_space).
          haar_measure G top m ==> measure_carrier m = topspace top`,
      SIMP_TAC[haar_measure; radon_measure]) in
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ADELE_GL_HAAR_PUSHFORWARD_EQ_SCALE_PROD) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
        `u:((((A->complex)->complex)^N^N)#(((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)^N^N))->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP hcar)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
    SUBGOAL_THEN
     `!x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^N^N).
          x IN measure_carrier m
          ==> (\g. ring_matrix_map FST g,ring_matrix_map SND g) x IN
              (group_carrier
                      (prod_group
                        (general_linear_group (infinite_adele_ring (k:A ring)))
                        (general_linear_group
                          (finite_adele_ring (ring_of_integers (k:A ring))))))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; CONJUNCT1 PROD_GROUP; IN_CROSS;
                      GENERAL_LINEAR_GROUP_PROD_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^N^N).
         ring_matrix_map FST g,ring_matrix_map SND g)`;
      `(group_carrier
                      (prod_group
                        (general_linear_group (infinite_adele_ring (k:A ring)))
                        (general_linear_group
                          (finite_adele_ring (ring_of_integers (k:A
                              ring)))))):((((A->complex)->complex)^N^N)#(((A->
                              bool)->(num->A->bool)#(num->A->bool)->bool)^N^N))
                              ->bool`;
      `m:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
          measure_space`;
      `u:((((A->complex)->complex)^N^N)#(((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)^N^N))->real`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC lemma_scale_real THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[pcar; PROD_MEASURE_CARRIER; CONJUNCT1 PROD_GROUP];
      ASM_SMT_TAC[]]) in
  let PROD_MEASURE_REAL_INTEGRAL_MUL_FST_SND = prove
   (`!(m1:A measure_space) (m2:B measure_space) (h:A->real) (v:B->real).
          measure_real_integrable (prod_measure m1 m2)
           (\z:A#B. h(FST z) * v(SND z)) /\
          (!z. z IN measure_carrier (prod_measure m1 m2)
               ==> &0 <= h(FST z) * v(SND z)) /\
          measure_real_integrable m2 v /\
          &0 < measure_real_integral m2 v
          ==> measure_real_integrable m1 h /\
              measure_real_integral (prod_measure m1 m2)
               (\z:A#B. h(FST z) * v(SND z)) =
              measure_real_integral m2 v * measure_real_integral m1 h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\z:A#B. (h:A->real)(FST z) * (v:B->real)(SND z)`]
      PROD_FUBINI_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. measure_real_integral (m2:B measure_space)
               (\y:B. (h:A->real) x * (v:B->real) y)) =
      (\x. measure_real_integral m2 v * h x)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable (m1:A measure_space) h` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL
       [`m1:A measure_space`;
        `\x. measure_real_integral (m2:B measure_space) (v:B->real) *
             (h:A->real) x`;
        `inv(measure_real_integral (m2:B measure_space) (v:B->real))`]
       MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; REAL_MUL_ASSOC] THEN GEN_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID] THEN
      REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> aconv (rand(concl th))
     `measure_real_integral (prod_measure (m1:A measure_space)
                              (m2:B measure_space))
        (\z:A#B. (h:A->real)(FST z) * (v:B->real)(SND z))`)) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]) in
  let ADELE_GL_HAAR_MEASURABLE_FST_SND_MUL = prove
   (`!(k:A ring)
      (m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) measure_space)
      (ma:(((A->complex)->complex)^N^N) measure_space)
      (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) measure_space)
      (p:((A->complex)->complex)^N^N->real)
      (q:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->real).
       number_field k /\
       haar_measure (general_linear_group (adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m /\
       haar_measure (general_linear_group (infinite_adele_ring k))
        (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)) ma /\
       haar_measure
        (general_linear_group (finite_adele_ring (ring_of_integers k)))
        (general_linear_topology (finite_adele_ring (ring_of_integers k))
          (finite_adele_topology (ring_of_integers k))) mf /\
       borel_measurable_map
        (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k),euclidean) (lift o p) /\
       borel_measurable_map
        (general_linear_topology (finite_adele_ring (ring_of_integers k))
          (finite_adele_topology (ring_of_integers k)),euclidean) (lift o q)
       ==> measure_measurable
            (pushforward_measure
              (\g. ring_matrix_map FST g,ring_matrix_map SND g)
              (group_carrier
                (prod_group
                  (general_linear_group (infinite_adele_ring k))
                  (general_linear_group
                    (finite_adele_ring (ring_of_integers k))))) m)
            (lift o (\z. p(FST z) * q(SND z))) /\
           measure_measurable (prod_measure ma mf)
            (lift o (\z. p(FST z) * q(SND z)))`,
    let lemma_meas_fst_snd = prove
     (`!(ma:B measure_space) (mf:C measure_space) (p:B->real) (q:C->real).
         sigma_finite_measure ma /\ sigma_finite_measure mf /\
         measure_measurable ma (lift o p) /\ measure_measurable mf (lift o q)
         ==> measure_measurable (prod_measure ma mf) (lift o (\z. p(FST z))) /\
             measure_measurable (prod_measure ma mf) (lift o (\z. q(SND z)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[measure_measurable; o_THM]) THEN
      REWRITE_TAC[measure_measurable; PROD_MEASURE_CARRIER; o_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `u:real^1->bool` THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `{z | z IN measure_carrier ma CROSS measure_carrier mf /\
               lift((p:B->real)(FST z)) IN u} =
          {x | x IN measure_carrier ma /\ lift(p x) IN u} CROSS
          measure_carrier (mf:C measure_space)`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS; FORALL_PAIR_THM] THEN
          MESON_TAC[];
          ALL_TAC];
        SUBGOAL_THEN
         `{z | z IN measure_carrier ma CROSS measure_carrier mf /\
               lift((q:C->real)(SND z)) IN u} =
          measure_carrier (ma:B measure_space) CROSS
          {y | y IN measure_carrier mf /\ lift(q y) IN u}`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS; FORALL_PAIR_THM] THEN
          MESON_TAC[];
          ALL_TAC]] THEN
      MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_SIMP_TAC[MEASURE_SETS_CARRIER]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[adele_ring; adele_topology]) THEN
    SUBGOAL_THEN
     `topspace(infinite_adele_topology (k:A ring)) =
      ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace(finite_adele_topology (ring_of_integers (k:A ring))) =
      ring_carrier(finite_adele_ring (ring_of_integers k))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_finite_measure (ma:(((A->complex)->complex)^N^N) measure_space) /\
      sigma_finite_measure
       (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
           measure_space)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] HAAR_MEASURE_SIGMA_FINITE)) THENL
       [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
        MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `radon_measure
       (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))
       (ma:(((A->complex)->complex)^N^N) measure_space) /\
      radon_measure
       (general_linear_topology (finite_adele_ring (ring_of_integers k))
         (finite_adele_topology (ring_of_integers k)))
       (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
           measure_space) /\
      radon_measure
       (general_linear_topology
         (prod_ring (infinite_adele_ring k)
           (finite_adele_ring (ring_of_integers k)))
         (prod_topology (infinite_adele_topology k)
           (finite_adele_topology (ring_of_integers k))))
       (m:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
          measure_space)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                   `finite_adele_ring (ring_of_integers (k:A ring))`;
                   `infinite_adele_topology (k:A ring)`;
                   `finite_adele_topology (ring_of_integers (k:A ring))`]
      (INST_TYPE [`:N`,`:N`] HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_measurable (ma:(((A->complex)->complex)^N^N) measure_space)
        (lift o p) /\
      measure_measurable
          (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          measure_space) (lift o q) /\
      measure_measurable
       (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^N^N) measure_space)
       (lift o (\g. p(ring_matrix_map FST g))) /\
      measure_measurable m (lift o (\g. q(ring_matrix_map SND g)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
      [MP_TAC(ISPECL
        [`general_linear_topology (infinite_adele_ring (k:A ring))
            (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology`;
         `general_linear_topology (infinite_adele_ring (k:A ring))
            (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology`;
         `ma:(((A->complex)->complex)^N^N) measure_space`;
         `\x:((A->complex)->complex)^N^N. x`;
         `lift o (p:((A->complex)->complex)^N^N->real)`]
        MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
       ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN REWRITE_TAC[o_DEF; ETA_AX];
       MP_TAC(ISPECL
        [`general_linear_topology (finite_adele_ring (ring_of_integers k))
            (finite_adele_topology (ring_of_integers (k:A ring)))
           :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology`;
         `general_linear_topology (finite_adele_ring (ring_of_integers k))
            (finite_adele_topology (ring_of_integers (k:A ring)))
           :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology`;
         `mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
             measure_space`;
         `\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N. x`;
         `lift o (q:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->real)
             `]
        MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
       ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN REWRITE_TAC[o_DEF; ETA_AX];
       MP_TAC(ISPECL
        [`general_linear_topology
            (prod_ring (infinite_adele_ring (k:A ring))
              (finite_adele_ring (ring_of_integers k)))
            (prod_topology (infinite_adele_topology k)
              (finite_adele_topology (ring_of_integers k)))
           :((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)topology`;
         `general_linear_topology (infinite_adele_ring (k:A ring))
            (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology`;
         `m:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
                measure_space`;
         `ring_matrix_map
             FST:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^N^N->((A->complex)->complex)^N^N`;
         `lift o (p:((A->complex)->complex)^N^N->real)`]
        MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
       ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN REWRITE_TAC[o_DEF; ETA_AX];
       MP_TAC(ISPECL
        [`general_linear_topology
            (prod_ring (infinite_adele_ring (k:A ring))
              (finite_adele_ring (ring_of_integers k)))
            (prod_topology (infinite_adele_topology k)
              (finite_adele_topology (ring_of_integers k)))
           :((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)topology`;
         `general_linear_topology (finite_adele_ring (ring_of_integers k))
            (finite_adele_topology (ring_of_integers (k:A ring)))
           :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology`;
         `m:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
                measure_space`;
         `ring_matrix_map
             SND:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^N^N->((A->bool)->(num->A->bool)#(num->A->bool)->bool)
             ^N^N`;
         `lift o (q:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->real)
             `]
        MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
       ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN REWRITE_TAC[o_DEF; ETA_AX]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL
       [`ma:(((A->complex)->complex)^N^N) measure_space`;
        `mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
            measure_space`;
        `p:((A->complex)->complex)^N^N->real`;
        `q:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->real`]
       lemma_meas_fst_snd) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP MEASURE_MEASURABLE_LIFT_O_MUL)
          THEN
      REWRITE_TAC[o_DEF]] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MEASURE_MEASURABLE_PUSHFORWARD o
      snd) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `measure_carrier
         (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
             ->bool))^N^N) measure_space) =
        group_carrier
         (general_linear_group
           (prod_ring (infinite_adele_ring (k:A ring))
             (finite_adele_ring (ring_of_integers k))))`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `radon_measure
           (general_linear_topology
             (prod_ring (infinite_adele_ring (k:A ring))
               (finite_adele_ring (ring_of_integers k)))
             (prod_topology (infinite_adele_topology k)
               (finite_adele_topology (ring_of_integers k))))
           (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
               bool)->bool))^N^N) measure_space)` THEN
        SIMP_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
        ALL_TAC] THEN
      X_GEN_TAC
          `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^N^N` THEN DISCH_TAC THEN
      REWRITE_TAC[CONJUNCT1 PROD_GROUP; IN_CROSS] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[continuous_map;
                              TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] MEASURE_MEASURABLE_LIFT_O_MUL) THEN
    ASM_REWRITE_TAC[]) in
  let HAS_INTEGRAL_T_WINDOW_LIFT = prove
   (`!b c. &0 < b
           ==> ((\y:real^1. lift(if &0 < drop y /\ &1 / &2 <= drop y pow 2 * b
               /\
                              drop y pow 2 * b <= &2
                              then drop y * c else &0))
                has_integral (lift(c * &3 / (&4 * b)))) (:real^1)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_T_WINDOW) THEN
    REWRITE_TAC[has_real_integral] THEN
    DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM HAS_INTEGRAL_RESTRICT_UNIV] o
               SPEC `c:real` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
    REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC `y:real^1` THEN
    REWRITE_TAC[IN_UNIV; IN_IMAGE_LIFT_DROP; IN_ELIM_THM; o_THM] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN
    REAL_ARITH_TAC) in
  let L2_BOX_2D_OF_T_WINDOW = prove
   (`!G:complex->complex.
       (lift o (\x:real^3.
          if &0 <= x$1 /\ x$1 <= &1 /\ &1 / &2 <= x$2 /\ &0 < x$3 /\
             &1 / &2 <= x$3 pow 2 * x$2 /\ x$3 pow 2 * x$2 <= &2
          then x$3 * norm(G(Cx(x$1) + Cx(x$2) * ii)) pow 2 else &0))
       absolutely_integrable_on (:real^3)
       ==> (\p:real^(1,1)finite_sum.
             lift(norm(G(Cx(drop(fstcart p)) + Cx(drop(sndcart p)) * ii)) pow 2
                 *
                  inv(drop(sndcart p))))
           absolutely_integrable_on
           (interval[vec 0,vec 1] PCROSS {y:real^1 | &1 / &2 <= drop y})`,
    let dim3 = prove
     (`dimindex(:((1,1)finite_sum,1)finite_sum) = 3`,
      REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
      CONV_TAC NUM_REDUCE_CONV) in
    let coords = prove
     (`!a b t:real^1.
         ((lambda i. (pastecart (pastecart a b) t:
                       real^((1,1)finite_sum,1)finite_sum)$i):real^3)$1 =
         drop a /\
         ((lambda i. (pastecart (pastecart a b) t:
                       real^((1,1)finite_sum,1)finite_sum)$i):real^3)$2 =
         drop b /\
         ((lambda i. (pastecart (pastecart a b) t:
                       real^((1,1)finite_sum,1)finite_sum)$i):real^3)$3 =
         drop t`,
      SIMP_TAC[LAMBDA_BETA; pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1;
               DIMINDEX_3; ARITH; drop]) in
    GEN_TAC THEN
    ABBREV_TAC
     `F3 = \x:real^3.
          if &0 <= x$1 /\ x$1 <= &1 /\ &1 / &2 <= x$2 /\ &0 < x$3 /\
             &1 / &2 <= x$3 pow 2 * x$2 /\ x$3 pow 2 * x$2 <= &2
          then x$3 * norm((G:complex->complex)(Cx(x$1) + Cx(x$2) * ii)) pow 2
          else &0` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`lift o (F3:real^3->real)`; `(:real^((1,1)finite_sum,1)finite_sum)`;
      `\i:num. i`]
     (INST_TYPE [`:((1,1)finite_sum,1)finite_sum`,`:M`; `:3`,`:N`]
       ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ)) THEN
    REWRITE_TAC[dim3; DIMINDEX_3; PERMUTES_ID] THEN
    SUBGOAL_THEN
     `IMAGE (\x:real^((1,1)finite_sum,1)finite_sum. (lambda i. x$i):real^3)
            (:real^((1,1)finite_sum,1)finite_sum) = (:real^3)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^3` THEN
      EXISTS_TAC `(lambda i. (y:real^3)$i):real^((1,1)finite_sum,1)finite_sum`
      THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; dim3; DIMINDEX_3];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE) THEN
    SUBGOAL_THEN
     `!u:real^(1,1)finite_sum.
        integral (:real^1)
         (\y. (lift o (F3:real^3->real))
              ((lambda i. (pastecart u y)$i):real^3)) =
        (&3 / &4) %
        (if u IN interval[vec 0,vec 1] PCROSS {y:real^1 | &1 / &2 <= drop y}
         then lift(norm((G:complex->complex)
                     (Cx(drop(fstcart u)) + Cx(drop(sndcart u)) * ii)) pow 2 *
                   inv(drop(sndcart u)))
         else vec 0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `u:real^(1,1)finite_sum` THEN
      SUBGOAL_THEN `?a b:real^1. (u:real^(1,1)finite_sum) = pastecart a b`
          STRIP_ASSUME_TAC THENL
       [MESON_TAC[PASTECART_FST_SND]; ALL_TAC] THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_IN_PCROSS;
                  IN_INTERVAL_1; IN_ELIM_THM; DROP_VEC; o_THM] THEN
      EXPAND_TAC "F3" THEN REWRITE_TAC[coords] THEN
      REWRITE_TAC[GSYM CONJ_ASSOC] THEN
      ASM_CASES_TAC `&0 <= drop a /\ drop a <= &1 /\ &1 / &2 <= drop b` THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
        SUBGOAL_THEN
         `&3 / &4 %
          lift(norm((G:complex->complex)(Cx(drop a) + Cx(drop b) * ii)) pow 2 *
               inv(drop b)) =
          lift(norm(G(Cx(drop a) + Cx(drop b) * ii)) pow 2 *
               &3 / (&4 * drop b))`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ; real_div; REAL_INV_MUL] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC HAS_INTEGRAL_T_WINDOW_LIFT THEN ASM_REAL_ARITH_TAC];
        REWRITE_TAC[TAUT `a /\ b /\ c /\ d <=> (a /\ b /\ c) /\ d`] THEN
        ASM_REWRITE_TAC[LIFT_NUM; INTEGRAL_0; VECTOR_MUL_RZERO]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&4 / &3` o MATCH_MP INTEGRABLE_CMUL) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[VECTOR_MUL_LID] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:real^(1,1)finite_sum` THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_UNIV; DIMINDEX_1] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VEC_COMPONENT; REAL_LE_REFL; LIFT_COMPONENT]
    THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2;
        REAL_LE_INV_EQ]
    THEN RULE_ASSUM_TAC(REWRITE_RULE[PCROSS; IN_ELIM_THM]) THEN
    FIRST_X_ASSUM(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC) in
  let IWASAWA_DENSITY_MEASURE_CARRIER = prove
   (`measure_carrier
      (density_measure
        (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3})
        (\x:real^3. inv(x$2 pow 2) * inv(x$3))) =
     {x:real^3 | &0 < x$2 /\ &0 < x$3}`,
    SUBGOAL_THEN `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
        measure_sets lebesgue_measure`
    ASSUME_TAC THENL
     [
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
          x}`] THEN
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^3)measure_space`; `{x:real^3 | &0 <
        x$2 /\ &0 < x$3}:real^3->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3))) continuous_on {x:real^3 |
         &0 < x$2 /\ &0 < x$3}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3)) =
        (\x. inv(x$2 pow 2) % (lift o inv o (\x:real^3. x$3)) x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `lift o (\x:real^3. inv(x$2 pow 2)) =
          lift o inv o (\x:real^3. x$2 pow 2)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_POW_EQ_0; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_INV THEN
        SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
        REWRITE_TAC[o_DEF] THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`restrict_measure lebesgue_measure ({x:real^3 | &0 < x$2 /\ &0 <
         x$3}:real^3->bool)`;
      `\x:real^3. inv(x$2 pow 2) * inv(x$3)`] DENSITY_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
        REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
        SUBGOAL_THEN
         `lift o (\x:real^3. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then
             inv(x$2 pow 2) * inv(x$3)
                             else &0) =
          (\x. if x IN {x:real^3 | &0 < x$2 /\ &0 < x$3} then (lift o
              (\x:real^3. inv(x$2 pow 2) * inv(x$3))) x
               else vec 0)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
          REWRITE_TAC[LIFT_NUM];
          ALL_TAC] THEN
        REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET
            THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `({x:real^3 | &0 < x$2 /\ &0 < x$3}:real^3->bool) IN
            measure_sets lebesgue_measure` THEN
        REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE]];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[]) in
  let RAT_ARCH_GL2_HAAR_INTEGRAL_EQ_SCALE_LEBESGUE_PROD = prove
   (`!(ma:(((real->complex)->complex)^2^2) measure_space)
      (nu:(real^2^2)measure_space).
          haar_measure (general_linear_group (infinite_adele_ring
              rational_field))
           (general_linear_topology (infinite_adele_ring rational_field)
             (infinite_adele_topology rational_field)) ma /\
          haar_measure
           (subgroup_generated (general_linear_group real_ring)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2})
           (subtopology (general_linear_topology real_ring euclideanreal)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}) nu
          ==> ?c. &0 < c /\
                  !(H:real^2^2->real) (h:real^3->real) (v:real^2^2->real).
                    borel_measurable_map
                     (general_linear_topology real_ring euclideanreal,euclidean)
                     (lift o H) /\
                    (!g. g IN group_carrier(general_linear_group real_ring)
                         ==> &0 <= H g) /\
                    (!x k. &0 < x$2 /\ &0 < x$3 /\
                           k IN {k:real^2^2 |
                         k IN group_carrier(general_linear_group real_ring) /\
                             abs(det k) = &1 /\
                             !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}
                           ==> H((vector[vector[x$3 * x$2; x$3 * x$1];
                              vector[&0; x$3]]:real^2^2) ** k) =
                              h x * v k) /\
                    (!x. &0 <= h x) /\ (!k. &0 <= v k) /\
                    measure_real_integrable nu v /\
                    &0 < measure_real_integral nu v /\
                    measure_real_integrable ma
                     (H o ring_matrix_map
                      (\z:(real->complex)->complex.
                         Re(z(RESTRICTION (ring_carrier rational_field) Cx))))
                    ==> (lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then h x * inv(x$2 pow 2) * inv(x$3)
                              else &0)) absolutely_integrable_on (:real^3) /\
                        measure_real_integral ma
                         (H o ring_matrix_map
                      (\z:(real->complex)->complex.
                         Re(z(RESTRICTION (ring_carrier rational_field) Cx)))) =
                        c * measure_real_integral nu v *
                        drop(integral (:real^3)
                              (lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then h x * inv(x$2 pow 2) * inv(x$3)
                              else &0)))`,
    let hcar = prove
     (`!(G:A group) top (m:A measure_space).
          haar_measure G top m ==> measure_carrier m = topspace top`,
      SIMP_TAC[haar_measure; radon_measure]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ma:(((real->complex)->complex)^2^2) measure_space`;
                   `nu:(real^2^2)measure_space`]
      RAT_ARCH_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP hcar)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_SUBTOPOLOGY;
                              TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
    SUBGOAL_THEN
     `measure_carrier (nu:(real^2^2)measure_space) SUBSET
      group_carrier(general_linear_group real_ring)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`H:real^2^2->real`; `h:real^3->real`; `v:real^2^2->real`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `H:real^2^2->real`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`nu:(real^2^2)measure_space`; `H:real^2^2->real`]
      GL2_REAL_IWASAWA_INTEGRAL_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`prod_measure (density_measure
          (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3})
          (\x:real^3. inv(x$2 pow 2) * inv(x$3))) (nu:(real^2^2)measure_space)`;
      `(\q:real^3#real^2^2.
         (H:real^2^2->real)((vector[vector[FST q$3 * FST q$2; FST q$3 * FST
             q$1];
                           vector[&0; FST q$3]]:real^2^2) ** SND q))`;
      `\q:real^3#real^2^2. (h:real^3->real)(FST q) * (v:real^2^2->real)(SND q)`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                  IWASAWA_DENSITY_MEASURE_CARRIER; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:real^3`; `k:real^2^2`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
                              (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
    MP_TAC(ISPECL
     [`(density_measure
          (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3})
          (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`;
      `nu:(real^2^2)measure_space`; `h:real^3->real`; `v:real^2^2->real`]
     PROD_MEASURE_REAL_INTEGRAL_MUL_FST_SND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; STRIP_TAC] THEN
    MP_TAC(ISPEC `h:real^3->real` IWASAWA_DENSITY_REAL_INTEGRAL_LEBESGUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IWASAWA_DENSITY_MEASURABLE_RESTRICT
         THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
          ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `(lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then h x * inv(x$2 pow 2) * inv(x$3)
                              else &0)) absolutely_integrable_on (:real^3)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC) in
  let RAT_ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_LEBESGUE_PROD = prove
   (`!(m:((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
         measure_space)
      (ma:(((real->complex)->complex)^2^2) measure_space)
      (mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
          measure_space)
      (nu:(real^2^2)measure_space).
          haar_measure (general_linear_group (adele_ring rational_field))
           (general_linear_topology (adele_ring rational_field)
             (adele_topology rational_field)) m /\
          haar_measure (general_linear_group (infinite_adele_ring
              rational_field))
           (general_linear_topology (infinite_adele_ring rational_field)
             (infinite_adele_topology rational_field)) ma /\
          haar_measure
           (general_linear_group
             (finite_adele_ring (ring_of_integers rational_field)))
           (general_linear_topology
             (finite_adele_ring (ring_of_integers rational_field))
             (finite_adele_topology (ring_of_integers rational_field))) mf /\
          haar_measure
           (subgroup_generated (general_linear_group real_ring)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2})
           (subtopology (general_linear_topology real_ring euclideanreal)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}) nu
          ==> ?c. &0 < c /\
                  !(H:real^2^2->real) (h:real^3->real) (w:real^2^2->real)
                   (v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                       ^2^2
                      ->real).
                    borel_measurable_map
                     (general_linear_topology real_ring euclideanreal,euclidean)
                     (lift o H) /\
                    (!g. &0 <= H g) /\
                    (!x k. &0 < x$2 /\ &0 < x$3 /\
                           k IN
                      {k:real^2^2 |
                         k IN group_carrier(general_linear_group real_ring) /\
                             abs(det k) = &1 /\
                             !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}
                           ==> H((vector[vector[x$3 * x$2; x$3 * x$1];
                              vector[&0; x$3]]:real^2^2) ** k) =
                              h x * w k) /\
                    (!x. &0 <= h x) /\ (!k. &0 <= w k) /\
                    measure_real_integrable nu w /\
                    &0 < measure_real_integral nu w /\
                    borel_measurable_map
                     (general_linear_topology
                       (finite_adele_ring (ring_of_integers rational_field))
                       (finite_adele_topology (ring_of_integers
                           rational_field)),
                      euclidean) (lift o v) /\
                    (!y. &0 <= v y) /\
                    measure_real_integrable mf v /\
                    &0 < measure_real_integral mf v /\
                    measure_real_integrable m
                     (\g. H(ring_matrix_map
                            (\z:(real->complex)->complex.
                              Re(z(RESTRICTION (ring_carrier rational_field)
                                  Cx)))
                            (ring_matrix_map FST g)) *
                          v(ring_matrix_map SND g))
                    ==> (lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then h x *
                              inv(x$2 pow 2) * inv(x$3)
                              else &0)) absolutely_integrable_on (:real^3) /\
                        measure_real_integral m
                         (\g. H(ring_matrix_map
                            (\z:(real->complex)->complex.
                              Re(z(RESTRICTION (ring_carrier rational_field)
                                  Cx)))
                            (ring_matrix_map FST g)) *
                          v(ring_matrix_map SND g)) =
                        c * measure_real_integral mf v * measure_real_integral
                            nu w *
                        drop(integral (:real^3)
                              (lift o (\x:real^3. if &0 < x$2 /\ &0 < x$3
                              then h x *
                              inv(x$2 pow 2) * inv(x$3)
                              else &0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `number_field rational_field` ASSUME_TAC THENL
     [ACCEPT_TAC NUMBER_FIELD_RATIONAL_FIELD_COMPAT; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`rational_field`;
      `m:((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
         measure_space`;
      `ma:(((real->complex)->complex)^2^2) measure_space`;
      `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
          measure_space`]
     (INST_TYPE [`:2`,`:N`] ADELE_GL_HAAR_INTEGRAL_EQ_SCALE_PROD_MEASURABLE))
         THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`ma:(((real->complex)->complex)^2^2) measure_space`;
      `nu:(real^2^2)measure_space`]
     RAT_ARCH_GL2_HAAR_INTEGRAL_EQ_SCALE_LEBESGUE_PROD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c1 * c2:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
    MAP_EVERY X_GEN_TAC
     [`H:real^2^2->real`; `h:real^3->real`; `w:real^2^2->real`;
      `v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real`]
    THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `borel_measurable_map
       (general_linear_topology (infinite_adele_ring rational_field)
         (infinite_adele_topology rational_field),euclidean)
       (lift o ((H:real^2^2->real) o ring_matrix_map
          (\z:(real->complex)->complex.
             Re(z(RESTRICTION (ring_carrier rational_field) Cx)))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[o_ASSOC] THEN MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC
       `general_linear_topology real_ring euclideanreal:(real^2^2)topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP
          THEN
      MP_TAC(ISPECL
       [`infinite_adele_ring rational_field`; `real_ring`;
        `infinite_adele_topology rational_field`; `euclideanreal`;
        `\z:(real->complex)->complex.
            Re(z(RESTRICTION (ring_carrier rational_field) Cx))`;
        `\r. RESTRICTION (complex_embeddings rational_field)
               (\g:real->complex. Cx r)`]
       (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_TOPOLOGY_HOMEOMORPHIC_MATRIX_MAPS))
           THEN
      ANTS_TAC THENL
       [SUBGOAL_THEN
         `topspace(infinite_adele_topology rational_field) =
          ring_carrier(infinite_adele_ring rational_field)`
        SUBST1_TAC THENL
         [REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                      TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_EUCLIDEAN; o_DEF] THEN
          REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
        ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM; HOMEOMORPHIC_MAPS_SYM] THEN
        REWRITE_TAC[RAT_INFINITE_ADELE_RING_ISOMORPHISMS;
                    RAT_INFINITE_ADELE_HOMEOMORPHIC_MAPS];
        SIMP_TAC[homeomorphic_maps]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`rational_field`;
      `m:((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
         measure_space`;
      `ma:(((real->complex)->complex)^2^2) measure_space`;
      `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
          measure_space`;
      `(H:real^2^2->real) o ring_matrix_map
          (\z:(real->complex)->complex.
             Re(z(RESTRICTION (ring_carrier rational_field) Cx)))`;
      `v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real`]
     (INST_TYPE [`:2`,`:N`] ADELE_GL_HAAR_MEASURABLE_FST_SND_MUL)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\z:(((real->complex)->complex)^2^2)#
         (((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2).
        ((H:real^2^2->real) o ring_matrix_map
          (\z:(real->complex)->complex.
             Re(z(RESTRICTION (ring_carrier rational_field) Cx))))(FST z) *
        (v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real)
        (SND z)`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\z:(((real->complex)->complex)^2^2)#
          (((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2).
        ((H:real^2^2->real) o ring_matrix_map
          (\z:(real->complex)->complex.
             Re(z(RESTRICTION (ring_carrier rational_field) Cx))))(FST z) *
        (v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real)
        (SND z)) o
      (\g. ring_matrix_map FST g,ring_matrix_map SND g) =
      (\g. H(ring_matrix_map
             (\z:(real->complex)->complex.
                Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
             (ring_matrix_map FST g)) *
           v(ring_matrix_map SND g))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ma:(((real->complex)->complex)^2^2) measure_space`;
      `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
          measure_space`;
      `(H:real^2^2->real) o ring_matrix_map
          (\z:(real->complex)->complex.
             Re(z(RESTRICTION (ring_carrier rational_field) Cx)))`;
      `v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real`]
     PROD_MEASURE_REAL_INTEGRAL_MUL_FST_SND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; o_THM]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`H:real^2^2->real`; `h:real^3->real`; `w:real^2^2->real`]) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC) in
  let IWASAWA_ROW_ISOMETRY_ROWS = prove
   (`!(x:real^3) (k:real^2^2).
       (!a b. (a * k$1$1 + b * k$2$1) pow 2 + (a * k$1$2 + b * k$2$2) pow 2 =
              a pow 2 + b pow 2)
       ==> ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
             ** k)$2$1 pow 2 +
           ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
             ** k)$2$2 pow 2 = x$3 pow 2 /\
           ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
             ** k)$1$1 pow 2 +
           ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
             ** k)$1$2 pow 2 = x$3 pow 2 * (x$2 pow 2 + x$1 pow 2) /\
           det((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
               ** k) = x$3 pow 2 * x$2 * det k`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[DET_MUL] THEN
    SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2;
             DET_2] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&0:real`; `(x:real^3)$3`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(x:real^3)$3 * x$2`; `(x:real^3)$3 * x$1`])
    THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC) in
  let GL2_REAL_ROW_ISOMETRY_HAAR_DET_POS = prove
   (`!nu:(real^2^2)measure_space.
          haar_measure
           (subgroup_generated (general_linear_group real_ring)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2})
           (subtopology (general_linear_topology real_ring euclideanreal)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                              (x * k$1$2 + y * k$2$2) pow 2 =
                              x pow 2 + y pow 2}) nu
          ==> measure_real_integrable nu
                (\k:real^2^2. if &0 < det k then &1 else &0) /\
              &0 < measure_real_integral nu
                    (\k:real^2^2. if &0 < det k then &1 else &0)`,
    let gen = prove
     (`!(G:(real^2^2)group) (top:(real^2^2)topology) nu.
          haar_measure G top nu /\ measure_carrier nu IN measure_finite nu /\
          continuous_map (top,euclideanreal) (\k:real^2^2. det k) /\
          (?k. k IN topspace top /\ &0 < det k)
          ==> measure_real_integrable nu
                (\k:real^2^2. if &0 < det k then &1 else &0) /\
              &0 < measure_real_integral nu
                    (\k:real^2^2. if &0 < det k then &1 else &0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ABBREV_TAC `s = {x:real^2^2 | x IN topspace top /\
                              (\k:real^2^2. det k) x IN {x | x > &0}}` THEN
      SUBGOAL_THEN `open_in (top:(real^2^2)topology) s` ASSUME_TAC THENL
       [EXPAND_TAC "s" THEN MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `euclideanreal` THEN
        ASM_REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:(real^2^2)group`; `top:(real^2^2)topology`;
                     `nu:(real^2^2)measure_space`; `s:real^2^2->bool`]
             HAAR_MEASURE_OPEN_POS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `k:real^2^2` THEN
        EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[real_gt];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      SUBGOAL_THEN `(s:real^2^2->bool) IN measure_finite nu` ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `measure_carrier(nu:(real^2^2)measure_space)` THEN
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN EXPAND_TAC "s" THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`nu:(real^2^2)measure_space`; `s:real^2^2->bool`;
                    `&1:real`]
             MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`nu:(real^2^2)measure_space`;
                     `\x:real^2^2. if x IN s then &1 else &0:real`;
                     `\k:real^2^2. if &0 < det k then &1 else &0:real`]
             MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
        SIMP_TAC[IN_ELIM_THM; real_gt];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!x:real. &0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
      REWRITE_TAC[MEASURE_VALUE_POS] THEN ASM_SMT_TAC[measure_null]) in
    let rm = prove
     (`(!m:real^N^M. ring_matrix real_ring m) /\
       (!m:real^N^N. ring_matrix_det real_ring m = det m) /\
       (!x. ring_unit real_ring x <=> ~(x = &0))`,
      REWRITE_TAC[ring_matrix; ring_matrix_det; ring_det; det; ring_sign; sign;
                  REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV]
        THEN
      SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV]) in
    let detc = prove
     (`continuous_map (general_linear_topology real_ring euclideanreal,
                       euclideanreal) (\k:real^2^2. det k)`,
      REWRITE_TAC[DET_2] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
      SIMP_TAC[REWRITE_RULE[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES]
                (ISPECL [`real_ring`; `euclideanreal`]
                   CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY);
               DIMINDEX_2; ARITH]) in
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC gen THEN
    MAP_EVERY EXISTS_TAC
     [`subgroup_generated (general_linear_group real_ring)
        {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                      abs(det k) = &1 /\
                      !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                            (x * k$1$2 + y * k$2$2) pow 2 =
                            x pow 2 + y pow 2}`;
      `subtopology (general_linear_topology real_ring euclideanreal)
        {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                      abs(det k) = &1 /\
                      !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                            (x * k$1$2 + y * k$2$2) pow 2 =
                            x pow 2 + y pow 2}`] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GL2_REAL_ROW_ISOMETRY_HAAR_FINITE_POS) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; detc] THEN
    EXISTS_TAC `mat 1:real^2^2` THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_INTER; IN_ELIM_THM; GENERAL_LINEAR_GROUP; rm; DET_I] THEN
    SIMP_TAC[MAT_COMPONENT; DIMINDEX_2; ARITH] THEN CONV_TAC
        REAL_RAT_REDUCE_CONV
      THEN REAL_ARITH_TAC) in
  let RAT_CENTRE_CUT_SIEGEL_SET_OF_REAL_PART = prove
   (`!(g:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
      (a:real^2^2).
          g IN group_carrier(general_linear_group(adele_ring rational_field)) /\
          ((lambda i j. SND(g$i$j))
           :((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
          IN finite_level_zero (ring_of_integers rational_field)
              (ring_carrier(ring_of_integers rational_field)) /\
          ring_matrix_map
           (\z:(real->complex)->complex.
              Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
           (ring_matrix_map FST g) = a /\
          &1 / &2 * (a$2$1 pow 2 + a$2$2 pow 2) <= abs(det a) /\
          abs(a$1$1 * a$2$1 + a$1$2 * a$2$2) <= a$2$1 pow 2 + a$2$2 pow 2 /\
          &1 / &2 <= abs(det a) /\ abs(det a) <= &2
          ==> g IN centre_cut_siegel_set rational_field (&1 / &2) (&1)
                    (&1 / &2) (&2)`,
    let arith = prove
     (`!a11 a12 a21 a22.
          &1 / &2 * (a21 pow 2 + a22 pow 2) <= abs(a11 * a22 - a12 * a21) /\
          abs(a11 * a21 + a12 * a22) <= a21 pow 2 + a22 pow 2 /\
          &1 / &2 <= abs(a11 * a22 - a12 * a21) /\
          abs(a11 * a22 - a12 * a21) <= &2
          ==> &1 / &2 <= abs(a11 * a22 - a12 * a21) / (a21 pow 2 + a22 pow 2) /\
              (a11 pow 2 + a12 pow 2) / (a21 pow 2 + a22 pow 2) -
              (abs(a11 * a22 - a12 * a21) / (a21 pow 2 + a22 pow 2)) pow 2
              <= &1 pow 2 /\
              &1 / &2 <= abs(a11 * a22 - a12 * a21) /\
              abs(a11 * a22 - a12 * a21) <= &2`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `R = (a21:real) pow 2 + a22 pow 2` THEN
      SUBGOAL_THEN `&0 < (R:real)` ASSUME_TAC THENL
       [EXPAND_TAC "R" THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
        SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2; REAL_SOS_EQ_0] THEN STRIP_TAC THEN
        UNDISCH_TAC `&1 / &2 <= abs((a11:real) * a22 - a12 * a21)` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ABBREV_TAC `D = abs((a11:real) * a22 - a12 * a21)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `((a11:real) pow 2 + a12 pow 2) / R - (D / R) pow 2 =
        (a11 * a21 + a12 * a22) pow 2 / R pow 2`
      SUBST1_TAC THENL
       [EXPAND_TAC "D" THEN REWRITE_TAC[REAL_POW_DIV; REAL_POW2_ABS] THEN
        SUBGOAL_THEN `~((R:real) = &0)` MP_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        EXPAND_TAC "R" THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT; REAL_POW_ONE; REAL_MUL_LID]
          THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC) in
    let ent = prove
     (`!(g:(((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
        i j.
          g IN group_carrier(general_linear_group(adele_ring rational_field)) /\
          1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> FST(g$i$j) (RESTRICTION (ring_carrier rational_field) Cx) =
              Cx((ring_matrix_map
                   (\z:(real->complex)->complex.
                      Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
                   (ring_matrix_map FST g))$i$j)`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2] THEN
      SUBGOAL_THEN
       `FST((g:(((real->complex)->complex)#
                ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
            $i$j) IN ring_carrier(infinite_adele_ring rational_field)`
      MP_TAC THENL
       [UNDISCH_TAC
         `(g:(((real->complex)->complex)#
              ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
          IN group_carrier(general_linear_group(adele_ring rational_field))`
              THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
        DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
        ASM_REWRITE_TAC[DIMINDEX_2] THEN
        SPEC_TAC
         (`(g:(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
           $i$j`,
          `x:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
        REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
        SIMP_TAC[FST; SND];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV)
        [REWRITE_RULE[RAT_INFINITE_ADELE_CARRIER] th]) THEN
      REWRITE_TAC[RESTRICTION; RAT_COMPLEX_EMBEDDINGS_SING; IN_SING]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; IN_SING] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(lambda i j. FST((g:(((real->complex)->complex)#
                    ((real->bool)->(num->real->bool)#(num->real->bool)->bool))
                        ^2^2)
                       $i$j) (RESTRICTION (ring_carrier rational_field) Cx))
       :complex^2^2 =
      ring_mat2 (Cx((a:real^2^2)$1$1)) (Cx(a$1$2)) (Cx(a$2$1)) (Cx(a$2$2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_mat2] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
      ASM_SIMP_TAC[ent; ARITH] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[arch_local_height; arch_window_sq;
                COMPLEX_RING_MATRIX_DET_MAT2] THEN
    SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
    MATCH_MP_TAC arith THEN RULE_ASSUM_TAC(REWRITE_RULE[DET_2]) THEN
    ASM_REWRITE_TAC[]) in
  let CX_REAL_MATRIX_MUL_2 = prove
   (`!(a:real^2^2) (b:real^2^2).
       ((lambda i j. Cx((a ** b)$i$j)):complex^2^2) =
       ring_matrix_mul complex_ring ((lambda i j. Cx(a$i$j)):complex^2^2)
                              ((lambda i j. Cx(b$i$j)):complex^2^2)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `(lambda i j.
        Cx((a:real^2^2)$i$j)):complex^2^2`;
                   `(lambda i j. Cx((b:real^2^2)$i$j)):complex^2^2`]
      RING_MATRIX_MUL_2) THEN
    REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; CX_ADD; CX_MUL])
        in
  let RAT_ARCH_FIN_MATRIX_PARTS = prove
   (`!(w:real->real) (a:real^2^2)
       (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2).
    w IN real_infinite_places rational_field /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> y$i$j IN ring_carrier(finite_adele_ring(ring_of_integers
               rational_field)))
    ==> ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
        (ring_carrier rational_field) Cx)))
         (ring_matrix_map FST
          (ring_matrix_mul (adele_ring rational_field) (arch_gl_incl_at
              rational_field (w:real->real) ((lambda i j.
              Cx((a:real^2^2)$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2))) = a /\
        ring_matrix_map SND
         (ring_matrix_mul (adele_ring rational_field) (arch_gl_incl_at
             rational_field (w:real->real) ((lambda i j.
             Cx((a:real^2^2)$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2)) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!(c:real^2^2) i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
         ==> real(((lambda i j. Cx(c$i$j)):complex^2^2)$i$j)`
    ASSUME_TAC THENL [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (adele_ring rational_field) (arch_gl_incl_at
        rational_field (w:real->real) ((lambda i j.
        Cx((a:real^2^2)$i$j)):complex^2^2))` ASSUME_TAC THENL
     [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (adele_ring rational_field) ((lambda i j. (if i =
        j then ring_1 (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      REPEAT STRIP_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(adele_ring rational_field,infinite_adele_ring
         rational_field)
        (FST:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
            real->bool)->bool)
             ->(real->complex)->complex) /\
      ring_homomorphism(adele_ring rational_field,
                        finite_adele_ring(ring_of_integers rational_field))
        (SND:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
            real->bool)->bool)
             ->(real->bool)->(num->real->bool)#(num->real->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`adele_ring rational_field`; `infinite_adele_ring
        rational_field`;
      `FST:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool)->(real->complex)->complex`;
      `(arch_gl_incl_at rational_field (w:real->real) ((lambda i j.
          Cx((a:real^2^2)$i$j)):complex^2^2))`;
      `((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2)`] RING_MATRIX_MAP_MUL) THEN
    MP_TAC(ISPECL [`adele_ring rational_field`;
      `finite_adele_ring(ring_of_integers rational_field)`;
      `SND:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool)->(real->bool)->(num->real->bool)#(num->real->bool)
          ->bool`;
      `(arch_gl_incl_at rational_field (w:real->real) ((lambda i j.
          Cx((a:real^2^2)$i$j)):complex^2^2))`;
      `((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2)`] RING_MATRIX_MAP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `infinite_place_embedding rational_field w = RESTRICTION (ring_carrier
         rational_field) Cx`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `rational_field`
         INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS) THEN
      REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; IN_SING] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map SND (arch_gl_incl_at rational_field
        (w:real->real) ((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2)) =
                  ring_matrix_1 (finite_adele_ring(ring_of_integers
                      rational_field))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_matrix_map; ring_matrix_1; arch_gl_incl_at] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map SND ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2) = y`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_matrix_map; ring_matrix_1; arch_gl_incl_at] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map FST ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring rational_field)
                     else ring_0 (infinite_adele_ring rational_field)),
                    (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                        ^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
           real->bool)->bool))^2^2) =
                  ring_matrix_1 (infinite_adele_ring rational_field)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_matrix_map; ring_matrix_1; arch_gl_incl_at] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring rational_field)
        (ring_matrix_map FST (arch_gl_incl_at rational_field (w:real->real)
        ((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix (adele_ring rational_field) (arch_gl_incl_at
         rational_field (w:real->real) ((lambda i j.
         Cx((a:real^2^2)$i$j)):complex^2^2))` THEN
      REWRITE_TAC[ring_matrix; ring_matrix_map; DIMINDEX_2] THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      MESON_TAC[prove(`!(p:A#B) s t. p IN s CROSS t ==> FST p IN s`,
                      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN MESON_TAC[])];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (finite_adele_ring(ring_of_integers
        rational_field))
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID] THEN
    REWRITE_TAC[ring_matrix_map; arch_gl_incl_at] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
    ASM_REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; RESTRICTION; IN_SING; RE_CX])
        in
  let IWASAWA_WINDOW_SIEGEL_COORDS_IFF = prove
   (`!(x:real^3) (k:real^2^2) (a:real^2^2).
       (!u v. (u * k$1$1 + v * k$2$1) pow 2 + (u * k$1$2 + v * k$2$2) pow 2 =
              u pow 2 + v pow 2) /\
       abs(det k) = &1 /\ &0 < x$2 /\ &0 < x$3 /\
       (vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) ** k =
       a
       ==> ((&0 < det a /\
             &1 / &2 * (a$2$1 pow 2 + a$2$2 pow 2) <= det a /\
             &0 <= a$1$1 * a$2$1 + a$1$2 * a$2$2 /\
             a$1$1 * a$2$1 + a$1$2 * a$2$2 <= a$2$1 pow 2 + a$2$2 pow 2 /\
             &1 / &2 <= det a /\ det a <= &2) <=>
            (&0 < det k /\ &0 <= x$1 /\ x$1 <= &1 /\ &1 / &2 <= x$2 /\
             &1 / &2 <= x$3 pow 2 * x$2 /\ x$3 pow 2 * x$2 <= &2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(SPECL [`x:real^3`; `k:real^2^2`] IWASAWA_ROW_ISOMETRY_ROWS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
       (k:real^2^2))$1$1 *
      ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
       (k:real^2^2))$2$1 +
      ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
       (k:real^2^2))$1$2 *
      ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
       (k:real^2^2))$2$2 = (x:real^3)$3 pow 2 * x$1`
    SUBST1_TAC THENL
     [SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`&1:real`; `&1:real`]) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`&1:real`; `&0:real`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&0:real`; `&1:real`]) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (x:real^3)$3 pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
     (REAL_ARITH `abs(d:real) = &1 ==> d = &1 \/ d = -- &1`)) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN
    MP_TAC(SPECL [`(x:real^3)$3 pow 2`; `(x:real^3)$2`] REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [EQ_TAC THEN STRIP_TAC THENL
       [ASSUME_TAC(SPECL [`(x:real^3)$3 pow 2`; `&1 / &2 - (x:real^3)$2`]
           REAL_LT_MUL) THEN
        ASSUME_TAC(SPECL [`(x:real^3)$3 pow 2`; `--((x:real^3)$1)`] REAL_LT_MUL)
            THEN
        ASSUME_TAC(SPECL [`(x:real^3)$3 pow 2`; `(x:real^3)$1 - &1`]
            REAL_LT_MUL) THEN
        REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
        ASSUME_TAC(SPECL [`(x:real^3)$3 pow 2`; `(x:real^3)$2 - &1 / &2`]
            REAL_LE_MUL) THEN
        ASSUME_TAC(SPECL [`(x:real^3)$3 pow 2`; `&1 - (x:real^3)$1`]
            REAL_LE_MUL) THEN
        ASSUME_TAC(SPECL [`(x:real^3)$3 pow 2`; `(x:real^3)$1`] REAL_LE_MUL)
            THEN
        REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]) in
  let IWASAWA_WINDOW_NORM_SPLIT = prove
   (`!(k:A ring) (w:A->real)
       (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) (x:real^3)
          (kk:real^2^2).
    number_field k /\ w IN real_infinite_places k /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> y$i$j IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
    (!(c:real^2^2) g.
       (!u v. (u * c$1$1 + v * c$2$1) pow 2 + (u * c$1$2 + v * c$2$2) pow 2 =
              u pow 2 + v pow 2) /\ det c = &1 /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> norm(f(ring_matrix_mul (adele_ring k) g
                 (arch_gl_incl_at k w ((lambda i j. Cx(c$i$j)):complex^2^2)))) =
           norm(f g)) /\
    ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx(((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
              x$3]]:real^2^2))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    &0 < x$2 /\ &0 < x$3 /\
    (!u v. (u * kk$1$1 + v * kk$2$1) pow 2 + (u * kk$1$2 + v * kk$2$2) pow 2 =
           u pow 2 + v pow 2) /\ abs(det kk) = &1
    ==> (if &0 < det((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
        x$3]]:real^2^2) ** (kk:real^2^2)) /\
        &1 / &2 * (((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
            x$3]]:real^2^2) ** (kk:real^2^2))$2$1 pow 2 + ((vector[vector[x$3 *
            x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) ** (kk:real^2^2))$2$2
            pow 2) <= det((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
            x$3]]:real^2^2) ** (kk:real^2^2)) /\
        &0 <= ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
            ** (kk:real^2^2))$1$1 * ((vector[vector[x$3 * x$2; x$3 * x$1];
            vector[&0; x$3]]:real^2^2) ** (kk:real^2^2))$2$1 +
            ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
            (kk:real^2^2))$1$2 * ((vector[vector[x$3 * x$2; x$3 * x$1];
            vector[&0; x$3]]:real^2^2) ** (kk:real^2^2))$2$2 /\
        ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
            (kk:real^2^2))$1$1 * ((vector[vector[x$3 * x$2; x$3 * x$1];
            vector[&0; x$3]]:real^2^2) ** (kk:real^2^2))$2$1 +
            ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
            (kk:real^2^2))$1$2 * ((vector[vector[x$3 * x$2; x$3 * x$1];
            vector[&0; x$3]]:real^2^2) ** (kk:real^2^2))$2$2 <=
        ((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2) **
            (kk:real^2^2))$2$1 pow 2 + ((vector[vector[x$3 * x$2; x$3 * x$1];
            vector[&0; x$3]]:real^2^2) ** (kk:real^2^2))$2$2 pow 2 /\
        &1 / &2 <= det((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
            x$3]]:real^2^2) ** (kk:real^2^2)) /\ det((vector[vector[x$3 * x$2;
            x$3 * x$1]; vector[&0; x$3]]:real^2^2) ** (kk:real^2^2)) <= &2
        then norm(f(ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx(((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
              x$3]]:real^2^2) ** (kk:real^2^2))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2))) pow 2 else &0) =
        (if &0 <= x$1 /\ x$1 <= &1 /\ &1 / &2 <= x$2 /\
        &1 / &2 <= x$3 pow 2 * x$2 /\ x$3 pow 2 * x$2 <= &2
         then norm(f(ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx(((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
              x$3]]:real^2^2))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2))) pow 2 else &0) *
        (if &0 < det kk then &1 else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:real^3`; `kk:real^2^2`;
                  `(vector[vector[(x:real^3)$3 * x$2; x$3 * x$1]; vector[&0;
                      x$3]]:real^2^2) ** (kk:real^2^2)`]
                      IWASAWA_WINDOW_SIEGEL_COORDS_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `&0 < det(kk:real^2^2)` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!(c:real^2^2) i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
         ==> real(((lambda i j. Cx(c$i$j)):complex^2^2)$i$j)`
    ASSUME_TAC THENL [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      REPEAT STRIP_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[CX_REAL_MATRIX_MUL_2] THEN
    ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MUL] THEN
    ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MATRIX; GSYM RING_MATRIX_MUL_ASSOC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k) (arch_gl_incl_at k (w:A->real) ((lambda i
         j. Cx((kk:real^2^2)$i$j)):complex^2^2))
       ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2) =
      ring_matrix_mul (adele_ring k) ((lambda i j. (if i = j then ring_1
          (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)
       (arch_gl_incl_at k (w:A->real) ((lambda i j.
           Cx((kk:real^2^2)$i$j)):complex^2^2))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIN_ARCH_COMMUTE_GEN THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MATRIX; RING_MATRIX_MUL_ASSOC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`kk:real^2^2`;
     `ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx(((vector[vector[(x:real^3)$3 * x$2; x$3 * x$1];
              vector[&0; x$3]]:real^2^2))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])) in
  let IWASAWA_CHART_CENTRE_SCALAR = prove
   (`!(k:A ring) (w:A->real)
       (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) (x:real^3).
    number_field k /\ w IN real_infinite_places k /\
    (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
           ==> f(ring_matrix_mul (adele_ring k)
                  (arch_gl_incl_at k w
                    (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))) g) =
               Cx t * f g) /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> y$i$j IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
    ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx((iwasawa_section_gl (Cx((x:real^3)$1) + Cx(x$2) *
              ii))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    &0 < x$3
    ==> f(ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx(((vector[vector[(x:real^3)$3 * x$2; x$3 * x$1];
              vector[&0; x$3]]:real^2^2))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)) =
        Cx(x$3) * f(ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx((iwasawa_section_gl (Cx((x:real^3)$1) + Cx(x$2) *
              ii))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!(c:real^2^2) i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
         ==> real(((lambda i j. Cx(c$i$j)):complex^2^2)$i$j)`
    ASSUME_TAC THENL [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
    SUBGOAL_THEN `Re(Cx((x:real^3)$1) + Cx(x$2) * ii) = x$1 /\
        Im(Cx((x:real^3)$1) + Cx(x$2) * ii) = x$2`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX; IM_MUL_CX; RE_II;
         IM_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(vector[vector[(x:real^3)$3 * x$2; x$3 * x$1]; vector[&0;
        x$3]]:real^2^2) = (vector[vector[(x:real^3)$3; &0]; vector[&0;
        x$3]]:real^2^2) ** iwasawa_section_gl (Cx((x:real^3)$1) + Cx(x$2) * ii)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[iwasawa_section_gl; ring_mat2] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH; VECTOR_2;
               matrix_mul; SUM_2] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mat2 (Cx((x:real^3)$3)) (Cx(&0)) (Cx(&0)) (Cx(x$3)) =
                  (lambda i j. Cx((vector[vector[(x:real^3)$3; &0]; vector[&0;
                      x$3]]:real^2^2)$i$j)):complex^2^2`
    ASSUME_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH; VECTOR_2;
               ring_mat2];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      REPEAT STRIP_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[CX_REAL_MATRIX_MUL_2] THEN
    ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MUL] THEN
    ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MATRIX; GSYM RING_MATRIX_MUL_ASSOC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(x:real^3)$3`;
     `ring_matrix_mul (adele_ring k)
        (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx((iwasawa_section_gl (Cx((x:real^3)$1) + Cx(x$2) *
              ii))$i$j)):complex^2^2))
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                     else ring_0 (infinite_adele_ring k)),
                    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                        $i$j)
       :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)`]) THEN
    ASM_REWRITE_TAC[]) in
  let ADELE_GL2_REAL_FINITE_CHART_IN_GL = prove
   (`!(k:A ring) (w:A->real) (a:real^2^2)
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
       w IN real_infinite_places k /\ ~(det a = &0) /\
       y IN group_carrier(general_linear_group
                           (finite_adele_ring(ring_of_integers k)))
       ==> ring_matrix_mul (adele_ring k)
            (arch_gl_incl_at k w ((lambda i j. Cx(a$i$j)):complex^2^2))
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)), y$i$j)
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           IN group_carrier(general_linear_group(adele_ring k))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM finite_gl_embedding] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) =
      group_mul(general_linear_group (adele_ring k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2) =
        ring_mat2 (Cx(a$1$1)) (Cx(a$1$2)) (Cx(a$2$1)) (Cx(a$2$2))`
      SUBST1_TAC THENL
       [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
                 RING_MAT2_COMPONENT];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM CX_SUB;
                  CX_INJ] THEN
      UNDISCH_TAC `~(det(a:real^2^2) = &0)` THEN REWRITE_TAC[DET_2];
      MP_TAC(INST_TYPE [`:2`,`:N`]
        (ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
      REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]]) in
  let RAT_ADELE_L2_BOX_OF_HAAR_SPLIT_INTEGRABLE = prove
   (`!(m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2) measure_space)
       (ma:(((real->complex)->complex)^2^2) measure_space)
       (mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
       measure_space) (nu:(real^2^2)measure_space) (w:real->real)
       (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2->complex)
       (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
       (v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real).
       haar_measure (general_linear_group (adele_ring rational_field))
       (general_linear_topology (adele_ring rational_field) (adele_topology
       rational_field)) m /\ haar_measure (general_linear_group
       (infinite_adele_ring rational_field)) (general_linear_topology
       (infinite_adele_ring rational_field) (infinite_adele_topology
       rational_field)) ma /\ haar_measure (general_linear_group
       (finite_adele_ring (ring_of_integers rational_field)))
       (general_linear_topology (finite_adele_ring (ring_of_integers
       rational_field)) (finite_adele_topology (ring_of_integers
       rational_field))) mf /\ haar_measure (subgroup_generated
       (general_linear_group real_ring) {k:real^2^2 | k IN
       group_carrier(general_linear_group real_ring) /\ abs(det k) = &1 /\ !x y.
       (x * k$1$1 + y * k$2$1) pow 2 + (x * k$1$2 + y * k$2$2) pow 2 = x pow 2 +
       y pow 2}) (subtopology (general_linear_topology real_ring euclideanreal)
       {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
       abs(det k) = &1 /\ !x y. (x * k$1$1 + y * k$2$1) pow 2 + (x * k$1$2 + y *
       k$2$2) pow 2 = x pow 2 + y pow 2}) nu /\ w IN real_infinite_places
       rational_field /\ (!t g. &0 < t /\ g IN
       group_carrier(general_linear_group(adele_ring rational_field)) ==>
       (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
       rational_field) (arch_gl_incl_at rational_field (w:real->real) (ring_mat2
       (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))) g) = Cx t * f g) /\ (!(c:real^2^2) g.
       (!u v. (u * c$1$1 + v * c$2$1) pow 2 + (u * c$1$2 + v * c$2$2) pow 2 = u
       pow 2 + v pow 2) /\ det c = &1 /\ g IN
       group_carrier(general_linear_group(adele_ring rational_field)) ==>
       norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)
       #(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
       rational_field) g (arch_gl_incl_at rational_field (w:real->real) ((lambda
       i j. Cx(c$i$j)):complex^2^2)))) = norm(f g)) /\ y IN
       group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
       rational_field))) /\ borel_measurable_map (general_linear_topology
       real_ring euclideanreal,euclidean) (lift o (\a:real^2^2. if &0 < det(a)
       /\ &1 / &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <= (a)$1$1 *
       (a)$2$1 + (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 <=
       (a)$2$1 pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\ det(a) <= &2 then
       norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)
       #(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
       rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda i
       j. Cx((a)$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
       (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
       rational_field)),
       (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2))) pow 2 else &0)) /\ borel_measurable_map
       (general_linear_topology (finite_adele_ring (ring_of_integers
       rational_field)) (finite_adele_topology (ring_of_integers
       rational_field)), euclidean) (lift o
       (v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real))
       /\ (!y. &0 <= v y) /\ measure_real_integrable mf v /\ &0 <
       measure_real_integral mf v /\ measure_real_integrable m (\g. (if &0 <
       det(ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g)) /\ &1 / &2 *
       ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$1 pow 2 +
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$2 pow 2)
       <= det(ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g)) /\ &0 <=
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$1$1 *
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$1 +
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$1$2 *
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$2 /\
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$1$1 *
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$1 +
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$1$2 *
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$2 <=
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$1 pow 2 +
       (ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g))$2$2 pow 2 /\
       &1 / &2 <= det(ring_matrix_map (\z:(real->complex)->complex.
       Re(z(RESTRICTION (ring_carrier rational_field) Cx))) (ring_matrix_map FST
       g)) /\ det(ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST g)) <= &2 then
       norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)
       #(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
       rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda i
       j. Cx((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
       (ring_carrier rational_field) Cx))) (ring_matrix_map FST
       g))$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
       (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
       rational_field)),
       (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2))) pow 2 else &0) * v(ring_matrix_map SND g)) ==>
       (\p:real^(1,1)finite_sum. lift(norm(inv(Cx(Im(Cx(drop(fstcart p)) +
       Cx(drop(sndcart p)) * ii))) *
       (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
       rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda i
       j. Cx((iwasawa_section_gl (Cx(drop(fstcart p)) + Cx(drop(sndcart p)) *
       ii))$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
       (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
       rational_field)),
       (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
       :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2))) pow 2 * inv(drop(sndcart p))))
       absolutely_integrable_on (interval[vec 0,vec 1] PCROSS {y:real^1 | &1 /
       &2 <= drop y})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j IN
                    ring_carrier(finite_adele_ring(ring_of_integers
                        rational_field))` ASSUME_TAC THENL
     [UNDISCH_TAC
         `(y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) IN
         group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
         rational_field)))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]
          THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^3. &0 < x$2 /\ &0 < x$3 ==> ring_matrix_mul
        (adele_ring rational_field) (arch_gl_incl_at rational_field
        (w:real->real) ((lambda i j. Cx(((vector[vector[x$3 * x$2; x$3 * x$1];
        vector[&0; x$3]]:real^2^2))$i$j)):complex^2^2)) ((lambda i j. (if i = j
        then ring_1 (infinite_adele_ring rational_field) else ring_0
        (infinite_adele_ring rational_field)),
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
        :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring rational_field))`
        ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELE_GL2_REAL_FINITE_CHART_IN_GL THEN
      ASM_REWRITE_TAC[DET_2; VECTOR_2; REAL_MUL_RZERO; REAL_SUB_RZERO;
          REAL_ENTIRE; DE_MORGAN_THM] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^3. &0 < x$2 ==> ring_matrix_mul (adele_ring
        rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda
        i j. Cx((iwasawa_section_gl (Cx((x:real^3)$1) + Cx(x$2) *
        ii))$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
        rational_field)),
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
        :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring rational_field))`
        ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELE_GL2_REAL_FINITE_CHART_IN_GL THEN
      ASM_REWRITE_TAC[iwasawa_section_gl; DET_2; RING_MAT2_COMPONENT; IM_ADD;
          IM_CX; IM_MUL_II; RE_CX;
                      REAL_ADD_LID; REAL_MUL_RID; REAL_MUL_RZERO;
                          REAL_SUB_RZERO] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
        [`m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2) measure_space`;
        `ma:(((real->complex)->complex)^2^2) measure_space`;
                   `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->
                       bool)^2^2) measure_space`; `nu:(real^2^2)measure_space`]
      RAT_ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_LEBESGUE_PROD) THEN ASM_REWRITE_TAC[]
          THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (MP_TAC o SPECL [`(\a:real^2^2. if &0 <
        det(a) /\ &1 / &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <=
        (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 *
        (a)$2$2 <= (a)$2$1 pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\ det(a)
        <= &2 then
        norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
        rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda
        i j. Cx((a)$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
        rational_field)),
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
        :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2))) pow 2 else &0)`; `(\x:real^3. if &0 <= x$1 /\
        x$1 <= &1 /\ &1 / &2 <= x$2 /\ &1 / &2 <= x$3 pow 2 * x$2 /\ x$3 pow 2 *
        x$2 <= &2 then
        norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
        rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda
        i j. Cx(((vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
        x$3]]:real^2^2))$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
        rational_field)),
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
        :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2))) pow 2 else &0)`; `(\k:real^2^2. if &0 < det k
        then &1 else &0:real)`;
        `v:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2->real`]
        o CONJUNCT2)) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)
         THEN
      TRY(GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL;
          REAL_LE_POW_2; REAL_POS] THEN NO_TAC) THEN
      TRY(MP_TAC(ISPEC `nu:(real^2^2)measure_space`
          GL2_REAL_ROW_ISOMETRY_HAAR_DET_POS) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IWASAWA_WINDOW_NORM_SPLIT THEN
      ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `(\z. inv(Cx(Im z)) *
        (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
        rational_field) (arch_gl_incl_at rational_field (w:real->real) ((lambda
        i j. Cx((iwasawa_section_gl z)$i$j)):complex^2^2)) ((lambda i j. (if i =
        j then ring_1 (infinite_adele_ring rational_field) else ring_0
        (infinite_adele_ring rational_field)),
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
        :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)))` L2_BOX_2D_OF_T_WINDOW) THEN BETA_TAC THEN
        DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
        (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
      ABSOLUTELY_INTEGRABLE_EQ) th)) THEN
    REWRITE_TAC[IN_UNIV; o_THM; LIFT_EQ] THEN X_GEN_TAC `x:real^3` THEN BETA_TAC
        THEN
    ASM_CASES_TAC `&0 < (x:real^3)$2 /\ &0 < x$3` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`rational_field`; `w:real->real`;
          `f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool))^2^2->complex`;
          `y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2`;
          `x:real^3`]
        IWASAWA_CHART_CENTRE_SCALAR) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN DISCH_THEN
          SUBST1_TAC THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
      ASM_CASES_TAC `&0 <= (x:real^3)$1 /\ x$1 <= &1 /\ &1 / &2 <= x$2 /\ &1 /
          &2 <= x$3 pow 2 * x$2 /\ x$3 pow 2 * x$2 <= &2` THEN
          ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
        MATCH_MP_TAC(REAL_FIELD `&0 < a /\ &0 < b ==>
          (a * n) pow 2 * inv(b pow 2) * inv a = a * (inv b * n) pow 2`) THEN
        ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]) in
  let BOREL_MEASURABLE_MAP_CASES_EUCLIDEAN = prove
   (`!(top:A topology) (s:A->bool) (g:A->real^N).
       borel_in top s /\ borel_measurable_map (subtopology top s,euclidean) g
       ==> borel_measurable_map (top,euclidean)
             (\x. if x IN s then g x else vec 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BOREL_MEASURABLE_MAP_OPEN_IN])
        THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; TOPSPACE_EUCLIDEAN; IN_UNIV;
                TOPSPACE_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[BOREL_IN_SUBTOPOLOGY_EQ] THEN
    DISCH_TAC THEN X_GEN_TAC `c:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:real^N->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace top /\
           (if x IN s then (g:A->real^N) x else vec 0) IN c} =
      {x | x IN topspace top INTER s /\ g x IN c} UNION
      (if vec 0 IN c then topspace top DIFF s else {})`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_INTER] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN s` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[IN_DIFF; NOT_IN_EMPTY];
      MATCH_MP_TAC BOREL_IN_UNION THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[BOREL_IN_EMPTY; BOREL_IN_DIFF; BOREL_IN_TOPSPACE]]) in
  let TOPOLOGICAL_GROUP_GENERAL_LINEAR_ADELE = prove
   (`!k:A ring.
       number_field k
       ==> topological_group
            (general_linear_group(adele_ring k)
               :((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)group)
            (general_linear_topology (adele_ring k) (adele_topology k))`,
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[]) in
  let ARCH_GL_INCL_REAL_ENTRY_CONTINUOUS = prove
   (`!(top:B topology) (k:A ring) (w:A->real) (h:B->real^2^2) (i:num) (j:num).
       number_field k /\ w IN real_infinite_places k /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> continuous_map (top,euclideanreal) (\x. (h x)$i$j)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> continuous_map (top,adele_topology k)
            (\x. (arch_gl_incl_at k w
                   ((lambda i j. Cx((h x)$i$j)):complex^2^2))$i$j)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN BETA_TAC THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
          `(lambda i j. Cx(((h:B->real^2^2) x)$i$j)):complex^2^2`]
          ARCH_GL_INCL_REAL_MATRIX) THEN
        ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX] THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_ring; PROD_RING] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PAIR] THEN
        REWRITE_TAC[IN_CROSS] THEN SIMP_TAC[];
        X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
        REPEAT COND_CASES_TAC THEN
        ASM_CASES_TAC `s = infinite_place_embedding k (w:A->real)` THEN
        ASM_REWRITE_TAC[] THEN
        TRY(ASM_CASES_TAC `s = RESTRICTION (ring_carrier k)
                              (cnj o infinite_place_embedding k (w:A->real))`
                                  THEN
            ASM_REWRITE_TAC[]) THEN
        FIRST
         [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
          NO_TAC;
          MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN
          MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN ASM_SIMP_TAC[]]];
      ASM_SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS]
          THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
  let ARCH_GL_INCL_REAL_INV = prove
   (`!(k:A ring) (w:A->real) (a:real^2^2).
       w IN real_infinite_places k /\ invertible a
       ==> ring_matrix_inv (adele_ring k)
            (arch_gl_incl_at k w ((lambda i j. Cx(a$i$j)):complex^2^2)) =
           arch_gl_incl_at k w
            ((lambda i j. Cx((matrix_inv a)$i$j)):complex^2^2)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `G = general_linear_group (adele_ring (k:A ring))
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
    SUBGOAL_THEN
     `!b:real^2^2. invertible b
           ==> arch_gl_incl_at k (w:A->real)
                 ((lambda i j. Cx(b$i$j)):complex^2^2) IN group_carrier G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN
      MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((lambda i j. Cx((b:real^2^2)$i$j)):complex^2^2) =
        ring_mat2 (Cx(b$1$1)) (Cx(b$1$2)) (Cx(b$2$1)) (Cx(b$2$2))`
      SUBST1_TAC THENL
       [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
                 RING_MAT2_COMPONENT];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM CX_SUB;
                  CX_INJ] THEN
      UNDISCH_TAC `invertible(b:real^2^2)` THEN
      REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(b:real^2^2) (c:real^2^2).
        ring_matrix_mul (adele_ring k)
         (arch_gl_incl_at k (w:A->real) ((lambda i j. Cx(b$i$j)):complex^2^2))
         (arch_gl_incl_at k w ((lambda i j. Cx(c$i$j)):complex^2^2)) =
        arch_gl_incl_at k w ((lambda i j. Cx((b ** c)$i$j)):complex^2^2)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[CX_REAL_MATRIX_MUL_2] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_MUL THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_inv (adele_ring (k:A ring)) =
      group_inv (G:((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                   group) /\
      ring_matrix_1 (adele_ring k) = group_id G /\
      group_mul G = ring_matrix_mul (adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `arch_gl_incl_at k (w:A->real)
        ((lambda i j. Cx((mat 1:real^2^2)$i$j)):complex^2^2) = group_id G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_LID_UNIQUE THEN
      EXISTS_TAC `arch_gl_incl_at k (w:A->real)
        ((lambda i j. Cx((mat 1:real^2^2)$i$j)):complex^2^2)` THEN
      ASM_SIMP_TAC[INVERTIBLE_I; MATRIX_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_RINV_EQ; INVERTIBLE_MATRIX_INV; MATRIX_INV]) in
  let ARCH_GL_INCL_REAL_CONTINUOUS_GL = prove
   (`!(k:A ring) (w:A->real).
       number_field k /\ w IN real_infinite_places k
       ==> continuous_map
            (general_linear_topology real_ring euclideanreal,
             general_linear_topology (adele_ring k) (adele_topology k))
            (\a:real^2^2.
               arch_gl_incl_at k w ((lambda i j. Cx(a$i$j)):complex^2^2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!a:real^2^2. a IN group_carrier(general_linear_group real_ring) <=>
                   invertible a`
    ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_REAL_RING;
                  RING_UNIT_REAL_RING_DET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map
                 (general_linear_topology real_ring euclideanreal
                  :(real^2^2)topology,euclideanreal) (\a:real^2^2. a$i$j) /\
                continuous_map
                 (general_linear_topology real_ring euclideanreal
                  :(real^2^2)topology,euclideanreal)
                 (\a:real^2^2. (ring_matrix_inv real_ring a)$i$j)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
      ASM_REWRITE_TAC[DIMINDEX_2; TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_ADELE_TOPOLOGY] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; DIMINDEX_2] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `b:real^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((lambda i j. Cx((b:real^2^2)$i$j)):complex^2^2) =
        ring_mat2 (Cx(b$1$1)) (Cx(b$1$2)) (Cx(b$2$1)) (Cx(b$2$2))`
      SUBST1_TAC THENL
       [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
                 RING_MAT2_COMPONENT];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM CX_SUB;
                  CX_INJ] THEN
      UNDISCH_TAC `invertible(b:real^2^2)` THEN
      REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
        `k:A ring`; `w:A->real`; `\a:real^2^2. a`; `i:num`; `j:num`]
       ARCH_GL_INCL_REAL_ENTRY_CONTINUOUS) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\a:real^2^2. (arch_gl_incl_at k (w:A->real)
          ((lambda i j. Cx((ring_matrix_inv real_ring
              a)$i$j)):complex^2^2))$i$j` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[ARCH_GL_INCL_REAL_INV; RING_MATRIX_INV_REAL_RING];
        MP_TAC(ISPECL
         [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
          `k:A ring`; `w:A->real`; `\a:real^2^2. ring_matrix_inv real_ring a`;
          `i:num`; `j:num`]
         ARCH_GL_INCL_REAL_ENTRY_CONTINUOUS) THEN
        ASM_SIMP_TAC[]]]) in
  let ADELE_GL2_REAL_FINITE_CHART_CONTINUOUS = prove
   (`!(k:A ring) (w:A->real)
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
       number_field k /\ w IN real_infinite_places k /\
       y IN group_carrier(general_linear_group
                           (finite_adele_ring(ring_of_integers k)))
       ==> continuous_map
            (general_linear_topology real_ring euclideanreal,
             general_linear_topology (adele_ring k) (adele_topology k))
            (\a:real^2^2.
               ring_matrix_mul (adele_ring k)
                (arch_gl_incl_at k w ((lambda i j. Cx(a$i$j)):complex^2^2))
                ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                              else ring_0 (infinite_adele_ring k)), y$i$j)
                 :(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM finite_gl_embedding] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) =
      group_mul(general_linear_group (adele_ring k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GENERAL_LINEAR_ADELE;
                 ARCH_GL_INCL_REAL_CONTINUOUS_GL; CONTINUOUS_MAP_CONST;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISJ2_TAC THEN
    MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]) in
  let GL2_REAL_IWASAWA_WINDOW_BOREL = prove
   (`borel_in (general_linear_topology real_ring
       euclideanreal:(real^2^2)topology)
      {a:real^2^2 | a IN group_carrier(general_linear_group real_ring) /\ &0 <
          det(a) /\ &1 / &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <=
          (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 *
          (a)$2$2 <= (a)$2$1 pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\
          det(a) <= &2}`,
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    SUBGOAL_THEN
     `{a:real^2^2 | a IN group_carrier(general_linear_group real_ring) /\ &0 <
         det(a) /\ &1 / &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <=
         (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 *
         (a)$2$2 <= (a)$2$1 pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\ det(a)
         <= &2} =
      {a:real^2^2 | a IN topspace (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) /\ (\a:real^2^2. det a - &1 / &2 *
          (a$2$1 pow 2 + a$2$2 pow 2)) a IN {x:real | x >= &0}} INTER
      {a:real^2^2 | a IN topspace (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) /\ (\a:real^2^2. a$1$1 * a$2$1 +
          a$1$2 * a$2$2) a IN {x:real | x >= &0}} INTER
      {a:real^2^2 | a IN topspace (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) /\ (\a:real^2^2. (a$2$1 pow 2 +
          a$2$2 pow 2) - (a$1$1 * a$2$1 + a$1$2 * a$2$2)) a IN {x:real | x >=
          &0}} INTER
      {a:real^2^2 | a IN topspace (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) /\ (\a:real^2^2. det a) a IN {x:real
          | x >= &1 / &2}} INTER
      {a:real^2^2 | a IN topspace (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) /\ (\a:real^2^2. det a) a IN {x:real
          | x <= &2}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY; real_ge] THEN
      X_GEN_TAC `a:real^2^2` THEN
      ASM_CASES_TAC `(a:real^2^2) IN group_carrier(general_linear_group
          real_ring)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map ((general_linear_topology real_ring
                euclideanreal:(real^2^2)topology),euclideanreal) (\a:real^2^2.
                a$i$j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`real_ring`; `euclideanreal`; `i:num`; `j:num`]
        (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_REWRITE_TAC[DIMINDEX_2; TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES]
          THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_GE;
                REAL_CLOSED_HALFSPACE_LE; DET_2] THEN
    REPEAT(FIRST [MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB;
                  MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD;
                  MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL;
                  MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW] THEN
           TRY CONJ_TAC) THEN
    ASM_SIMP_TAC[ARITH; CONTINUOUS_MAP_REAL_CONST]) in
  let RAT_ADELE_L2_BOX_WINDOW_BOREL = prove
   (`!(w:real->real)
       (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
       (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2->complex).
       w IN real_infinite_places rational_field /\ y IN finite_level_zero
           (ring_of_integers rational_field) (ring_carrier(ring_of_integers
           rational_field)) /\
       borel_measurable_map (subtopology (general_linear_topology (adele_ring
           rational_field) (adele_topology rational_field))
           (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
           (&2)),euclidean) f
       ==> borel_measurable_map (general_linear_topology real_ring
           euclideanreal,euclidean) (lift o (\a:real^2^2. if &0 < det(a) /\ &1 /
           &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <= (a)$1$1 *
           (a)$2$1 + (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2
           <= (a)$2$1 pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\ det(a) <= &2
           then norm((f:(((real->complex)->complex)#((real->bool)->(num->real->
           bool)#(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul
           (adele_ring rational_field) (arch_gl_incl_at rational_field
           (w:real->real) ((lambda i j. Cx((a)$i$j)):complex^2^2)) ((lambda i j.
           (if i = j then ring_1 (infinite_adele_ring rational_field) else
           ring_0 (infinite_adele_ring rational_field)),
           (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
           $i$j) :(((real->complex)->complex)#((real->bool)->(num->real->bool)
           #(num->real->bool)->bool))^2^2))) pow 2 else &0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
        `(y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) IN
        group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        rational_field)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers rational_field`;
                     `ring_carrier(ring_of_integers rational_field)`]
        FINITE_LEVEL_ZERO_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN
      DISCH_THEN(MP_TAC o ISPEC
          `y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2` o
          CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                ^2^2)$i$j IN ring_carrier(finite_adele_ring(ring_of_integers
                rational_field))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) IN
         group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
         rational_field)))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]
          THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:real^2^2. a IN group_carrier(general_linear_group real_ring) /\ &0 <
         det(a) /\ &1 / &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <=
         (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 *
         (a)$2$2 <= (a)$2$1 pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\ det(a)
         <= &2 ==> ring_matrix_mul (adele_ring rational_field) (arch_gl_incl_at
         rational_field (w:real->real) ((lambda i j. Cx((a)$i$j)):complex^2^2))
         ((lambda i j. (if i = j then ring_1 (infinite_adele_ring
         rational_field) else ring_0 (infinite_adele_ring rational_field)),
         (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
         :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2) IN centre_cut_siegel_set rational_field (&1 /
         &2) (&1) (&1 / &2) (&2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `~(det(a:real^2^2) = &0)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RAT_CENTRE_CUT_SIEGEL_SET_OF_REAL_PART THEN
      EXISTS_TAC `a:real^2^2` THEN
      MP_TAC(ISPECL [`w:real->real`; `a:real^2^2`;
          `y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2`]
        RAT_ARCH_FIN_MATRIX_PARTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix_map]) THEN
      ASM_SIMP_TAC[ADELE_GL2_REAL_FINITE_CHART_IN_GL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_EQ THEN
    EXISTS_TAC `\a:real^2^2. if a IN {a:real^2^2 | a IN
        group_carrier(general_linear_group real_ring) /\ &0 < det(a) /\ &1 / &2
        * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\ &0 <= (a)$1$1 * (a)$2$1 +
        (a)$1$2 * (a)$2$2 /\ (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 <= (a)$2$1
        pow 2 + (a)$2$2 pow 2 /\ &1 / &2 <= det(a) /\ det(a) <= &2} then
        lift(norm((f:(((real->complex)->complex)#((real->bool)->(num->real->
        bool)#(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul
        (adele_ring rational_field) (arch_gl_incl_at rational_field
        (w:real->real) ((lambda i j. Cx((a)$i$j)):complex^2^2)) ((lambda i j.
        (if i = j then ring_1 (infinite_adele_ring rational_field) else ring_0
        (infinite_adele_ring rational_field)),
        (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
        :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2))) pow 2) else vec 0` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_DEF; IN_ELIM_THM] THEN
      BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_CASES_EUCLIDEAN THEN
    REWRITE_TAC[GL2_REAL_IWASAWA_WINDOW_BOREL] THEN
    SUBGOAL_THEN
     `(\a:real^2^2.
         lift(norm((f:(((real->complex)->complex)#((real->bool)->(num->real->
         bool)#(num->real->bool)->bool))^2^2->complex)(ring_matrix_mul
         (adele_ring rational_field) (arch_gl_incl_at rational_field
         (w:real->real) ((lambda i j. Cx((a)$i$j)):complex^2^2)) ((lambda i j.
         (if i = j then ring_1 (infinite_adele_ring rational_field) else ring_0
         (infinite_adele_ring rational_field)),
         (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
         :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2))) pow 2)) =
      (\z:complex. lift(norm z pow 2)) o
          (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool))^2^2->complex) o (\a:real^2^2. ring_matrix_mul
          (adele_ring rational_field) (arch_gl_incl_at rational_field
          (w:real->real) ((lambda i j. Cx((a)$i$j)):complex^2^2)) ((lambda i j.
          (if i = j then ring_1 (infinite_adele_ring rational_field) else ring_0
          (infinite_adele_ring rational_field)),
          (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
          :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool))^2^2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(complex)topology` THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `subtopology (general_linear_topology (adele_ring
          rational_field) (adele_topology rational_field))
          (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))`
          THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        MATCH_MP_TAC ADELE_GL2_REAL_FINITE_CHART_CONTINUOUS THEN
        ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                    IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MP_TAC(ISPECL [`\z:complex. lift(norm z pow 2)`; `(:complex)`]
        CONTINUOUS_MAP_EUCLIDEAN) THEN
      REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM]]) in
  let HAAR_MEASURE_OPEN_COMPACT_INDICATOR = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (u:A->bool).
       haar_measure G top m /\ open_in top u /\ compact_in top u /\
       ~(u = {})
       ==> borel_measurable_map (top,euclidean)
             (lift o (\x:A. if x IN u then &1 else &0)) /\
           (!x:A. (&0:real) <= (\x:A. if x IN u then &1 else &0) x) /\
           measure_real_integrable m (\x:A. if x IN u then &1 else &0) /\
           &0 < measure_real_integral m (\x:A. if x IN u then &1 else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`; `&1:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_EQ THEN
      EXISTS_TAC `\x:A. if x IN u then (\x:A. lift(&1)) x else vec 0` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_CASES_EUCLIDEAN THEN
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]];
      GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `u:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
      ASM_REWRITE_TAC[measure_null] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`] MEASURE_VALUE_POS) THEN
      REAL_ARITH_TAC]) in
  let ADIC_COMPLETION_IDEAL_IMAGE_EQ_CARRIER = prove
   (`!(r:A ring) (P:A->bool) (n:A->bool).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ring_ideal r n /\ ~(n SUBSET P)
          ==> ideal_generated (adic_completion_ring r P)
                (IMAGE (adic_completion_ring_map r P) n) =
              ring_carrier(adic_completion_ring r P)`,
    (* FLT/automorphic.ml *)
    ACCEPT_TAC DEDEKIND_ADIC_COMPLETION_COPRIME_IDEAL) in
  let OPEN_IN_FINITE_ADELE_IDEAL_BALL = prove
   (`!(r:A ring) (n:A->bool).
          dedekind_domain r /\ ring_ideal r n /\ ~(n = {ring_0 r})
          ==> open_in (finite_adele_topology r) (finite_adele_ideal_ball r n)`,
    REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `finite_adele_ideal_ball (r:A ring) (n:A->bool) =
        cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ideal_generated (adic_completion_ring r P)
                      (IMAGE (adic_completion_ring_map r P) n)))`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN
        X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        REWRITE_TAC[finite_adele_ideal_ball; cartesian_product; IN_ELIM_THM;
                    BETA_THM] THEN
        MATCH_MP_TAC(TAUT `(c ==> (a <=> b)) ==> (a /\ c <=> b /\ c)`) THEN
        DISCH_TAC THEN EQ_TAC THENL
         [REWRITE_TAC[FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM] THEN
          SIMP_TAC[];
          DISCH_TAC THEN
          MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
          REWRITE_TAC[subring_of; SUBSET] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
          REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM;
                      BETA_THM] THEN
          ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(SET_RULE
           `(s:B->bool) SUBSET t ==> (y:B) IN s ==> y IN t`) THEN
          MATCH_MP_TAC IMAGE_SUBSET THEN
          MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
        REWRITE_TAC[finite_adele_topology] THEN
        MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
        ASM_SIMP_TAC[IN_ELIM_THM; OPEN_IN_ADIC_COMPLETION_FIELD_IDEAL] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                         (n:A->bool) SUBSET P}` THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[DEDEKIND_IDEAL_FACTORIZATION];
          GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `P:A->bool` THEN
          CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
          ASM_CASES_TAC `(n:A->bool) SUBSET P` THEN ASM_REWRITE_TAC[] THENL
          [MESON_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `n:A->bool`]
            ADIC_COMPLETION_IDEAL_IMAGE_EQ_CARRIER) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
          ASM_REWRITE_TAC[]]]) in
  let OPEN_IN_FINITE_LEVEL_ONE = prove
   (`!(r:A ring) (n:A->bool).
          dedekind_domain r /\ ring_ideal r n /\ ~(n = {ring_0 r})
          ==> open_in (general_linear_topology (finite_adele_ring r)
                         (finite_adele_topology r))
                      (finite_level_one r n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `r:A ring` TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `topspace(finite_adele_topology r) =
      ring_carrier(finite_adele_ring (r:A ring))`
    ASSUME_TAC THENL [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
    MP_TAC(ISPEC `r:A ring` OPEN_IN_INTEGRAL_FINITE_ADELES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:A->bool`] OPEN_IN_FINITE_ADELE_IDEAL_BALL)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC OPEN_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    EXISTS_TAC
     `\i j. if i = 2 /\ j = 1
            then integral_finite_adeles (r:A ring) INTER
                 finite_adele_ideal_ball r n
            else if i = 2 /\ j = 2
            then {x | x IN integral_finite_adeles r /\
                      ring_sub (finite_adele_ring r) x
                       (ring_1 (finite_adele_ring r)) IN
                      finite_adele_ideal_ball r n}
            else integral_finite_adeles r` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[OPEN_IN_INTER] THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE_GEN THEN
      EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; RING_1];
      X_GEN_TAC `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2` THEN
      REWRITE_TAC[finite_level_one; finite_level_one_matrix;
                  finite_level_zero_matrix; IN_ELIM_THM] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      CONV_TAC TAUT]) in
  let CLOSED_IN_FINITE_ADELE_IDEAL_BALL = prove
   (`!(r:A ring) (n:A->bool).
       dedekind_domain r /\ ring_ideal r n
       ==> closed_in (finite_adele_topology r) (finite_adele_ideal_ball r n)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `finite_adele_ideal_ball (r:A ring) (n:A->bool) =
      cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
       (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ideal_generated (adic_completion_ring r P)
                    (IMAGE (adic_completion_ring_map r P) n)))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      REWRITE_TAC[finite_adele_ideal_ball; cartesian_product; IN_ELIM_THM;
                  BETA_THM] THEN
      MATCH_MP_TAC(TAUT `(c ==> (a <=> b)) ==> (a /\ c <=> b /\ c)`) THEN
      DISCH_TAC THEN EQ_TAC THENL
       [REWRITE_TAC[FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM] THEN
        SIMP_TAC[];
        DISCH_TAC THEN
        MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
        REWRITE_TAC[subring_of; SUBSET] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM;
                    BETA_THM] THEN
        ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE
         `(s:B->bool) SUBSET t ==> (y:B) IN s ==> y IN t`) THEN
        MATCH_MP_TAC IMAGE_SUBSET THEN
        MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
      REWRITE_TAC[finite_adele_topology] THEN
      MATCH_MP_TAC CLOSED_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
      ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY; BETA_THM;
                   CLOSED_IN_ADIC_COMPLETION_FIELD_IDEAL; IMAGE_SUBSET;
                   RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED;
                   EMPTY_GSPEC; FINITE_EMPTY]]) in
  let COMPACT_IN_FINITE_LEVEL_ONE = prove
   (`!(r:A ring) (n:A->bool).
          dedekind_domain r /\
          (!P. prime_ideal r P /\ ~(P = {ring_0 r})
               ==> FINITE(ring_carrier(quotient_ring r P))) /\
          ring_ideal r n
          ==> compact_in (general_linear_topology (finite_adele_ring r)
                            (finite_adele_topology r))
                         (finite_level_one r n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `r:A ring` TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `topspace(finite_adele_topology r) =
      ring_carrier(finite_adele_ring (r:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    MP_TAC(ISPEC `r:A ring` CLOSED_IN_INTEGRAL_FINITE_ADELES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:A->bool`]
      CLOSED_IN_FINITE_ADELE_IDEAL_BALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `{g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 |
       g IN group_carrier(general_linear_group(finite_adele_ring r)) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> g$i$j IN integral_finite_adeles r /\
                 (ring_matrix_inv (finite_adele_ring r) g)$i$j IN
                 integral_finite_adeles r}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
                   COMPACT_IN_INTEGRAL_FINITE_ADELES];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; finite_level_one;
                  finite_level_one_matrix; finite_level_zero_matrix;
                  DIMINDEX_2] THEN
      MESON_TAC[];
      MATCH_MP_TAC CLOSED_IN_GENERAL_LINEAR_ENTRIES_IN THEN
      EXISTS_TAC
       `\i j. if i = 2 /\ j = 1
              then integral_finite_adeles (r:A ring) INTER
                   finite_adele_ideal_ball r n
              else if i = 2 /\ j = 2
              then {x | x IN integral_finite_adeles r /\
                        ring_sub (finite_adele_ring r) x
                         (ring_1 (finite_adele_ring r)) IN
                        finite_adele_ideal_ball r n}
              else integral_finite_adeles r` THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[CLOSED_IN_INTER] THEN
        MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE_GEN THEN
        EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; RING_1];
        X_GEN_TAC `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2` THEN
        REWRITE_TAC[finite_level_one; finite_level_one_matrix;
                    finite_level_zero_matrix; IN_ELIM_THM] THEN
        REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
        CONV_TAC TAUT]]) in
  let TOPOLOGICAL_GROUP_GENERAL_LINEAR_FINITE_ADELE = prove
   (`!r:A ring.
          dedekind_domain r
          ==> topological_group
               (general_linear_group(finite_adele_ring r)
                :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group)
               (general_linear_topology (finite_adele_ring r)
                  (finite_adele_topology r))`,
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[]) in
  let FINITE_LEVEL_ONE_COSET_OPEN_COMPACT = prove
   (`!(r:A ring) (n:A->bool)
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
          dedekind_domain r /\
          (!P. prime_ideal r P /\ ~(P = {ring_0 r})
               ==> FINITE(ring_carrier(quotient_ring r P))) /\
          ring_ideal r n /\ ~(n = {ring_0 r}) /\
          y IN group_carrier(general_linear_group(finite_adele_ring r))
          ==> open_in (general_linear_topology (finite_adele_ring r)
                         (finite_adele_topology r))
                      (left_coset (general_linear_group(finite_adele_ring r)) y
                         (finite_level_one r n)) /\
              compact_in (general_linear_topology (finite_adele_ring r)
                            (finite_adele_topology r))
                         (left_coset (general_linear_group(finite_adele_ring r))
                            y (finite_level_one r n)) /\
              ~(left_coset (general_linear_group(finite_adele_ring r)) y
                  (finite_level_one r n) = {})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `r:A ring` TOPOLOGICAL_GROUP_GENERAL_LINEAR_FINITE_ADELE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(finite_adele_ring r)
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
        `general_linear_topology (finite_adele_ring r)
           (finite_adele_topology (r:A ring))
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
        `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
        `finite_level_one (r:A ring) n`]
       OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[OPEN_IN_FINITE_LEVEL_ONE]; SIMP_TAC[]];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `general_linear_topology (finite_adele_ring r)
                    (finite_adele_topology (r:A ring))
                  :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                   topology` THEN
      ASM_SIMP_TAC[COMPACT_IN_FINITE_LEVEL_ONE] THEN
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MP_TAC(ISPECL
       [`general_linear_group(finite_adele_ring r)
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
        `general_linear_topology (finite_adele_ring r)
           (finite_adele_topology (r:A ring))
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
        `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
       TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC LEFT_COSET_NONEMPTY THEN
      REWRITE_TAC[FINITE_LEVEL_ONE_SUBGROUP]]) in
  let NUMBER_FIELD_FINITE_LEVEL_ONE_COSET_INDICATOR = prove
   (`!(k:A ring)
      (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)measure_space)
      (n:A->bool) (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
          number_field k /\
          haar_measure
           (general_linear_group(finite_adele_ring(ring_of_integers k)))
           (general_linear_topology (finite_adele_ring(ring_of_integers k))
              (finite_adele_topology(ring_of_integers k))) mf /\
          ring_ideal (ring_of_integers k) n /\ ~(n = {ring_0 k}) /\
          y IN group_carrier
                (general_linear_group(finite_adele_ring(ring_of_integers k)))
          ==> borel_measurable_map
               (general_linear_topology (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k)),euclidean)
               (lift o (\x. if x IN left_coset
                              (general_linear_group
                              (finite_adele_ring(ring_of_integers k))) y
                              (finite_level_one (ring_of_integers k) n)
                            then &1 else &0)) /\
              (!x. (&0:real) <= (\x. if x IN left_coset
                              (general_linear_group
                              (finite_adele_ring(ring_of_integers k))) y
                              (finite_level_one (ring_of_integers k) n)
                              then &1 else &0) x) /\
              measure_real_integrable mf
               (\x. if x IN left_coset
                             (general_linear_group
                              (finite_adele_ring(ring_of_integers k))) y
                             (finite_level_one (ring_of_integers k) n)
                    then &1 else &0) /\
              &0 < measure_real_integral mf
               (\x. if x IN left_coset
                             (general_linear_group
                              (finite_adele_ring(ring_of_integers k))) y
                             (finite_level_one (ring_of_integers k) n)
                    then &1 else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_OPEN_COMPACT_INDICATOR THEN
    EXISTS_TAC
     `general_linear_group(finite_adele_ring(ring_of_integers(k:A ring)))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_LEVEL_ONE_COSET_OPEN_COMPACT THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]) in
  let RAT_ADELE_GL2_ARCH_FIN_DECOMP = prove
   (`!(w:real->real)
      (g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2).
       w IN real_infinite_places rational_field /\
       ring_matrix (adele_ring rational_field) g
       ==> ring_matrix_mul (adele_ring rational_field)
            (arch_gl_incl_at rational_field w
              ((lambda i j. Cx((ring_matrix_map
                 (\z:(real->complex)->complex.
                    Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
                 (ring_matrix_map FST g))$i$j)):complex^2^2))
            (finite_gl_embedding rational_field (ring_matrix_map SND g)) = g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `infinite_place_embedding rational_field w =
      RESTRICTION (ring_carrier rational_field) Cx`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `rational_field`
         INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS) THEN
      REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; IN_SING] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(z:(real->complex)->complex) (f:(real->complex)->complex).
        z IN ring_carrier(infinite_adele_ring rational_field) /\
        f(RESTRICTION (ring_carrier rational_field) Cx) =
        Cx(Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
        ==> RESTRICTION (complex_embeddings rational_field) f = z`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `Im(z(RESTRICTION (ring_carrier rational_field) Cx)) = &0`
      ASSUME_TAC THENL
       [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring rational_field)` THEN
        REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier rational_field) Cx`
          o CONJUNCT2) THEN
        REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; IN_SING] THEN
        SUBGOAL_THEN
         `RESTRICTION (ring_carrier rational_field)
           (cnj o RESTRICTION (ring_carrier rational_field) Cx) =
          RESTRICTION (ring_carrier rational_field) Cx`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[CNJ_CX];
          DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[GSYM REAL_CNJ; real]];
        ALL_TAC] THEN
      UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring rational_field)` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                  EXTENSIONAL; RAT_COMPLEX_EMBEDDINGS_SING; IN_SING] THEN
      STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `s:real->complex` THEN REWRITE_TAC[RESTRICTION; IN_SING] THEN
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX];
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(M:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) N.
        ring_matrix_map FST M = ring_matrix_map FST N /\
        ring_matrix_map SND M = ring_matrix_map SND N ==> M = N`
    MATCH_MP_TAC THENL
     [REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
      SMT_TAC[PAIR; PAIR_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(adele_ring rational_field,infinite_adele_ring
         rational_field)
        (FST:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
            real->bool)->bool)
             ->(real->complex)->complex) /\
      ring_homomorphism(adele_ring rational_field,
                        finite_adele_ring(ring_of_integers rational_field))
        (SND:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
            real->bool)->bool)
             ->(real->bool)->(num->real->bool)#(num->real->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    ABBREV_TAC
     `a = ring_matrix_map
           (\z:(real->complex)->complex.
              Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
           (ring_matrix_map FST
             (g:(((real->complex)->complex)#
                 ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
                     )` THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring rational_field)
        (arch_gl_incl_at rational_field (w:real->real)
          ((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (finite_adele_ring(ring_of_integers rational_field))
        (ring_matrix_map SND
          (g:(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring rational_field)
        (finite_gl_embedding rational_field
          (ring_matrix_map SND
            (g:(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)))
                   `
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_matrix (finite_adele_ring(ring_of_integers rational_field))
        (ring_matrix_map SND
          (g:(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))`
                   THEN
      REWRITE_TAC[ring_matrix; finite_gl_embedding; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      REPEAT STRIP_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`adele_ring rational_field`; `infinite_adele_ring
        rational_field`;
      `FST:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool)->(real->complex)->complex`;
      `(arch_gl_incl_at rational_field (w:real->real) ((lambda i j.
          Cx((a:real^2^2)$i$j)):complex^2^2))`;
      `(finite_gl_embedding rational_field (ring_matrix_map SND
          (g:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool))^2^2)))`] RING_MATRIX_MAP_MUL) THEN
    MP_TAC(ISPECL [`adele_ring rational_field`;
      `finite_adele_ring(ring_of_integers rational_field)`;
      `SND:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool)->(real->bool)->(num->real->bool)#(num->real->bool)
          ->bool`;
      `(arch_gl_incl_at rational_field (w:real->real) ((lambda i j.
          Cx((a:real^2^2)$i$j)):complex^2^2))`;
      `(finite_gl_embedding rational_field (ring_matrix_map SND
          (g:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool))^2^2)))`] RING_MATRIX_MAP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix (infinite_adele_ring rational_field)
         (ring_matrix_map FST
           (arch_gl_incl_at rational_field (w:real->real)
             ((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_RID] THEN
      SUBGOAL_THEN
       `ring_matrix (infinite_adele_ring rational_field)
         (ring_matrix_map FST
           (g:(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))`
      MP_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "a" THEN
      REWRITE_TAC[ring_matrix; ring_matrix_map; arch_gl_incl_at; DIMINDEX_2]
          THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH];
      SUBGOAL_THEN
       `ring_matrix_map SND
         (arch_gl_incl_at rational_field (w:real->real)
           ((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2)) =
        ring_matrix_1 (finite_adele_ring(ring_of_integers rational_field))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_matrix_map; ring_matrix_1; arch_gl_incl_at] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH];
        ASM_SIMP_TAC[RING_MATRIX_MUL_LID]]]) in
  let RAT_ADELE_LEVEL_COSET_CHART_EQ = prove
   (`!(w:real->real)
      (f:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2->
              complex)
      (L:real->bool)
      (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
      (g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2).
       w IN real_infinite_places rational_field /\
       (!g x. g IN group_carrier(general_linear_group(adele_ring
           rational_field)) /\
              x IN adelic_level_one rational_field L INTER
                   {g | g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
                        ((lambda i j.
                            FST(g$i$j)):((real->complex)->complex)^2^2) =
                        ring_mat2 (ring_1(infinite_adele_ring rational_field))
                          (ring_0(infinite_adele_ring rational_field))
                          (ring_0(infinite_adele_ring rational_field))
                          (ring_1(infinite_adele_ring rational_field))}
              ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
       y IN group_carrier(general_linear_group
                           (finite_adele_ring(ring_of_integers rational_field)))
                               /\
       g IN group_carrier(general_linear_group(adele_ring rational_field)) /\
       ~(det(ring_matrix_map
              (\z:(real->complex)->complex.
                 Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
              (ring_matrix_map FST g)) = &0) /\
       ring_matrix_map SND g IN
         left_coset (general_linear_group
                      (finite_adele_ring(ring_of_integers rational_field))) y
           (finite_level_one (ring_of_integers rational_field) L)
       ==> f g =
           f(ring_matrix_mul (adele_ring rational_field)
              (arch_gl_incl_at rational_field w
                ((lambda i j. Cx((ring_matrix_map
                   (\z:(real->complex)->complex.
                      Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
                   (ring_matrix_map FST g))$i$j)):complex^2^2))
              ((lambda i j. (if i = j then ring_1 (infinite_adele_ring
                  rational_field)
                             else ring_0 (infinite_adele_ring rational_field)),
                            y$i$j)
               :(((real->complex)->complex)#
                 ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
                     )`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM finite_gl_embedding]
        THEN
    MP_TAC(ISPECL [`w:real->real`; `g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2`]
      RAT_ADELE_GL2_ARCH_FIN_DECOMP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `(g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring rational_field))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `a = ring_matrix_map
           (\z:(real->complex)->complex.
              Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
           (ring_matrix_map FST
             (g:(((real->complex)->complex)#
                 ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
                     )` THEN
    UNDISCH_TAC
     `ring_matrix_map SND
       (g:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) IN
      left_coset (general_linear_group
                   (finite_adele_ring(ring_of_integers rational_field))) y
        (finite_level_one (ring_of_integers rational_field) L)` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `u:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2`
     STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) IN
         group_carrier(general_linear_group
                          (finite_adele_ring(ring_of_integers rational_field)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(u:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) IN
           finite_level_one (ring_of_integers rational_field) (L:real->bool)`
           THEN
      REWRITE_TAC[finite_level_one; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `arch_gl_incl_at rational_field (w:real->real)
        ((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2) IN
      group_carrier(general_linear_group(adele_ring rational_field))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((lambda i j. Cx((a:real^2^2)$i$j)):complex^2^2) =
        ring_mat2 (Cx(a$1$1)) (Cx(a$1$2)) (Cx(a$2$1)) (Cx(a$2$2))`
      SUBST1_TAC THENL
       [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
                 RING_MAT2_COMPONENT];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM CX_SUB;
                  CX_INJ] THEN
      UNDISCH_TAC `~(det(a:real^2^2) = &0)` THEN REWRITE_TAC[DET_2];
      ALL_TAC] THEN
    MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `rational_field` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring rational_field) =
      group_mul(general_linear_group (adele_ring rational_field)
        :((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)group)
               `
    SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[finite_gl_embedding] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
               RING_MAT2_COMPONENT]]) in
  let MEASURE_LP2_RESTRICT_CASES_INTEGRABLE = prove
   (`!(m:A measure_space) (d:A->bool) (e:A->bool) (f:A->real^N).
       d IN measure_sets m /\ e IN measure_sets m /\ e SUBSET d /\
       f IN measure_lp (restrict_measure m d) (&2)
       ==> measure_real_integrable m
             (\x. if x IN e then norm(f x) pow 2 else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `d:A->bool`;
      `\x:A. if x IN e then norm((f:A->real^N) x) pow 2 else &0`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\x:A. if x IN d then (if x IN e then norm((f:A->real^N) x) pow 2 else &0)
            else &0) =
      (\x. if x IN e then norm(f x) pow 2 else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN e` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    UNDISCH_TAC `(f:A->real^N) IN measure_lp (restrict_measure m d) (&2)` THEN
    REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) d`;
      `\x:A. if x IN e then norm((f:A->real^N) x) pow 2 else &0`;
      `\x:A. norm((f:A->real^N) x) rpow &2`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `lift o (\x:A. norm((f:A->real^N) x) pow 2) =
        (\z:real^N. lift(norm z pow 2)) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID];
      REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_POW] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL; REAL_LE_POW_2]]) in
  let RAT_INFINITE_ADELE_RE_EVAL = prove
   (`ring_homomorphism(infinite_adele_ring rational_field,real_ring)
       (\z:(real->complex)->complex.
          Re(z(RESTRICTION (ring_carrier rational_field) Cx))) /\
     continuous_map (infinite_adele_topology rational_field,euclideanreal)
       (\z:(real->complex)->complex.
          Re(z(RESTRICTION (ring_carrier rational_field) Cx)))`,
    SUBGOAL_THEN
     `!z:(real->complex)->complex.
        z IN ring_carrier(infinite_adele_ring rational_field)
        ==> Im(z(RESTRICTION (ring_carrier rational_field) Cx)) = &0`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier rational_field) Cx`
        o CONJUNCT2) THEN
      REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; IN_SING] THEN
      SUBGOAL_THEN
       `RESTRICTION (ring_carrier rational_field)
         (cnj o RESTRICTION (ring_carrier rational_field) Cx) =
        RESTRICTION (ring_carrier rational_field) Cx`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[CNJ_CX];
        DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[GSYM REAL_CNJ; real]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET; IN_UNIV;
                  FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION;
                  RAT_COMPLEX_EMBEDDINGS_SING; IN_SING; RE_CX] THEN
      REWRITE_TAC[RE_ADD; RE_NEG; complex_mul; RE] THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO];
      SUBGOAL_THEN
       `(\z:(real->complex)->complex.
           Re(z(RESTRICTION (ring_carrier rational_field) Cx))) =
        Re o (\z. z(RESTRICTION (ring_carrier rational_field) Cx))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(complex)topology` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN
        REWRITE_TAC[RAT_COMPLEX_EMBEDDINGS_SING; IN_SING];
        MP_TAC(ISPECL [`euclidean:(complex)topology`; `\z:complex. z`]
          CONTINUOUS_MAP_COMPONENTWISE_REAL) THEN
        REWRITE_TAC[CONTINUOUS_MAP_ID; DIMINDEX_2] THEN
        DISCH_THEN(MP_TAC o SPEC `1`) THEN
        REWRITE_TAC[ARITH; GSYM RE_DEF; ETA_AX]]]) in
  let RAT_ADELE_GL2_PARTS_CONTINUOUS = prove
   (`continuous_map
      (general_linear_topology (adele_ring rational_field)
         (adele_topology rational_field)
        :((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
               topology,
       general_linear_topology real_ring euclideanreal)
      (\g. ring_matrix_map
             (\z:(real->complex)->complex.
                Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
             (ring_matrix_map FST g)) /\
     continuous_map
      (general_linear_topology (adele_ring rational_field)
         (adele_topology rational_field)
        :((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
               topology,
       general_linear_topology
         (finite_adele_ring (ring_of_integers rational_field))
         (finite_adele_topology (ring_of_integers rational_field)))
      (ring_matrix_map SND)`,
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\g:(((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2.
           ring_matrix_map
             (\z:(real->complex)->complex.
                Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
             (ring_matrix_map FST g)) =
        ring_matrix_map
         ((\z:(real->complex)->complex.
             Re(z(RESTRICTION (ring_carrier rational_field) Cx))) o FST)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ring_matrix_map; o_THM] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA];
        ALL_TAC] THEN
      MATCH_MP_TAC GENERAL_LINEAR_TOPOLOGY_CONTINUOUS_MATRIX_MAP THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `infinite_adele_ring rational_field` THEN
        REWRITE_TAC[RAT_INFINITE_ADELE_RE_EVAL] THEN
        REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `infinite_adele_topology rational_field` THEN
        REWRITE_TAC[RAT_INFINITE_ADELE_RE_EVAL] THEN
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
        SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
        REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES]];
      MATCH_MP_TAC GENERAL_LINEAR_TOPOLOGY_CONTINUOUS_MATRIX_MAP THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
        SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
        SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                  NUMBER_FIELD_RATIONAL_FIELD_COMPAT]]]) in
  let FINITE_LEVEL_ZERO_MONO = prove
   (`!(r:A ring) (n:A->bool) (n':A->bool).
       n SUBSET n' ==> finite_level_zero r n SUBSET finite_level_zero r n'`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `finite_adele_ideal_ball (r:A ring) n SUBSET finite_adele_ideal_ball r n'`
    MP_TAC THENL
     [REWRITE_TAC[finite_adele_ideal_ball; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `s SUBSET t ==> (x:B) IN IMAGE (f:C->B) s ==> x IN IMAGE f t`) THEN
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN ASM_SIMP_TAC[IMAGE_SUBSET];
      REWRITE_TAC[SUBSET; finite_level_zero; finite_level_zero_matrix;
                  IN_ELIM_THM] THEN
      MESON_TAC[]]) in
  let FINITE_LEVEL_ONE_COSET_IN_LEVEL_ZERO = prove
   (`!(r:A ring) (n:A->bool)
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) x.
       ring_ideal r n /\ y IN finite_level_zero r (ring_carrier r) /\
       x IN left_coset (general_linear_group(finite_adele_ring r)) y
              (finite_level_one r n)
       ==> x IN finite_level_zero r (ring_carrier r)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN
        `u:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`
        STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
      finite_level_zero r (ring_carrier r)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `n:A->bool`; `ring_carrier r:A->bool`]
        FINITE_LEVEL_ZERO_MONO) THEN
      MP_TAC(ISPECL [`r:A ring`; `n:A->bool`] FINITE_LEVEL_ONE_SUBSET) THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r:A->bool`]
      FINITE_LEVEL_ZERO_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[]) in
  let RAT_LEVEL_COSET_WINDOW_IN_SIEGEL_SET = prove
   (`!(L:real->bool)
      (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
      (g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
      (a:real^2^2).
       ring_ideal (ring_of_integers rational_field) L /\
       y IN finite_level_zero (ring_of_integers rational_field)
              (ring_carrier(ring_of_integers rational_field)) /\
       g IN group_carrier(general_linear_group(adele_ring rational_field)) /\
       ring_matrix_map SND g IN
         left_coset (general_linear_group
                      (finite_adele_ring(ring_of_integers rational_field))) y
           (finite_level_one (ring_of_integers rational_field) L) /\
       ring_matrix_map
        (\z:(real->complex)->complex.
           Re(z(RESTRICTION (ring_carrier rational_field) Cx)))
        (ring_matrix_map FST g) = a /\
       &0 < det(a) /\
       &1 / &2 * ((a)$2$1 pow 2 + (a)$2$2 pow 2) <= det(a) /\
       &0 <= (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 /\
       (a)$1$1 * (a)$2$1 + (a)$1$2 * (a)$2$2 <= (a)$2$1 pow 2 + (a)$2$2 pow 2 /\
       &1 / &2 <= det(a) /\ det(a) <= &2
       ==> g IN centre_cut_siegel_set rational_field (&1 / &2) (&1)
                  (&1 / &2) (&2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RAT_CENTRE_CUT_SIEGEL_SET_OF_REAL_PART THEN
    EXISTS_TAC `a:real^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `((lambda i j. SND((g:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)$i$j))
         :((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) =
        ring_matrix_map SND g`
      SUBST1_TAC THENL [REWRITE_TAC[ring_matrix_map]; ALL_TAC] THEN
      MATCH_MP_TAC FINITE_LEVEL_ONE_COSET_IN_LEVEL_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`L:real->bool`;
        `y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`;
                   REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
      ASM_REAL_ARITH_TAC]) in
  let RAT_ADELE_L2_BOX_SPLIT_INTEGRAND_INTEGRABLE = prove
   (`!(m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2)
     measure_space)
     (mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
     measure_space) (w:real->real) (L:real->bool)
     (y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2))
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex).
     haar_measure (general_linear_group (adele_ring rational_field))
     (general_linear_topology (adele_ring rational_field) (adele_topology
     rational_field))
     (m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)
     measure_space) /\ haar_measure (general_linear_group (finite_adele_ring
     (ring_of_integers rational_field))) (general_linear_topology
     (finite_adele_ring (ring_of_integers rational_field))
     (finite_adele_topology (ring_of_integers rational_field)))
     (mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
     measure_space) /\ w IN real_infinite_places rational_field /\ ring_ideal
     (ring_of_integers rational_field) L /\ ~(L = {ring_0 rational_field}) /\
     (!g x. g IN group_carrier(general_linear_group(adele_ring
     rational_field)) /\ x IN adelic_level_one rational_field L INTER {g | g
     IN group_carrier(general_linear_group (adele_ring rational_field)) /\
     ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) = ring_mat2
     (ring_1(infinite_adele_ring rational_field)) (ring_0(infinite_adele_ring
     rational_field)) (ring_0(infinite_adele_ring rational_field))
     (ring_1(infinite_adele_ring rational_field))} ==> f(ring_matrix_mul
     (adele_ring rational_field) g x) = f g) /\ y IN finite_level_zero
     (ring_of_integers rational_field) (ring_carrier(ring_of_integers
     rational_field)) /\ (centre_cut_siegel_set rational_field (&1 / &2) (&1)
     (&1 / &2) (&2)) IN measure_sets m /\
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex)
     IN measure_lp (restrict_measure m (centre_cut_siegel_set rational_field
     (&1 / &2) (&1) (&1 / &2) (&2))) (&2) /\ borel_measurable_map (subtopology
     (general_linear_topology (adele_ring rational_field) (adele_topology
     rational_field)) (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1
     / &2) (&2)),euclidean)
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex)
     ==> measure_real_integrable m
     (\g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2).
     (if &0 < det((ring_matrix_map (\z:(real->complex)->complex.
     Re(z(RESTRICTION (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))
     /\ &1 / &2 * (((ring_matrix_map (\z:(real->complex)->complex.
     Re(z(RESTRICTION (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1
     pow 2 + ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2
     pow 2) <= det((ring_matrix_map (\z:(real->complex)->complex.
     Re(z(RESTRICTION (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))
     /\ &0 <= ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$1
     * ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1
     + ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$2
     * ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2
     /\ ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$1
     * ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1
     + ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$2
     * ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2
     <= ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1
     pow 2 + ((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2
     pow 2 /\ &1 / &2 <= det((ring_matrix_map (\z:(real->complex)->complex.
     Re(z(RESTRICTION (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))
     /\ det((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
     (ring_carrier rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))
     <= &2 then
     norm((f:((((real->complex)->complex)#((real->bool)->(num->real->bool)
         #(num->real->bool)->bool))^2^2)->complex)(ring_matrix_mul
     (adele_ring rational_field) (arch_gl_incl_at rational_field
     (w:real->real) ((lambda i j. Cx(((ring_matrix_map
     (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
     rational_field) Cx))) (ring_matrix_map FST
     (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$i$j)):complex^2^2))
     ((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
     else ring_0 (infinite_adele_ring rational_field)),
     (y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2))$i$j)
     :((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->real->
         bool)->bool))^2^2))))
     pow 2 else &0) * (if ring_matrix_map SND g IN (left_coset
     (general_linear_group (finite_adele_ring (ring_of_integers
     rational_field)))
     (y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2))
     (finite_level_one (ring_of_integers rational_field) L)) then &1 else &0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
        `(y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)) IN
        group_carrier (general_linear_group (finite_adele_ring (ring_of_integers
        rational_field)))` ASSUME_TAC THENL
    [UNDISCH_TAC
        `(y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)) IN
        finite_level_zero (ring_of_integers rational_field)
       (ring_carrier(ring_of_integers rational_field))` THEN
     REWRITE_TAC[finite_level_zero; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (general_linear_topology (adele_ring
        rational_field) (adele_topology rational_field))
        (m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2) measure_space)` ASSUME_TAC THENL
    [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier
        (m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2) measure_space) = group_carrier
        (general_linear_group (adele_ring rational_field))`
    ASSUME_TAC THENL
    [UNDISCH_TAC `radon_measure (general_linear_topology (adele_ring
        rational_field) (adele_topology rational_field))
        (m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2) measure_space)` THEN
     REWRITE_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
         SIMP_TAC[];
     ALL_TAC] THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRABLE_POS_MONO]
     `!(m:A measure_space) (f:A->real) g. measure_measurable m (lift o f) /\
        measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
        ==> measure_real_integrable m f`) THEN
    EXISTS_TAC
        `\g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2). if g IN (centre_cut_siegel_set rational_field
        (&1 / &2) (&1) (&1 / &2) (&2)) then
        norm((f:((((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool))^2^2)->complex) g) pow 2 else &0` THEN
    REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_O_MUL THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`w:real->real`;
         `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`;
         `(f:((((real->complex)->complex)#((real->bool)->(num->real->bool)
         #(num->real->bool)->bool))^2^2)->complex)`]
        RAT_ADELE_L2_BOX_WINDOW_BOREL) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
       (ISPECL [`(general_linear_topology (adele_ring rational_field)
           (adele_topology
           rational_field)):(((((real->complex)->complex)#((real->bool)->(num->
           real->bool)#(num->real->bool)->bool))^2^2))topology`;
           `(general_linear_topology real_ring
           euclideanreal):(real^2^2)topology`;
           `m:((((real->complex)->complex)#((real->bool)->(num->real->bool)
           #(num->real->bool)->bool))^2^2) measure_space`]
         MEASURE_MEASURABLE_BOREL_O_CONTINUOUS))) THEN
      DISCH_THEN(MP_TAC o C MATCH_MP (CONJUNCT1 RAT_ADELE_GL2_PARTS_CONTINUOUS))
          THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM];
      MP_TAC(ISPECL [`rational_field`;
          `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
          measure_space`; `L:real->bool`;
        `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`]
            NUMBER_FIELD_FINITE_LEVEL_ONE_COSET_INDICATOR) THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
       (ISPECL [`(general_linear_topology (adele_ring rational_field)
           (adele_topology
           rational_field)):(((((real->complex)->complex)#((real->bool)->(num->
           real->bool)#(num->real->bool)->bool))^2^2))topology`;
           `(general_linear_topology (finite_adele_ring (ring_of_integers
           rational_field)) (finite_adele_topology (ring_of_integers
           rational_field))):((((real->bool)->(num->real->bool)#(num->real->
           bool)->bool)^2^2))topology`;
           `m:((((real->complex)->complex)#((real->bool)->(num->real->bool)
           #(num->real->bool)->bool))^2^2) measure_space`]
         MEASURE_MEASURABLE_BOREL_O_CONTINUOUS))) THEN
      DISCH_THEN(MP_TAC o C MATCH_MP (CONJUNCT2 RAT_ADELE_GL2_PARTS_CONTINUOUS))
          THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM]];
     MATCH_MP_TAC MEASURE_LP2_RESTRICT_CASES_INTEGRABLE THEN
     EXISTS_TAC `(centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
         (&2))` THEN ASM_REWRITE_TAC[SUBSET_REFL];
     ASM_REWRITE_TAC[] THEN X_GEN_TAC
         `g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)` THEN DISCH_TAC THEN
     ASM_CASES_TAC `&0 < det((ring_matrix_map (\z:(real->complex)->complex.
         Re(z(RESTRICTION (ring_carrier rational_field) Cx))) (ring_matrix_map
         FST (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)
         #(num->real->bool)->bool))^2^2))))) /\ &1 / &2 * (((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1 pow 2 + ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2 pow 2) <= det((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2))))) /\ &0 <= ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$1 * ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1 + ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$2 * ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2 /\ ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$1 * ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1 + ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$1$2 * ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2 <= ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$1 pow 2 + ((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)))))$2$2 pow 2 /\ &1 / &2 <=
         det((ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
         (ring_carrier rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2))))) /\ det((ring_matrix_map
         (\z:(real->complex)->complex. Re(z(RESTRICTION (ring_carrier
         rational_field) Cx))) (ring_matrix_map FST
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2))))) <= &2` THEN
     ASM_CASES_TAC `ring_matrix_map SND
         (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)) IN (left_coset (general_linear_group
         (finite_adele_ring (ring_of_integers rational_field)))
         (y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2))
         (finite_level_one (ring_of_integers rational_field) L))` THEN
     ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_MUL_RID] THENL
     [SUBGOAL_THEN
         `(g:((((real->complex)->complex)#((real->bool)->(num->real->bool)
         #(num->real->bool)->bool))^2^2)) IN (centre_cut_siegel_set
         rational_field (&1 / &2) (&1) (&1 / &2) (&2))` ASSUME_TAC THENL
      [MATCH_MP_TAC RAT_LEVEL_COSET_WINDOW_IN_SIEGEL_SET THEN
       MAP_EVERY EXISTS_TAC [`L:real->bool`;
           `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`;
           `(ring_matrix_map (\z:(real->complex)->complex. Re(z(RESTRICTION
           (ring_carrier rational_field) Cx))) (ring_matrix_map FST
           (g:((((real->complex)->complex)#((real->bool)->(num->real->bool)
           #(num->real->bool)->bool))^2^2))))`] THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`w:real->real`;
          `(f:((((real->complex)->complex)#((real->bool)->(num->real->bool)
          #(num->real->bool)->bool))^2^2)->complex)`; `L:real->bool`;
          `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`;
        `g:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
            real->bool)->bool))^2^2)`] RAT_ADELE_LEVEL_COSET_CHART_EQ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
      [MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_REWRITE_TAC[];
       DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_LE_POW_2;
           REAL_LE_REFL]];
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_POW_2; REAL_LE_REFL];
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_POW_2; REAL_LE_REFL];
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_POW_2; REAL_LE_REFL]]]) in
  let ADELE_GL2_ARCH_EVAL_DET_NONZERO = prove
   (`!(k:A ring) (s:A->complex)
       (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)).
       s IN complex_embeddings k /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> ~(ring_matrix_det complex_ring ((lambda i j. FST(g$i$j)
           s):complex^2^2) = Cx(&0))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] RING_HOMOMORPHISM_ADELE_FST_EVAL)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_matrix_det complex_ring ((lambda i j.
        FST((g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))$i$j) (s:A->complex)):complex^2^2) = Cx(&0)` THEN
    SUBGOAL_THEN `((lambda i j.
        FST((g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))$i$j) (s:A->complex)):complex^2^2) = ring_matrix_map
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)). FST x s) g` SUBST1_TAC THENL
     [REWRITE_TAC[ring_matrix_map]; ALL_TAC] THEN
    UNDISCH_TAC
        `(g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)) IN group_carrier(general_linear_group(adele_ring(k:A
        ring)))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `complex_ring`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)). FST x s`;
                   `g:((((A->complex)->complex)#((A->bool)->(num->A->bool)
                       #(num->A->bool)->bool))^2^2)`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `complex_ring`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)). FST x s`;
                   `ring_matrix_det (adele_ring k)
                       (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)
                       #(num->A->bool)->bool))^2^2))`]
           RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_unit; COMPLEX_RING_CLAUSES; IN_UNIV]
        THEN
    STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ;
        ARITH_EQ]) THEN
    ASM_REWRITE_TAC[]) in
  let ADELE_GL2_ARCH_EVAL_ENTRY_CONTINUOUS = prove
   (`!(k:A ring) (s:A->complex) i j.
       number_field k /\ s IN complex_embeddings k /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> continuous_map ((general_linear_topology (adele_ring k)
           (adele_topology
           k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2))topology),euclidean)
           (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2). FST(g$i$j) s)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
        `(\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2). FST(g$i$j) s) =
                  (\z:(A->complex)->complex. z s) o FST o
                      (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)
                      #(num->A->bool)->bool))^2^2). g$i$j)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `infinite_adele_topology(k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`adele_ring(k:A ring)`; `adele_topology(k:A ring)`;
                     `i:num`; `j:num`]
        (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[DIMINDEX_2; TOPSPACE_ADELE_TOPOLOGY];
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST]]) in
  let CONTINUOUS_REAL_LE_CLOSED_IN = prove
   (`!(top:B topology) f g.
       continuous_map (top,euclideanreal) f /\ continuous_map
           (top,euclideanreal) g
       ==> closed_in top {x | x IN topspace top /\ f x <= g x}`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE) in
  let ADELE_GL2_ARCH_EVAL_BOTTOM_ROW_NONZERO = prove
   (`!(k:A ring) (s:A->complex)
       (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)).
       s IN complex_embeddings k /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> ~(norm(FST(g$2$1) s) pow 2 + norm(FST(g$2$2) s) pow 2 = &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
        `norm(FST((g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))^2^2))$2$1) (s:A->complex)) pow 2 = &0 /\
                  norm(FST((g:((((A->complex)->complex)#((A->bool)->(num->A->
                      bool)#(num->A->bool)->bool))^2^2))$2$2) (s:A->complex))
                      pow 2 = &0` MP_TAC THENL
     [MP_TAC(SPEC
         `norm(FST((g:((((A->complex)->complex)#((A->bool)->(num->A->bool)
         #(num->A->bool)->bool))^2^2))$2$1) (s:A->complex))` REAL_LE_POW_2) THEN
      MP_TAC(SPEC
          `norm(FST((g:((((A->complex)->complex)#((A->bool)->(num->A->bool)
          #(num->A->bool)->bool))^2^2))$2$2) (s:A->complex))` REAL_LE_POW_2)
          THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; COMPLEX_NORM_ZERO] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`;
        `g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)`]
      ADELE_GL2_ARCH_EVAL_DET_NONZERO) THEN
    ASM_REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             COMPLEX_RING_SUB] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]) in
  let CLOSED_IN_TOPSPACE_CONJ = prove
   (`!(top:B topology) P Q.
       closed_in top {x | x IN topspace top /\ P x} /\
       closed_in top {x | x IN topspace top /\ Q x}
       ==> closed_in top {x | x IN topspace top /\ P x /\ Q x}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{x:B | x IN topspace top /\ P x /\ Q x} =
                  {x | x IN topspace top /\ P x} INTER
                  {x | x IN topspace top /\ Q x}` SUBST1_TAC THENL
     [SET_TAC[]; ASM_SIMP_TAC[CLOSED_IN_INTER]]) in
  let ADELE_GL2_ARCH_CUT_CLOSED_IN = prove
   (`!(k:A ring) (s:A->complex) (c:real) (u:real) (d1:real) (d2:real).
       number_field k /\ s IN complex_embeddings k
       ==> closed_in (general_linear_topology (adele_ring k) (adele_topology
           k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2))topology)
            {g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2) | g IN topspace (general_linear_topology
                (adele_ring k) (adele_topology
                k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))topology) /\
                    c <= arch_local_height (lambda i j. FST(g$i$j) s) /\
                    arch_window_sq (lambda i j. FST(g$i$j) s) <= u pow 2 /\
                    d1 <= norm(ring_matrix_det complex_ring
                              ((lambda i j. FST(g$i$j) s):complex^2^2)) /\
                    norm(ring_matrix_det complex_ring
                          ((lambda i j. FST(g$i$j) s):complex^2^2)) <= d2}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map ((general_linear_topology (adele_ring k)
                (adele_topology
                k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))topology),euclidean)
                (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2). FST(g$i$j) s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELE_GL2_ARCH_EVAL_ENTRY_CONTINUOUS
         THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2). g IN topspace (general_linear_topology (adele_ring k)
         (adele_topology
         k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2))topology)
             ==> ~(norm(FST(g$2$1) s) pow 2 + norm(FST(g$2$2) s) pow 2 = &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_MESON_TAC[ADELE_GL2_ARCH_EVAL_BOTTOM_ROW_NONZERO];
      ALL_TAC] THEN
    REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; arch_window_sq; ARCH_LOCAL_HEIGHT_MAT2;
                RING_MAT2_COMPONENT] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             COMPLEX_RING_SUB] THEN
    REPEAT(MATCH_MP_TAC CLOSED_IN_TOPSPACE_CONJ THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_REAL_LE_CLOSED_IN THEN
    REPEAT(FIRST [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV;
                  MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB;
                  MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD;
                  MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
                  MATCH_MP_TAC CONTINUOUS_MAP_NORM;
                  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB;
                  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN;
                  CONJ_TAC]) THEN
    ASM_SIMP_TAC[ARITH; CONTINUOUS_MAP_REAL_CONST]) in
  let BOREL_IN_CENTRE_CUT_SIEGEL_SET = prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real).
       number_field k ==> borel_in (general_linear_topology (adele_ring k)
           (adele_topology
           k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2))topology) (centre_cut_siegel_set k c u d1 d2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `centre_cut_siegel_set (k:A ring) c u d1 d2 =
      adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
      INTERS (topspace (general_linear_topology (adele_ring k) (adele_topology
          k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))topology) INSERT
              IMAGE (\s:A->complex.
                  {g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                      A->bool)->bool))^2^2) | g IN topspace
                      (general_linear_topology (adele_ring k) (adele_topology
                      k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)
                      #(num->A->bool)->bool))^2^2))topology) /\
                    c <= arch_local_height (lambda i j. FST(g$i$j) s) /\
                    arch_window_sq (lambda i j. FST(g$i$j) s) <= u pow 2 /\
                    d1 <= norm(ring_matrix_det complex_ring
                              ((lambda i j. FST(g$i$j) s):complex^2^2)) /\
                    norm(ring_matrix_det complex_ring
                          ((lambda i j. FST(g$i$j) s):complex^2^2)) <= d2})
                    (complex_embeddings k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; centre_cut_siegel_set; IN_INTER; IN_INTERS;
                  FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
      BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC
          `g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2)` THEN
      ASM_CASES_TAC
       `(g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)) IN adelic_level_zero k (ring_carrier(ring_of_integers
           k))` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
          `(g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) IN topspace (general_linear_topology (adele_ring
          k) (adele_topology
          k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))topology)` (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      UNDISCH_TAC
       `(g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)) IN adelic_level_zero k (ring_carrier(ring_of_integers
           k))` THEN
      SIMP_TAC[adelic_level_zero; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      ASM_SIMP_TAC[OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER];
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN MATCH_MP_TAC CLOSED_IN_INTERS THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                  CLOSED_IN_TOPSPACE] THEN
      ASM_SIMP_TAC[ADELE_GL2_ARCH_CUT_CLOSED_IN]]) in
  let RAT_CENTRE_CUT_SIEGEL_SET_IN_HAAR_MEASURE_SETS = prove
   (`!(m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2)
         measure_space).
       haar_measure (general_linear_group (adele_ring rational_field))
         (general_linear_topology (adele_ring rational_field)
            (adele_topology rational_field)) m
       ==> centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2)
           IN measure_sets m`,
    REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_CENTRE_CUT_SIEGEL_SET THEN
    REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT]) in
  let RAT_ADELE_L2_BOX_INTEGRABLE_HAAR_PARAMS = prove
   (`!(m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2)
     measure_space) (ma:(((real->complex)->complex)^2^2) measure_space)
     (mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
     measure_space) (nu:(real^2^2)measure_space) (w:real->real)
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)
     (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
     (L:real->bool). haar_measure (general_linear_group (adele_ring
     rational_field)) (general_linear_topology (adele_ring rational_field)
     (adele_topology rational_field)) m /\ haar_measure (general_linear_group
     (infinite_adele_ring rational_field)) (general_linear_topology
     (infinite_adele_ring rational_field) (infinite_adele_topology
     rational_field)) ma /\ haar_measure (general_linear_group
     (finite_adele_ring (ring_of_integers rational_field)))
     (general_linear_topology (finite_adele_ring (ring_of_integers
     rational_field)) (finite_adele_topology (ring_of_integers rational_field)))
     mf /\ haar_measure (subgroup_generated (general_linear_group real_ring)
     {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\ abs(det
     k) = &1 /\ !x y. (x * k$1$1 + y * k$2$1) pow 2 + (x * k$1$2 + y * k$2$2)
     pow 2 = x pow 2 + y pow 2}) (subtopology (general_linear_topology real_ring
     euclideanreal) {k:real^2^2 | k IN group_carrier(general_linear_group
     real_ring) /\ abs(det k) = &1 /\ !x y. (x * k$1$1 + y * k$2$1) pow 2 + (x *
     k$1$2 + y * k$2$2) pow 2 = x pow 2 + y pow 2}) nu /\ w IN
     real_infinite_places rational_field /\ (!t g. &0 < t /\ g IN
     group_carrier(general_linear_group(adele_ring rational_field)) ==>
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)(ring_matrix_mul
     (adele_ring rational_field) (arch_gl_incl_at rational_field (w:real->real)
     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))) g) = Cx t * f g) /\
     (!(c:real^2^2) g. (!u v. (u * c$1$1 + v * c$2$1) pow 2 + (u * c$1$2 + v *
     c$2$2) pow 2 = u pow 2 + v pow 2) /\ det c = &1 /\ g IN
     group_carrier(general_linear_group(adele_ring rational_field)) ==>
     norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)(ring_matrix_mul
     (adele_ring rational_field) g (arch_gl_incl_at rational_field
     (w:real->real) ((lambda i j. Cx(c$i$j)):complex^2^2)))) = norm(f g)) /\
     ring_ideal (ring_of_integers rational_field) L /\ ~(L = {ring_0
     rational_field}) /\ (!g x. g IN
     group_carrier(general_linear_group(adele_ring rational_field)) /\ x IN
     adelic_level_one rational_field L INTER {g | g IN
     group_carrier(general_linear_group (adele_ring rational_field)) /\ ((lambda
     i j. FST(g$i$j)):((real->complex)->complex)^2^2) = ring_mat2
     (ring_1(infinite_adele_ring rational_field)) (ring_0(infinite_adele_ring
     rational_field)) (ring_0(infinite_adele_ring rational_field))
     (ring_1(infinite_adele_ring rational_field))} ==> f(ring_matrix_mul
     (adele_ring rational_field) g x) = f g) /\ y IN finite_level_zero
     (ring_of_integers rational_field) (ring_carrier(ring_of_integers
     rational_field)) /\
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex)
     IN measure_lp (restrict_measure m (centre_cut_siegel_set rational_field (&1
     / &2) (&1) (&1 / &2) (&2))) (&2) /\ borel_measurable_map (subtopology
     (general_linear_topology (adele_ring rational_field) (adele_topology
     rational_field)) (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 /
     &2) (&2)),euclidean)
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex)
     ==> (\p:real^(1,1)finite_sum. lift(norm(inv(Cx(Im(Cx(drop(fstcart p)) +
     Cx(drop(sndcart p)) * ii))) *
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)(ring_matrix_mul
     (adele_ring rational_field) (arch_gl_incl_at rational_field (w:real->real)
     ((lambda i j. Cx((iwasawa_section_gl (Cx(drop(fstcart p)) + Cx(drop(sndcart
     p)) * ii))$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
     (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
     rational_field)),
     (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
     :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->real->
         bool)->bool))^2^2)))
     pow 2 * inv(drop(sndcart p)))) absolutely_integrable_on (interval[vec 0,vec
     1] PCROSS {y:real^1 | &1 / &2 <= drop y})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
    `(y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)) IN
    group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
    rational_field)))` ASSUME_TAC THENL
    [UNDISCH_TAC
    `(y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)) IN
    finite_level_zero (ring_of_integers rational_field)
    (ring_carrier(ring_of_integers rational_field))` THEN
    SIMP_TAC[finite_level_zero; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`rational_field`;
    `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
    measure_space`; `L:real->bool`;
    `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`]
    NUMBER_FIELD_FINITE_LEVEL_ONE_COSET_INDICATOR)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    STRIP_TAC] THEN
    MP_TAC(ISPECL [`w:real->real`;
    `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`;
    `f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)->complex`]
    RAT_ADELE_L2_BOX_WINDOW_BOREL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPEC
    `m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)
    measure_space` RAT_CENTRE_CUT_SIEGEL_SET_IN_HAAR_MEASURE_SETS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
    [`m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)
    measure_space`;
    `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
    measure_space`; `w:real->real`; `L:real->bool`;
    `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`;
    `f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)->complex`]
    RAT_ADELE_L2_BOX_SPLIT_INTEGRAND_INTEGRABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
    ([`m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)
    measure_space`; `ma:(((real->complex)->complex)^2^2) measure_space`;
    `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
    measure_space`; `nu:(real^2^2)measure_space`; `w:real->real`;
    `f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)->complex`;
    `y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`] @
    [`\x:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2). if x
    IN left_coset (general_linear_group (finite_adele_ring (ring_of_integers
    rational_field)))
    (y:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2))
    (finite_level_one (ring_of_integers rational_field) (L:real->bool)) then
    (&1:real) else (&0:real)`]) RAT_ADELE_L2_BOX_OF_HAAR_SPLIT_INTEGRABLE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  prove
   (`!(m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2)
     measure_space) (w:real->real)
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)
     (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
     (L:real->bool). haar_measure (general_linear_group (adele_ring
     rational_field)) (general_linear_topology (adele_ring rational_field)
     (adele_topology rational_field)) m /\ w IN real_infinite_places
     rational_field /\ (!t g. &0 < t /\ g IN
     group_carrier(general_linear_group(adele_ring rational_field)) ==>
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)(ring_matrix_mul
     (adele_ring rational_field) (arch_gl_incl_at rational_field (w:real->real)
     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))) g) = Cx t * f g) /\
     (!(c:real^2^2) g. (!u v. (u * c$1$1 + v * c$2$1) pow 2 + (u * c$1$2 + v *
     c$2$2) pow 2 = u pow 2 + v pow 2) /\ det c = &1 /\ g IN
     group_carrier(general_linear_group(adele_ring rational_field)) ==>
     norm((f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)(ring_matrix_mul
     (adele_ring rational_field) g (arch_gl_incl_at rational_field
     (w:real->real) ((lambda i j. Cx(c$i$j)):complex^2^2)))) = norm(f g)) /\
     ring_ideal (ring_of_integers rational_field) L /\ ~(L = {ring_0
     rational_field}) /\ (!g x. g IN
     group_carrier(general_linear_group(adele_ring rational_field)) /\ x IN
     adelic_level_one rational_field L INTER {g | g IN
     group_carrier(general_linear_group (adele_ring rational_field)) /\ ((lambda
     i j. FST(g$i$j)):((real->complex)->complex)^2^2) = ring_mat2
     (ring_1(infinite_adele_ring rational_field)) (ring_0(infinite_adele_ring
     rational_field)) (ring_0(infinite_adele_ring rational_field))
     (ring_1(infinite_adele_ring rational_field))} ==> f(ring_matrix_mul
     (adele_ring rational_field) g x) = f g) /\ y IN finite_level_zero
     (ring_of_integers rational_field) (ring_carrier(ring_of_integers
     rational_field)) /\
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex)
     IN measure_lp (restrict_measure m (centre_cut_siegel_set rational_field (&1
     / &2) (&1) (&1 / &2) (&2))) (&2) /\ borel_measurable_map (subtopology
     (general_linear_topology (adele_ring rational_field) (adele_topology
     rational_field)) (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 /
     &2) (&2)),euclidean)
     (f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2)->complex)
     ==> (\p:real^(1,1)finite_sum. lift(norm(inv(Cx(Im(Cx(drop(fstcart p)) +
     Cx(drop(sndcart p)) * ii))) *
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2->complex)(ring_matrix_mul
     (adele_ring rational_field) (arch_gl_incl_at rational_field (w:real->real)
     ((lambda i j. Cx((iwasawa_section_gl (Cx(drop(fstcart p)) + Cx(drop(sndcart
     p)) * ii))$i$j)):complex^2^2)) ((lambda i j. (if i = j then ring_1
     (infinite_adele_ring rational_field) else ring_0 (infinite_adele_ring
     rational_field)),
     (y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$i$j)
     :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->real->
         bool)->bool))^2^2)))
     pow 2 * inv(drop(sndcart p)))) absolutely_integrable_on (interval[vec 0,vec
     1] PCROSS {y:real^1 | &1 / &2 <= drop y})`,
    REPEAT STRIP_TAC THEN
    MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_RATIONAL THEN
    DISCH_THEN(X_CHOOSE_TAC `ma:(((real->complex)->complex)^2^2) measure_space`)
    THEN
    MP_TAC(INST_TYPE [`:2`,`:N`] (ISPEC `rational_field`
    EXISTS_HAAR_MEASURE_GL_FINITE_ADELE)) THEN
    REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN DISCH_THEN(X_CHOOSE_TAC
    `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
    measure_space`) THEN
    MP_TAC EXISTS_HAAR_MEASURE_ROW_ISOMETRY_GL2_REAL THEN
    DISCH_THEN(X_CHOOSE_TAC `nu:(real^2^2)measure_space`) THEN
    MP_TAC(ISPECL
    [`m:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)
    measure_space`; `ma:(((real->complex)->complex)^2^2) measure_space`;
    `mf:(((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)
    measure_space`; `nu:(real^2^2)measure_space`; `w:real->real`;
    `f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->real->
        bool)->bool))^2^2->complex`;
    `y:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2`;
    `L:real->bool`] RAT_ADELE_L2_BOX_INTEGRABLE_HAAR_PARAMS) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
