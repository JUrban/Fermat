(* ========================================================================= *)
(* Weight-one cusp forms from cusp realizations over the rationals: a        *)
(* continuous smooth cusp realization f of weight one on GL2(A_Q) at a       *)
(* level N with the production pins of the centre-cut Siegel set, whose      *)
(* Hecke eigenvalues at the good primes p are chi3(p) / p, gives the         *)
(* classical descent F(y) = f(g y) / Im y (g y the Iwasawa section of y)     *)
(* a nonzero cusp form of weight one for Gamma1(N) with character chi3       *)
(* (the character of Q(sqrt(-3))), and 3 divides the norm of N.              *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 55 theorems of this file are kept.  *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "FLT/adele_l2box.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/ratidele.ml";;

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
    COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX]]);;

let ARCH_GL_INCL_SCALAR_CENTRAL = prove
 (`!(k:A ring) (w:A->real) (t:real)
    (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (arch_gl_incl_at k w
                (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))) g =
            ring_matrix_mul (adele_ring k) g
              (arch_gl_incl_at k w
                (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = arch_gl_incl_at k (w:A->real)
                    (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))` THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k)
     (s:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    ring_matrix_scalar (adele_ring k) (s$1$1)`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_matrix_scalar] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[arch_gl_incl_at] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; CNJ_CX; ARITH_EQ; COND_ID] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING;
                COMPLEX_RING_CLAUSES; PAIR_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_matrix (adele_ring k)
     (s:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; LE_REFL; ARITH];
    ASM_MESON_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]]);;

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
    SIMP_TAC[RATIONAL_CLOSED; CX_NEG; CX_ADD; CX_MUL]]);;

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
     REAL_ARITH_TAC]]]);;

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
  CONV_TAC COMPLEX_RING);;

let REAL_MAT2_ENTRIES = prove
 (`!a b c d:complex.
        real a /\ real b /\ real c /\ real d
        ==> !i j. real((ring_mat2 a b c d:complex^2^2)$i$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(INST_TYPE [`:complex^2`,`:A`; `:2`,`:N`]
          (SPEC `i:num` FINITE_INDEX_INRANGE)) THEN
  MP_TAC(INST_TYPE [`:complex`,`:A`; `:2`,`:N`]
          (SPEC `j:num` FINITE_INDEX_INRANGE)) THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((k:num) = 1 \/ k = 2) /\ ((l:num) = 1 \/ l = 2)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT]);;

let ROT_ROW_ISOMETRY = prove
 (`!p q:real.
        p pow 2 + q pow 2 = &1
        ==> complex_row_isometry (ring_mat2 (Cx p) (--Cx q) (Cx q) (Cx p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2]
      THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_POW_2]) THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN
    REWRITE_TAC[COMPLEX_SQNORM; complex_add; complex_mul; complex_neg;
                RE; IM; RE_CX; IM_CX] THEN
    UNDISCH_TAC `(p:real) pow 2 + q pow 2 = &1` THEN CONV_TAC REAL_RING]);;

let IWASAWA_SECTION_CX_MAT2 = prove
 (`!u:complex.
        ((lambda i j. Cx(iwasawa_section_gl u$i$j)):complex^2^2) =
        ring_mat2 (Cx(Im u)) (Cx(Re u)) (Cx(&0)) (Cx(&1))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[CART_EQ] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
  ONCE_REWRITE_TAC[CART_EQ] THEN REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[iwasawa_section_gl; RING_MAT2_COMPONENT]);;

let REAL_MAT2_IWASAWA = prove
 (`!a b c d:real.
     &0 < a * d - b * c
     ==> ?z. &0 < Im z /\
             ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d) =
             ring_matrix_mul complex_ring
              (ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1)))
              (ring_mat2 (Cx d) (--Cx c) (Cx c) (Cx d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (c:real) pow 2 + d pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= (x:real) /\ &0 <= y /\ ~(x + y = &0) ==> &0 < x + y`) THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_SOS_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC `&0 < (a:real) * d - b * c` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `complex((a * c + b * d) / ((c:real) pow 2 + d pow 2),
                      (a * d - b * c) / (c pow 2 + d pow 2))` THEN
  REWRITE_TAC[RE; IM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = a' /\ (b:complex) = b' /\ (c:complex) = c' /\
    (d:complex) = d' ==> ring_mat2 a b c d = ring_mat2 a' b' c' d'`) THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
  UNDISCH_TAC `&0 < (c:real) pow 2 + d pow 2` THEN CONV_TAC REAL_FIELD);;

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
   [MATCH_MP_TAC RING_MATRIX_MAP THEN ASM_MESON_TAC[]; ALL_TAC] THEN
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
      ASM_SIMP_TAC[RING_MATRIX_MUL_LID]]]);;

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
             RING_MAT2_COMPONENT]]);;

let RAT_LEVEL_ONE_ARCH_MAT2 = prove
 (`!(w:real->real)
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool))^2^2->complex) (n:real->bool)
     (u:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool))^2^2).
     w IN real_infinite_places rational_field /\
     (!g x. g IN group_carrier(general_linear_group(adele_ring
         rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                            (adele_ring rational_field)) /\
                      ((lambda i j.
                          FST(g$i$j)):((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                        (ring_0(infinite_adele_ring rational_field))
                        (ring_0(infinite_adele_ring rational_field))
                        (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     u IN adelic_level_one rational_field n /\
     (!s. s IN real_embeddings rational_field
          ==> &0 < Re(ring_matrix_det complex_ring
                       ((lambda i j. FST(u$i$j) s):complex^2^2))) /\
     ~(f u = Cx(&0))
     ==> ?a b c d. &0 < a * d - b * c /\
                   ~(f(arch_gl_incl_at rational_field w
                        (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d))) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:(real->complex)->complex.
      z IN ring_carrier(infinite_adele_ring rational_field)
      ==> Im(z (RESTRICTION (ring_carrier rational_field) Cx)) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(RESTRICTION (ring_carrier rational_field) Cx)`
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
  UNDISCH_TAC
      `(u:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool))^2^2) IN adelic_level_one rational_field n` THEN
  REWRITE_TAC[adelic_level_one; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> Im(FST((u:(((real->complex)->complex)#((real->bool)->(num->
              real->bool)#(num->real->bool)->bool))^2^2)$i$j) (RESTRICTION
              (ring_carrier rational_field) Cx)) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring rational_field)
        (u:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)` MP_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; adele_ring; PROD_RING] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(u:(((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool))^2^2)$i$j`,`p:((real->complex)->complex)
        #((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < Re(FST((u:(((real->complex)->complex)#((real->bool)->(num->real->
       bool)#(num->real->bool)->bool))^2^2)$1$1) (RESTRICTION (ring_carrier
       rational_field) Cx)) * Re(FST(u$2$2) (RESTRICTION (ring_carrier
       rational_field) Cx)) -
         Re(FST(u$1$2) (RESTRICTION (ring_carrier rational_field) Cx)) *
             Re(FST(u$2$1) (RESTRICTION (ring_carrier rational_field) Cx))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(RESTRICTION (ring_carrier rational_field)
       Cx)`) THEN ANTS_TAC THENL
     [REWRITE_TAC[real_embeddings; IN_ELIM_THM; RAT_COMPLEX_EMBEDDINGS_SING;
                  IN_SING] THEN SIMP_TAC[RESTRICTION; REAL_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((lambda i j.
         FST((u:(((real->complex)->complex)#((real->bool)->(num->real->bool)
         #(num->real->bool)->bool))^2^2)$i$j) (RESTRICTION (ring_carrier
         rational_field) Cx)):complex^2^2) =
      ring_mat2 (FST(u$1$1) (RESTRICTION (ring_carrier rational_field) Cx))
          (FST(u$1$2) (RESTRICTION (ring_carrier rational_field) Cx))
                (FST(u$2$1) (RESTRICTION (ring_carrier rational_field) Cx))
                    (FST(u$2$2) (RESTRICTION (ring_carrier rational_field)
                    Cx))`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT;
               LAMBDA_BETA; ARITH];
      ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[complex_add; complex_neg; complex_mul; RE; IM] THEN
    FIRST_ASSUM(fun th -> MP_TAC(CONJ (SPECL [`1:num`; `1:num`] th)
      (CONJ (SPECL [`1:num`; `2:num`] th) (CONJ (SPECL [`2:num`; `1:num`] th)
        (SPECL [`2:num`; `2:num`] th))))) THEN
    REWRITE_TAC[ARITH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`w:real->real`;
       `f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2->complex`; `n:real->bool`;
    `group_id(general_linear_group
       (finite_adele_ring(ring_of_integers
           rational_field))):((real->bool)->(num->real->bool)#(num->real->
           bool)->bool)^2^2`;
    `u:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2`] RAT_ADELE_LEVEL_COSET_CHART_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [SIMP_TAC[DET_2; ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_REAL_ARITH_TAC;
      W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_ID o rand o snd) THEN
      ANTS_TAC THENL
       [SIMP_TAC[finite_level_one; SUBSET; IN_ELIM_THM];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ring_matrix_map]]];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                   else ring_0 (infinite_adele_ring rational_field)),
                  (ring_matrix_1 (finite_adele_ring
                     (ring_of_integers
                         rational_field)):((real->bool)->(num->real->bool)
                         #(num->real->bool)->bool)^2^2)$i$j):(((real->complex)
                         ->complex)#((real->bool)->(num->real->bool)#(num->
                         real->bool)->bool))^2^2) =
    ring_matrix_1 (adele_ring rational_field)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ring_matrix_1; ARITH]
       THEN
    REWRITE_TAC[adele_ring; PROD_RING; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. Cx((ring_matrix_map
        (\z:(real->complex)->complex. Re(z (RESTRICTION (ring_carrier
            rational_field) Cx)))
        (ring_matrix_map FST
            (u:(((real->complex)->complex)#((real->bool)->(num->real->bool)
            #(num->real->bool)->bool))^2^2)))$i$j)):complex^2^2) =
    ring_mat2 (Cx(Re(FST(u$1$1) (RESTRICTION (ring_carrier rational_field)
        Cx)))) (Cx(Re(FST(u$1$2) (RESTRICTION (ring_carrier rational_field)
        Cx))))
              (Cx(Re(FST(u$2$1) (RESTRICTION (ring_carrier rational_field)
                  Cx)))) (Cx(Re(FST(u$2$2) (RESTRICTION (ring_carrier
                  rational_field) Cx))))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT;
             ring_matrix_map; LAMBDA_BETA; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring rational_field)
     (arch_gl_incl_at rational_field (w:real->real)
       (ring_mat2
           (Cx(Re(FST((u:(((real->complex)->complex)#((real->bool)->(num->
           real->bool)#(num->real->bool)->bool))^2^2)$1$1) (RESTRICTION
           (ring_carrier rational_field) Cx)))) (Cx(Re(FST(u$1$2) (RESTRICTION
           (ring_carrier rational_field) Cx))))
                  (Cx(Re(FST(u$2$1) (RESTRICTION (ring_carrier rational_field)
                      Cx)))) (Cx(Re(FST(u$2$2) (RESTRICTION (ring_carrier
                      rational_field) Cx))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_MAT2_ENTRIES; REAL_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_RID] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MAP_EVERY EXISTS_TAC
   [`Re(FST((u:(((real->complex)->complex)#((real->bool)->(num->real->bool)
       #(num->real->bool)->bool))^2^2)$1$1) (RESTRICTION (ring_carrier
       rational_field) Cx))`;
       `Re(FST((u:(((real->complex)->complex)#((real->bool)->(num->real->bool)
       #(num->real->bool)->bool))^2^2)$1$2) (RESTRICTION (ring_carrier
       rational_field) Cx))`;
    `Re(FST((u:(((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool))^2^2)$2$1) (RESTRICTION (ring_carrier
        rational_field) Cx))`;
        `Re(FST((u:(((real->complex)->complex)#((real->bool)->(num->real->
        bool)#(num->real->bool)->bool))^2^2)$2$2) (RESTRICTION (ring_carrier
        rational_field) Cx))`] THEN
  ASM_REWRITE_TAC[]);;

let ARCH_SCALAR_XI_LAW = prove
 (`!(k:A ring) (w:A->real)
     (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)
     (xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex) (t:real)
     (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2).
     w IN real_infinite_places k /\
     (!x g. ring_unit (adele_ring k) x /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) x) g) = xi x * f g) /\
     &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
     ==> f(ring_matrix_mul (adele_ring k) g
            (arch_gl_incl_at k w (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))))
                =
         xi((arch_gl_incl_at k w
              (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx
                  t)):(((A->complex)->complex)#((A->bool)->(num->A->bool)
                  #(num->A->bool)->bool))^2^2)$1$1) * f g`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = arch_gl_incl_at k (w:A->real)
                    (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))` THEN
  SUBGOAL_THEN
      `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX]];
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_ADD_RID; REAL_ENTIRE] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) = ring_matrix_scalar (adele_ring k) (s$1$1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_matrix_scalar] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[arch_gl_incl_at] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; CNJ_CX; ARITH_EQ; COND_ID] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING;
                COMPLEX_RING_CLAUSES; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `((s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool))^2^2)$1$1) IN ring_carrier(adele_ring k)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix (adele_ring k)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)` MP_TAC THENL
     [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      SIMP_TAC[ring_matrix; DIMINDEX_2; LE_REFL; ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) g
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) = ring_matrix_mul (adele_ring k) s g`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ARCH_GL_INCL_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x =
      (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)$1$1` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k)
      (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` ASSUME_TAC THENL
   [UNDISCH_TAC
       `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))`
       THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2;
                 RING_UNIT_MUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f(ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) x) g)
       =
    (xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex) x *
        f(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let ADELE_MAP_ARCH_FIN_SPLIT = prove
 (`!(k:A ring) (w:A->real) (c:A^2^2) (C:complex^2^2).
     number_field k /\ w IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\ ring_matrix k c /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> real(C$i$j) /\
                infinite_place_embedding k w (c$i$j) = C$i$j)
     ==> ring_matrix_map (adele_map k) c =
         ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w C)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I (c$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k) (arch_gl_incl_at k (w:A->real) C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A^2^2)$1$1 IN ring_carrier k /\ c$1$2 IN ring_carrier k /\
    c$2$1 IN ring_carrier k /\ c$2$2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix (k:A ring) (c:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
                         ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_place_embedding k (w:A->real) ((c:A^2^2)$1$1) =
     (C:complex^2^2)$1$1 /\
    infinite_place_embedding k w (c$1$2) = C$1$2 /\
    infinite_place_embedding k w (c$2$1) = C$2$1 /\
    infinite_place_embedding k w (c$2$2) = C$2$2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 2 <= 2`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_embeddings (k:A ring) = {infinite_place_embedding k w}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `complex_embeddings (k:A ring) HAS_SIZE 1` THEN
    REWRITE_TAC[HAS_SIZE_1_EXISTS; EXISTS_UNIQUE_THM; EXTENSION;
                IN_SING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = (lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     finite_adele_map (ring_of_integers k,k) I
                       ((c:A^2^2)$i$j))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
      (e:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
    REPEAT STRIP_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      UNDISCH_TAC `ring_matrix (k:A ring) (c:A^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  EXPAND_TAC "e" THEN
  REWRITE_TAC[ring_matrix_map; arch_gl_incl_at] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[adele_ring; PROD_RING; adele_map; infinite_adele_map;
                  INFINITE_ADELE_RING; PAIR_EQ; FST; SND; ARITH_EQ] THEN
  ASM_SIMP_TAC[RESTRICTION_EXTENSION; IN_SING; FORALL_UNWIND_THM2;
               RESTRICTION; RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO;
               RING_ADD_LZERO; RING_MUL; RING_0; RING_1; COMPLEX_MUL_RID;
               COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID]);;

let FIN_PART_INT_ADJ = prove
 (`!(k:A ring) (a:int) (b:int) (c:int) (d:int).
     number_field k /\ a * d - b * c = &1
     ==> ring_matrix_mul (adele_ring k)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I
                         ((ring_mat2 (ring_of_int k a) (ring_of_int k b)
                            (ring_of_int k c) (ring_of_int k d)
                           :A^2^2)$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I
                         ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                            (ring_of_int k (--c)) (ring_of_int k a)
                           :A^2^2)$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
         ring_matrix_1 (adele_ring k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) (I:A->A))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                  RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> (ring_mat2 (ring_of_int k a) (ring_of_int k b)
                         (ring_of_int k c) (ring_of_int k d):A^2^2)$i$j IN
              ring_carrier k /\
              (ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a):A^2^2)$i$j IN
              ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_mat2] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:int) * d + b * --c = &1 /\ a * --b + b * a = &0 /\
    c * d + d * --c = &0 /\ c * --b + d * a = &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
     let l = lhs w in
     let m1 = rand(rator l) and m2 = rand l in
     let ak = `adele_ring (k:A ring)` in
     SUBGOAL_THEN (mk_conj(list_mk_icomb "ring_matrix" [ak; m1],
                           list_mk_icomb "ring_matrix" [ak; m2]))
     STRIP_ASSUME_TAC) THENL
   [CONJ_TAC THEN
    SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
    REPEAT STRIP_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ASM_MESON_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FST; SND; ARITH_EQ] THEN
  SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
           RING_ADD_LZERO; RING_0; RING_1] THEN
  REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD] THEN
  ASM_REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_0]);;

let FIN_PART_RING_MATRIX = prove
 (`!(k:A ring) (c:A^2^2).
     number_field k /\ ring_matrix k c
     ==> ring_matrix (adele_ring k)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I (c$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
  REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_matrix (k:A ring) (c:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_MESON_TAC[]]);;

let FIN_PART_INT_GL = prove
 (`!(k:A ring) (a:int) (b:int) (c:int) (d:int).
     number_field k /\ a * d - b * c = &1
     ==> ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I
                         ((ring_mat2 (ring_of_int k a) (ring_of_int k b)
                            (ring_of_int k c) (ring_of_int k d)
                           :A^2^2)$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
         group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (k:A ring)
      (ring_mat2 (ring_of_int k a) (ring_of_int k b)
                 (ring_of_int k c) (ring_of_int k d)) /\
    ring_matrix k
      (ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                 (ring_of_int k (--c)) (ring_of_int k a))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAT2; RING_OF_INT]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `d:int`]
               FIN_PART_INT_ADJ) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FIN_PART_RING_MATRIX] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_det (adele_ring (k:A ring))
     :((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->
      (((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; FIN_PART_RING_MATRIX;
               RING_MATRIX_DET_1] THEN
  REWRITE_TAC[ring_unit] THEN SMT_TAC[RING_MATRIX_DET]);;

let GROUP_INVARIANCE_SHIFT = prove
 (`!G (f:A->B) D e x0.
      (!x. x IN group_carrier G ==> f(group_mul G D x) = f x) /\
      D IN group_carrier G /\ e IN group_carrier G /\ x0 IN group_carrier G /\
      group_mul G x0 e = D
      ==> !y. y IN group_carrier G
              ==> f(group_mul G x0 y) = f(group_mul G (group_inv G e) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G e) (y:A)`) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `group_mul G e (group_mul G (group_inv G e) (y:A)) = y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]);;

let INT_MAT2_GL = prove
 (`!(k:A ring) (a:int) (b:int) (c:int) (d:int).
     a * d - b * c = &1
     ==> ring_mat2 (ring_of_int k a) (ring_of_int k b)
                   (ring_of_int k c) (ring_of_int k d)
         IN group_carrier(general_linear_group k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
              RING_OF_INT] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_OF_INT] THEN
  REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB] THEN
  ASM_REWRITE_TAC[RING_OF_INT_1; RING_UNIT_1]);;

let DESCENT_FIN_SHIFT =
  let fe x y z t =
    subst [x,`x:int`; y,`y:int`; z,`z:int`; t,`t:int`]
     `(lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                    else ring_0 (infinite_adele_ring k)),
                   finite_adele_map (ring_of_integers k,k) I
                    ((ring_mat2 (ring_of_int k x) (ring_of_int k y)
                            (ring_of_int k z) (ring_of_int k t)
                      :A^2^2)$i$j))
      :(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` in
  let em = fe `a:int` `b:int` `c:int` `d:int`
  and em' = fe `d:int` `--b:int` `--c:int` `a:int`
  and x0 = `arch_gl_incl_at (k:A ring) (w:A->real)
             (ring_mat2 (Cx(real_of_int a)) (Cx(real_of_int b))
                        (Cx(real_of_int c)) (Cx(real_of_int d)))`
  and dm = `ring_matrix_map (adele_map (k:A ring))
             (ring_mat2 (ring_of_int k a) (ring_of_int k b)
                        (ring_of_int k c) (ring_of_int k d):A^2^2)`
  and ga = `general_linear_group(adele_ring (k:A ring))
             :((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`
  and ff = `f:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               ->complex` in
  let glmul = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and glid = CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP) in
  let stm = list_mk_forall([`k:A ring`; `w:A->real`; ff; `a:int`; `b:int`;
                            `c:int`; `d:int`],
   mk_imp(`number_field (k:A ring) /\ (w:A->real) IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> (f:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               ->complex)
                  (ring_matrix_mul (adele_ring k)
                    (ring_matrix_map (adele_map k) q) g) = f g) /\
     (a:int) * d - b * c = &1`,
    mk_conj(list_mk_icomb "IN" [em'; list_mk_icomb "group_carrier" [ga]],
     let y = mk_var("y",type_of em) in
     mk_forall(y, mk_imp(list_mk_icomb "IN"
                           [y; list_mk_icomb "group_carrier" [ga]],
       mk_eq(mk_comb(ff,list_mk_icomb "ring_matrix_mul"
                            [`adele_ring (k:A ring)`; x0; y]),
             mk_comb(ff,list_mk_icomb "ring_matrix_mul"
                            [`adele_ring (k:A ring)`; em'; y]))))))) in
  prove(stm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P:num->num->bool.
      (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> P i j) <=>
      P 1 1 /\ P 1 2 /\ P 2 1 /\ P 2 2`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE
     `1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2 <=>
      (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `d:int`]
               FIN_PART_INT_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `d:int`; `--b:int`; `--c:int`; `a:int`]
               FIN_PART_INT_GL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
    INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `d:int`]
               FIN_PART_INT_ADJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
                 `ring_mat2 (ring_of_int k a) (ring_of_int k b)
                            (ring_of_int k c) (ring_of_int k d):A^2^2`;
                 `ring_mat2 (Cx(real_of_int a)) (Cx(real_of_int b))
                            (Cx(real_of_int c)) (Cx(real_of_int d))`]
                ADELE_MAP_ARCH_FIN_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_OF_INT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ; complex_embeddings; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT o
               CONJUNCT1 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [ga; ff; dm; em; x0] GROUP_INVARIANCE_SHIFT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[glmul] THEN ASM_SMT_TAC[INT_MAT2_GL];
      SUBGOAL_THEN `ring_homomorphism(k:A ring,adele_ring k) (adele_map k)`
      MP_TAC THENL
       [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
        ASM_SIMP_TAC[ring_monomorphism];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
                   GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[INT_MAT2_GL];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX];
        SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
        REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM CX_MUL;
                    GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
        REWRITE_TAC[GSYM int_mul_th] THEN
        SUBGOAL_THEN `real_of_int((a:int) * d) - real_of_int(b * c) = &1`
        MP_TAC THENL
         [REWRITE_TAC[GSYM int_sub_th] THEN ASM_REWRITE_TAC[int_of_num_th];
          REAL_ARITH_TAC]];
      REWRITE_TAC[glmul] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [ga; em; em'] GROUP_LINV_EQ) THEN
  ASM_REWRITE_TAC[glmul; glid] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[]);;

let IWASAWA_SECTION_MOEBIUS = prove
 (`!(a:int) (b:int) (c:int) (d:int) (z:complex).
        a * d - b * c = &1 /\ &0 < Im z
        ==> ~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0)) /\
            ring_matrix_mul complex_ring
              (ring_mat2 (Cx(real_of_int a)) (Cx(real_of_int b))
                         (Cx(real_of_int c)) (Cx(real_of_int d)))
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2) =
            ring_matrix_mul complex_ring
              ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d) z)$i$j)):
               complex^2^2)
              (ring_mat2 (Cx(Re(automorphy_factor (ring_mat2 a b c d) z)))
                         (--Cx(Im(automorphy_factor (ring_mat2 a b c d) z)))
                         (Cx(Im(automorphy_factor (ring_mat2 a b c d) z)))
                         (Cx(Re(automorphy_factor (ring_mat2 a b c d) z))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))` ASSUME_TAC
  THENL
   [REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX;
                IM_MUL_CX;
                RE_CX; IM_CX] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `real_of_int c = &0` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; REAL_ADD_RID]; ALL_TAC] THEN
    SUBGOAL_THEN `real_of_int d = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_MUL_LZERO; REAL_ADD_LID]; ALL_TAC] THEN
    UNDISCH_TAC
     `real_of_int a * real_of_int d - real_of_int b * real_of_int c = &1` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `fractional_linear (ring_mat2 a b c d) z *
       automorphy_factor (ring_mat2 a b c d) z =
    Cx(real_of_int a) * z + Cx(real_of_int b)`
  MP_TAC THENL
   [UNDISCH_TAC `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))` THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `automorphy_factor (ring_mat2 a b c d) z =
       Cx(real_of_int c) * z + Cx(real_of_int d)`
  MP_TAC THENL [REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2]; ALL_TAC] THEN
  SPEC_TAC(`fractional_linear (ring_mat2 a b c d) z`,`w:complex`) THEN
  SPEC_TAC(`automorphy_factor (ring_mat2 a b c d) z`,`j:complex`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(AP_TERM `Re` th) THEN MP_TAC(AP_TERM `Im` th))
      THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `Re` th) THEN MP_TAC(AP_TERM `Im` th)
      THEN
                          ASSUME_TAC th) THEN
  REWRITE_TAC[RE_MUL_CX; IM_MUL_CX; complex_mul; RE; IM; RE_ADD; IM_ADD;
      RE_MUL_CX; IM_MUL_CX;
              RE_CX; IM_CX] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RE_MUL_CX; IM_MUL_CX; complex_mul; RE; IM;
      RE_ADD; IM_ADD; RE_MUL_CX;
                            IM_MUL_CX; RE_CX; IM_CX]) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[CART_EQ] THEN REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
  ONCE_REWRITE_TAC[CART_EQ] THEN REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[ASSUME `!m:complex^2^2. ring_matrix complex_ring m`;
           RING_MATRIX_MUL_2; LAMBDA_BETA; DIMINDEX_2; ARITH;
               iwasawa_section_gl; RING_MAT2_COMPONENT;
               COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_NEG; CX_INJ] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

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
               COMPLEX_ADD_RID; COMPLEX_ADD_LID]);;

let RAT_INT_MAT2_FIN_IN_FINITE_LEVEL_ZERO = prove
 (`!a b c d:int.
     a * d - b * c = &1
     ==> ((lambda i j. finite_adele_map
                        (ring_of_integers rational_field,rational_field) I
                        ((ring_mat2 (ring_of_int rational_field d)
                            (ring_of_int rational_field (--b))
                            (ring_of_int rational_field (--c))
                            (ring_of_int rational_field a)
                          :real^2^2)$i$j))
          :((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) IN
         finite_level_zero (ring_of_integers rational_field)
                           (ring_carrier(ring_of_integers rational_field))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 RATIONAL_FIELD_ADELIC))) THEN
  SUBGOAL_THEN `!n. integer(ring_of_int rational_field n)` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
    REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. finite_adele_map (ring_of_integers rational_field,rational_field) I
          (ring_of_int rational_field n) IN
        integral_finite_adeles (ring_of_integers rational_field) /\
        finite_adele_map (ring_of_integers rational_field,rational_field) I
          (ring_of_int rational_field n) IN
        finite_adele_ideal_ball (ring_of_integers rational_field)
          (ring_carrier(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers rational_field,rational_field) I
        (ring_of_int rational_field n) IN
      integral_finite_adeles (ring_of_integers rational_field) /\
      finite_adele_map (ring_of_integers rational_field,rational_field) I
        (ring_of_int rational_field n) IN
      ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
    MP_TAC THENL
     [ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGER] THEN
      UNDISCH_TAC
       `ring_homomorphism
         (rational_field,finite_adele_ring(ring_of_integers rational_field))
         (finite_adele_map(ring_of_integers rational_field,rational_field) I)`
      THEN REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    REWRITE_TAC[integral_finite_adeles; finite_adele_ideal_ball;
                IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:real->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ideal_generated (adic_completion_ring (ring_of_integers rational_field)
         q)
       (IMAGE (adic_completion_ring_map (ring_of_integers rational_field) q)
              (ring_carrier(ring_of_integers rational_field))) =
      ring_carrier(adic_completion_ring (ring_of_integers rational_field) q)`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_IDEAL_EQ_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN REWRITE_TAC[RING_1; IN_IMAGE]
          THEN
      EXISTS_TAC `ring_1(ring_of_integers rational_field)` THEN
      REWRITE_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      FIRST_X_ASSUM(MP_TAC o SPEC `q:real->bool`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_of_int rational_field d) (ring_of_int rational_field
       (--b))
              (ring_of_int rational_field (--c)) (ring_of_int rational_field
                  a)
    IN group_carrier(general_linear_group rational_field) /\
    ring_matrix_inv rational_field
     (ring_mat2 (ring_of_int rational_field d) (ring_of_int rational_field
         (--b))
                (ring_of_int rational_field (--c)) (ring_of_int rational_field
                    a)) =
    ring_mat2 (ring_of_int rational_field a) (ring_of_int rational_field b)
              (ring_of_int rational_field c) (ring_of_int rational_field d)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
                RING_OF_INT] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_INV_MAT2; RING_OF_INT] THEN
    REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB] THEN
    SUBGOAL_THEN `d * a - --b * --c:int = &1` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INT_1; RING_UNIT_1; RING_INV_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_OF_INT; RING_NEG] THEN
    REWRITE_TAC[GSYM RING_OF_INT_NEG; INT_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group rational_field:(real^2^2)group,
      general_linear_group (finite_adele_ring(ring_of_integers
          rational_field)))
     (ring_matrix_map
       (finite_adele_map (ring_of_integers rational_field,rational_field) I))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN
  SUBGOAL_THEN
   `ring_matrix_map
     (finite_adele_map (ring_of_integers rational_field,rational_field) I)
     (ring_mat2 (ring_of_int rational_field d) (ring_of_int rational_field
         (--b))
                (ring_of_int rational_field (--c)) (ring_of_int rational_field
                    a))
    IN group_carrier
        (general_linear_group(finite_adele_ring(ring_of_integers
            rational_field)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finite_level_zero; IN_ELIM_THM; finite_level_zero_matrix] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `ring_mat2 (ring_of_int rational_field d) (ring_of_int rational_field
       (--b))
              (ring_of_int rational_field (--c)) (ring_of_int rational_field
                  a)`
   o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH;
               RING_MAT2_COMPONENT] THEN
  REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
    [ASM_ARITH_TAC; STRIP_TAC] THEN
   ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT]));;

let RAT_IDEAL_NORM_DIVIDES_IMP_IN = prove
 (`!(N:real->bool) (c:int).
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     &(ideal_norm (ring_of_integers rational_field) N) divides c
     ==> ring_of_int rational_field c IN N`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST1_TAC o REWRITE_RULE[int_divides])
      THEN
  SUBGOAL_THEN
   `ring_of_num (ring_of_integers rational_field)
      (ideal_norm (ring_of_integers rational_field) N) IN N`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_NORM_IN_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_int rational_field
      (&(ideal_norm (ring_of_integers rational_field) N) * q) =
    ring_mul (ring_of_integers rational_field)
      (ring_of_int (ring_of_integers rational_field)
         (&(ideal_norm (ring_of_integers rational_field) N)))
      (ring_of_int (ring_of_integers rational_field) q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_MUL] THEN
    REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the proof of WEIGHT_ONE_CUSP_FORM_OF_REALIZATION, in the    *)
(* order of the proof. They are top-level theorems, so that the weight n     *)
(* form of the descent can use them (FLT/ltdescentweight.ml). The            *)
(* theorem itself is the last one of the file.                               *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_IDEAL_OUTSIDE_BEZOUT = prove
 (`!r q a:A.
        maximal_ideal r q /\ a IN ring_carrier r /\ ~(a IN q)
        ==> ?y z. y IN ring_carrier r /\ z IN q /\
                  ring_add r (ring_mul r a y) z = ring_1 r`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
  REWRITE_TAC[proper_ideal; NOT_EXISTS_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ideal_generated r ((a:A) INSERT q)`) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN `(a:A) INSERT q SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[INSERT_SUBSET; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) PSUBSET ideal_generated r (a INSERT q)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[PSUBSET_ALT; SUBSET] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC
         THEN
      ASM_REWRITE_TAC[IN_INSERT];
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated r ((a:A) INSERT q) SUBSET ring_carrier r`
  ASSUME_TAC THENL
   [MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED]; ALL_TAC]
       THEN
  ASM_REWRITE_TAC[PSUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 r:A` o REWRITE_RULE[EXTENSION]) THEN
  REWRITE_TAC[RING_1] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_INSERT; IDEAL_GENERATED_SING;
               IDEAL_GENERATED_RING_IDEAL] THEN
  REWRITE_TAC[ring_setadd; IN_ELIM_THM; ring_divides] THEN
  ASM_MESON_TAC[]) ;;

let ADIC_COMPLETION_IDEAL_OUTSIDE_FULL = prove
 (`!(r:A ring) n q a.
        ring_ideal r n /\ maximal_ideal r q /\ a IN n /\ ~(a IN q)
        ==> ideal_generated (adic_completion_ring r q)
              (IMAGE (adic_completion_ring_map r q) n) =
            ring_carrier(adic_completion_ring r q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`; `a:A`]
    MAXIMAL_IDEAL_OUTSIDE_BEZOUT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  ABBREV_TAC `C = adic_completion_ring (r:A ring) q` THEN
  ABBREV_TAC `m = adic_completion_ring_map (r:A ring) q` THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`; `ring_neg r z:A`;
                 `ring_1 (adic_completion_ring (r:A ring) q)`]
    ADIC_COMPLETION_RING_UNIT_ADD_IDEAL) THEN
  ASM_SIMP_TAC[RING_1; IN_RING_IDEAL_NEG] THEN
  SUBGOAL_THEN
   `ring_add C (ring_1 C)
      (ring_mul C (ring_neg C ((m:A->num->A->bool) z)) (ring_1 C)) =
    ring_mul C (m a) (m y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RID; RING_NEG] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `m:A->num->A->bool`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`C:(num->A->bool)ring`; `ring_mul C ((m:A->num->A->bool) a)
        (m y)`;
                   `(m:A->num->A->bool) z`]
      (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
         ==> ring_add r (ring_add r x y) (ring_neg r y) = x`)) THEN
    ASM_SIMP_TAC[RING_MUL];
    DISCH_TAC] THEN
  ABBREV_TAC `J = ideal_generated C (IMAGE (m:A->num->A->bool) n)` THEN
  SUBGOAL_THEN `ring_ideal C (J:(num->A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul C ((m:A->num->A->bool) a) (m y) IN J` ASSUME_TAC
      THENL
   [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC]
        THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
  SUBGOAL_THEN `ring_1 C = ring_mul C (ring_mul C ((m:A->num->A->bool) a) (m
      y))
                  (ring_inv C (ring_mul C (m a) (m y)))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_INV; RING_MUL]) ;;

let FINITE_ADELE_IDEAL_BALL_LOCAL = prove
 (`!(r:A ring) n (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ ring_ideal r n /\
        x IN integral_finite_adeles r /\
        (!q. prime_ideal r q /\ ~(q = {ring_0 r}) /\ n SUBSET q
             ==> x q IN
                 IMAGE (ring_fractionate (adic_completion_ring r q)
                         {a | ring_regular (adic_completion_ring r q) a})
                       (ideal_generated (adic_completion_ring r q)
                         (IMAGE (adic_completion_ring_map r q) n)))
        ==> x IN finite_adele_ideal_ball r n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(n:A->bool) SUBSET q` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
    REWRITE_RULE[SUBSET; NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(ISPECL [`r:A ring`; `n:A->bool`; `q:A->bool`; `a:A`]
    ADIC_COMPLETION_IDEAL_OUTSIDE_FULL) THEN
  ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    integral_finite_adeles r` THEN
  REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]) ;;

let FINITE_ADELE_VALUATION_ZERO_INTEGRAL = prove
 (`!(r:A ring) (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
     dedekind_domain r /\ ring_unit (finite_adele_ring r) e /\
     (!P. prime_ideal r P /\ ~(P = {ring_0 r})
          ==> finite_adele_valuation r P e = &0)
     ==> e IN integral_finite_adeles r /\
         ring_inv (finite_adele_ring r) e IN integral_finite_adeles r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
      `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_finite_adeles (r:A ring) subring_of finite_adele_ring
      r`
  ASSUME_TAC THENL [ASM_MESON_TAC[INTEGRAL_FINITE_ADELES_SUBRING]; ALL_TAC]
      THEN
  SUBGOAL_THEN
   `ring_inv (finite_adele_ring r) e =
    ring_inv (subring_generated (finite_adele_ring r)
               (integral_finite_adeles r))
             (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    MP_TAC(ISPECL [`subring_generated (finite_adele_ring (r:A ring))
                     (integral_finite_adeles r)`;
                   `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s t x:B. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ring_carrier(subring_generated (finite_adele_ring (r:A ring))
                  (integral_finite_adeles r))` THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV;
                 RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (finite_adele_ring (r:A ring))
                  (integral_finite_adeles r)) = integral_finite_adeles r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  CONJ_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]) ;;

let lemma_fin_ops_at = prove
   (`!(r:A ring) a b P.
       prime_ideal r P /\ ~(P = {ring_0 r})
       ==> ring_mul (finite_adele_ring r) a b P =
           ring_mul (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
           (ring_unit (finite_adele_ring r) a
            ==> ring_inv (finite_adele_ring r) a P =
                ring_inv (fraction_ring(adic_completion_ring r P)) (a P))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c d. ring_mul (finite_adele_ring(r:A ring)) c d (P:A->bool) =
            ring_mul (fraction_ring(adic_completion_ring r P)) (c P) (d P)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`finite_adele_ring(r:A ring)`;
                   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
                  RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier(finite_adele_ring(r:A ring))
          ==> z (P:A->bool) IN ring_carrier(fraction_ring(adic_completion_ring
              r
              P))`
     (fun th -> ASM_MESON_TAC[th; RING_INV; RING_UNIT_IN_CARRIER]) THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[]) ;;

let lemma_char = prove
   (`!p. prime p
         ==> ring_char(quotient_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field)
                 {&p:real})) = p`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR) ;;

let lemma_val_char = prove
   (`!P Q. prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)}) /\
           prime_ideal (ring_of_integers rational_field) Q /\
           ~(Q = {ring_0(ring_of_integers rational_field)})
           ==> dedekind_valuation (ring_of_integers rational_field,
               rational_field)
                 I P (&(ring_char(quotient_ring
                         (ring_of_integers rational_field) Q))) =
               if Q = P then &1 else &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?q. prime q /\
                      Q = ideal_generated (ring_of_integers rational_field)
                            {&q:real}`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC]
        THEN
    SUBGOAL_THEN
     `ring_char(quotient_ring (ring_of_integers rational_field) Q) = q`
    SUBST1_TAC THENL [ASM_MESON_TAC[lemma_char]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `&q:real`]
                  DEDEKIND_VALUATION_IMAGE) THEN
    REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                      RAT_IDELE_ADIC_OPS; REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[field_of_fractions; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                    PRIME_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers rational_field) {&q:real} = Q`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                   `Q:real->bool`] IDEAL_VALUATION_PRIME) THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) ;;

let lemma_vcomp = prove
   (`!r P (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) y.
          x P = y P
          ==> finite_adele_valuation r P x = finite_adele_valuation r P y`,
    SIMP_TAC[finite_adele_valuation]) ;;

let HECKE_GENERATOR_DET_UNIFORMIZER = prove
 (`!(k:A ring) (P:A->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k})
       ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
           (ring_1(infinite_adele_ring k),
            RESTRICTION {Q:A->bool | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
              (\Q:A->bool.
                 if Q = P
                 then finite_adele_map (ring_of_integers k,k) I
                       (@w. w IN ring_carrier(ring_of_integers k) /\
                            ~(w = ring_0 k) /\
                            dedekind_valuation (ring_of_integers k,k) I P w =
                            &1) P
                 else ring_1(fraction_ring(adic_completion_ring
                            (ring_of_integers k) Q))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
      (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
      (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
               LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                  finite_adele_splice; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO] THEN
    SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[PAIR_EQ; finite_adele_splice;
                FINITE_ADELE_RING; RESTRICTION_EXTENSION;
                CONJUNCT1 RING_OF_INTEGERS] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]) ;;

let lemma_vx = prove
   (`!p (Q:real->bool).
       prime p /\ prime_ideal (ring_of_integers rational_field) Q /\
       ~(Q = {ring_0(ring_of_integers rational_field)})
       ==> finite_adele_valuation (ring_of_integers rational_field) Q
             (SND(ring_matrix_det (adele_ring rational_field)
                   (hecke_generator rational_field
                     (ideal_generated (ring_of_integers rational_field)
                       {&p:real})))) =
           (if Q = ideal_generated (ring_of_integers rational_field) {&p:real}
            then &1 else &0):int`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 rational_field = ring_0(ring_of_integers
        rational_field)`
    ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field)
        {&p:real}`
    THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field) P /\
      ~(P = {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:real. w IN ring_carrier(ring_of_integers rational_field) /\
               ~(w = ring_0(ring_of_integers rational_field)) /\
               dedekind_valuation (ring_of_integers rational_field,
                                   rational_field) I P w = (&1:int)`
    MP_TAC THENL
     [EXISTS_TAC `&p:real` THEN
      SUBGOAL_THEN `ring_of_num rational_field p = &p:real` ASSUME_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
          [RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
        REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; REAL_RING_OF_NUM];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `&p:int`]
          RING_OF_INT_IN_RING_OF_INTEGERS) THEN
        ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
        REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ]
        THEN
        ASM_MESON_TAC[PRIME_IMP_NZ];
        MP_TAC(SPECL [`P:real->bool`; `P:real->bool`] lemma_val_char) THEN
        MP_TAC(SPEC `p:num` lemma_char) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `P:real->bool`]
      HECKE_GENERATOR_DET_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    SPEC_TAC(`@w:real. w IN ring_carrier(ring_of_integers rational_field) /\
                 ~(w = ring_0(ring_of_integers rational_field)) /\
                 dedekind_valuation (ring_of_integers rational_field,
                                     rational_field) I P w = (&1:int)`,
             `w:real`) THEN
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SND] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `finite_adele_valuation (ring_of_integers rational_field) P
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (w:real))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC lemma_vcomp THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
        W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MAP o
          lhand o snd) THEN
        ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
        ANTS_TAC THENL
         [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; SIMP_TAC[]]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `finite_adele_valuation (ring_of_integers rational_field) Q
         (ring_1(finite_adele_ring(ring_of_integers rational_field)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC lemma_vcomp THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; FINITE_ADELE_RING];
        ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1;
                     RATIONAL_INTEGERS_DEDEKIND_FRACTIONS]]]) ;;

let lemma_yv = prove
   (`!p. prime p
         ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
               (ring_mul (finite_adele_ring(ring_of_integers rational_field))
                 (finite_adele_map (ring_of_integers rational_field,
                                    rational_field) I (&p:real))
                 (ring_inv (finite_adele_ring(ring_of_integers
                     rational_field))
                   (SND(ring_matrix_det (adele_ring rational_field)
 (hecke_generator rational_field
 (ideal_generated (ring_of_integers rational_field) {&p:real})))))) /\
             (!Q. prime_ideal (ring_of_integers rational_field) Q /\
                  ~(Q = {ring_0(ring_of_integers rational_field)})
                  ==> finite_adele_valuation (ring_of_integers rational_field)
                      Q
                       (ring_mul
                         (finite_adele_ring(ring_of_integers rational_field))
                         (finite_adele_map (ring_of_integers rational_field,
                                            rational_field) I (&p:real))
                         (ring_inv
                           (finite_adele_ring(ring_of_integers
                               rational_field))
                           (SND(ring_matrix_det (adele_ring rational_field)
 (hecke_generator rational_field
 (ideal_generated (ring_of_integers rational_field) {&p:real})))))) = &0) /\
             (!Q. prime_ideal (ring_of_integers rational_field) Q /\
                  ~(Q = {ring_0(ring_of_integers rational_field)}) /\
                  ~((&p:real) IN Q)
                  ==> ring_mul
                        (finite_adele_ring(ring_of_integers rational_field))
                        (finite_adele_map (ring_of_integers rational_field,
                                           rational_field) I (&p:real))
                        (ring_inv
                          (finite_adele_ring(ring_of_integers rational_field))
                          (SND(ring_matrix_det (adele_ring rational_field)
 (hecke_generator rational_field
 (ideal_generated (ring_of_integers rational_field) {&p:real}))))) Q =
                      finite_adele_map (ring_of_integers rational_field,
                                        rational_field) I (&p:real) Q)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:num` lemma_vx) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field)
        {&p:real}`
    THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field) P /\
      ~(P = {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) x
        ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
                      (SND x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (SND(ring_matrix_det (adele_ring rational_field)
          (hecke_generator rational_field P)))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `P:real->bool`] HECKE_GENERATOR) THEN
      SUBGOAL_THEN
       `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
          GENERAL_LINEAR_GROUP;
                      IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field /\
                  ~((&p:real) = ring_0 rational_field)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                  REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (&p:real))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `&p:real`] RING_UNIT_ADELE_MAP) THEN
      ASM_SIMP_TAC[adele_map; adele_ring; RING_UNIT_PROD_RING;
                   NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
                   FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN CONJ_TAC THENL
     [X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MUL_UNIT; RING_UNIT_INV;
                   FINITE_ADELE_VALUATION_INV;
                   RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MAP o
        lhand o lhand o snd) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`Q:real->bool`; `P:real->bool`] lemma_val_char) THEN
      MP_TAC(SPEC `p:num` lemma_char) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC `Q:real->bool = P` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Q:real->bool = P)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((&p:real) IN P)` THEN
        EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER; IN_SING; NOT_IN_EMPTY]
          (ISPECL [`ring_of_integers rational_field`; `{&p:real}`]
            IDEAL_GENERATED_INC_GEN)) THEN
        MP_TAC(ISPECL [`rational_field`; `&p:int`]
          RING_OF_INT_IN_RING_OF_INTEGERS) THEN
        SUBGOAL_THEN `ring_of_num rational_field p = &p:real` ASSUME_TAC THENL
         [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
            [RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
          REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; REAL_RING_OF_NUM];
          ASM_REWRITE_TAC[RING_OF_INT_OF_NUM]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[lemma_fin_ops_at] THEN
      MP_TAC(ISPECL [`rational_field`; `P:real->bool`]
        HECKE_GENERATOR_DET_UNIFORMIZER) THEN
      SUBGOAL_THEN
       `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SND] THEN
      SUBGOAL_THEN
       `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `finite_adele_map (ring_of_integers rational_field,rational_field) I
          (&p:real) Q IN
        ring_carrier(fraction_ring(adic_completion_ring
          (ring_of_integers rational_field) Q))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_unit (finite_adele_ring(ring_of_integers rational_field))
            (finite_adele_map (ring_of_integers rational_field,rational_field)
              I (&p:real))` THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
        REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_INV_1; RING_MUL_RID]]]) ;;

let FINITE_UNIT_PRIME_PRODUCT = prove
 (`!(xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool)->complex) (chi:num->complex) K.
 xi(ring_1(adele_ring rational_field)) = Cx(&1) /\
 (!x y. ring_unit (adele_ring rational_field) x /\
        ring_unit (adele_ring rational_field) y
        ==> xi(ring_mul (adele_ring rational_field) x y) = xi x * xi y) /\
 chi 1 = Cx(&1) /\ (!a b. chi(a * b) = chi a * chi b) /\
 (!p. prime p /\ coprime(p,K)
      ==> xi(ring_1(infinite_adele_ring rational_field),
(ring_mul (finite_adele_ring(ring_of_integers rational_field))
  (finite_adele_map (ring_of_integers rational_field,rational_field) I
      (&p:real))
  (ring_inv (finite_adele_ring(ring_of_integers rational_field))
   (SND(ring_matrix_det (adele_ring rational_field)
    (hecke_generator rational_field
     (ideal_generated (ring_of_integers rational_field) {&p:real}))))))) = chi
         p)
 ==> !m. ~(m = 0) /\ coprime(m,K)
     ==> ?e:(real->bool)->(num->real->bool)#(num->real->bool)->bool.
          ring_unit (finite_adele_ring(ring_of_integers rational_field)) e /\
          (!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q =
              {ring_0 (ring_of_integers rational_field)})
               ==> finite_adele_valuation (ring_of_integers rational_field) Q
                   e = &0) /\
          (!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q =
              {ring_0 (ring_of_integers rational_field)}) /\
               ~((&m:real) IN Q)
               ==> e Q = (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I (&m)) Q) /\
          xi(ring_1(infinite_adele_ring rational_field),e) = chi m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    DISCH_TAC THEN
    EXISTS_TAC `ring_1(finite_adele_ring(ring_of_integers rational_field))`
        THEN
    REWRITE_TAC[RING_UNIT_1] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[FINITE_ADELE_VALUATION_1;
         RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
      REPEAT STRIP_TAC THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
       (MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
         RATIONAL_INTEGERS_DEDEKIND_FRACTIONS)) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      REFL_TAC;
      SUBGOAL_THEN
       `(ring_1(infinite_adele_ring rational_field),
         ring_1(finite_adele_ring(ring_of_integers rational_field))) =
        ring_1(adele_ring rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[adele_ring; PROD_RING];
          ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[COPRIME_LMUL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `p:num` lemma_yv) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool)->complex)
     (ring_1(infinite_adele_ring rational_field),
       ring_mul (finite_adele_ring(ring_of_integers rational_field))
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (&p:real))
         (ring_inv (finite_adele_ring(ring_of_integers rational_field))
           (SND(ring_matrix_det (adele_ring rational_field)
             (hecke_generator rational_field
               (ideal_generated (ring_of_integers rational_field)
                 {&p:real})))))) = chi p`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `v = ring_mul (finite_adele_ring(ring_of_integers rational_field))
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (&p:real))
         (ring_inv (finite_adele_ring(ring_of_integers rational_field))
           (SND(ring_matrix_det (adele_ring rational_field)
             (hecke_generator rational_field
               (ideal_generated (ring_of_integers rational_field)
                 {&p:real})))))` THEN
  EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers rational_field))
                v (e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                    THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MUL_UNIT;
                 RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; INT_ADD_LID];
    X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((&p:real) IN Q) /\ ~((&n:real) IN Q)` STRIP_ASSUME_TAC
        THENL
     [UNDISCH_TAC `~((&(p * n):real) IN Q)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `Q:real->bool`;
                     `&p:real`; `&n:real`] IN_RING_IDEAL_LMUL) THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `Q:real->bool`;
                     `&p:real`; `&n:real`] IN_RING_IDEAL_RMUL) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RAT_IDELE_ADIC_OPS;
                   RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED]
                       THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[lemma_fin_ops_at] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
         RATIONAL_INTEGERS_DEDEKIND_FRACTIONS)) THEN
    DISCH_THEN(MP_TAC o SPECL [`&p:real`; `&n:real`]) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                REAL_OF_NUM_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[lemma_fin_ops_at];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_1(infinite_adele_ring rational_field),
     ring_mul (finite_adele_ring(ring_of_integers rational_field)) v
       (e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
    ring_mul (adele_ring rational_field)
      (ring_1(infinite_adele_ring rational_field),v)
      (ring_1(infinite_adele_ring rational_field),e)`
  SUBST1_TAC THENL
   [SIMP_TAC[adele_ring; PROD_RING; RING_MUL_LID; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADELE_RING_UNIT_ONE_FINITE]) ;;

let lemma_notin = prove
 (`!(Q:real->bool) m N.
     prime_ideal (ring_of_integers rational_field) Q /\
     ring_of_int rational_field (&N) IN Q /\ coprime(m,N)
     ==> ~(ring_of_int rational_field (&m) IN Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_coprime] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`) o
    MATCH_MP (INTEGER_RULE `coprime(a:int,b) ==> ?x y. a * x + b * y = &1`))
        THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!z. ring_of_int (ring_of_integers rational_field) z =
                    ring_of_int rational_field z` ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED]; ALL_TAC]
       THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [prime_ideal]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [proper_ideal]) THEN
  SUBGOAL_THEN `ring_1 (ring_of_integers rational_field) IN (Q:real->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_1 (ring_of_integers rational_field) =
      ring_add (ring_of_integers rational_field)
       (ring_mul (ring_of_integers rational_field)
         (ring_of_int (ring_of_integers rational_field) (&m))
         (ring_of_int (ring_of_integers rational_field) x))
       (ring_mul (ring_of_integers rational_field)
         (ring_of_int (ring_of_integers rational_field) (&N))
         (ring_of_int (ring_of_integers rational_field) y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD] THEN
      UNDISCH_TAC `&m * x + &N * y:int = &1` THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    REWRITE_TAC[RING_OF_INT] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(Q:real->bool) PSUBSET ring_carrier(ring_of_integers
      rational_field)` THEN
  REWRITE_TAC[PSUBSET_ALT] THEN DISCH_THEN(X_CHOOSE_THEN `z:real`
      STRIP_ASSUME_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `~((z:real) IN Q)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `z = ring_mul (ring_of_integers rational_field) z
                      (ring_1 (ring_of_integers rational_field))` SUBST1_TAC
                          THENL
   [ASM_SIMP_TAC[RING_MUL_RID]; ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]]) ;;

let RAT_IDEAL_IN_IMP_NORM_DIVIDES = prove
 (`!(N:real->bool) (c:int).
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     ring_of_int rational_field c IN N
     ==> &(ideal_norm (ring_of_integers rational_field) N) divides c`,
  let lemma_z = prove
   (`!m:int. ring_of_int (ring_of_integers rational_field) m =
             ring_of_int rational_field m`,
    REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED])
  and lemma_rn = prove
   (`!j. ring_of_num rational_field j = &j`,
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_SUC])
  and lemma_ps = prove
   (`subfield_generated rational_field {} =
     rational_field`,
    MP_TAC(ISPECL [`real_ring`; `{}:real->bool`]
      PRIME_SUBFIELD_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers rational_field) N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  ABBREV_TAC `n = ideal_norm (ring_of_integers rational_field) N` THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int rational_field (&n) IN N` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `N:real->bool`]
      IDEAL_NORM_IN_IDEAL) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; lemma_z];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. gcd(c:int,&n) = &m` (X_CHOOSE_TAC `m:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_GCD_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `gcd(c:int,&n) = &0` THEN
    REWRITE_TAC[INT_GCD_EQ_0; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int rational_field (&m) IN N` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:int`; `&n:int`] INT_GCD_BEZOUT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` SUBST1_TAC)) THEN
    REWRITE_TAC[GSYM lemma_z; RING_OF_INT_ADD; RING_OF_INT_MUL] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    REWRITE_TAC[RING_OF_INT] THEN ASM_REWRITE_TAC[lemma_z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int rational_field (&m) IN
    ring_carrier(ring_of_integers rational_field)`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM lemma_z; RING_OF_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `&m:int`]
    RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; INT_OF_NUM_EQ; lemma_ps;
               EXTENSION_DEGREE_REFL; FIELD_RATIONAL_FIELD; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM; EXP_1] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
                 `ideal_generated (ring_of_integers rational_field)
                    {ring_of_int rational_field (&m)}`;
                 `N:real->bool`]
    IDEAL_NORM_SUBSET_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET;
                                                                EMPTY_SUBSET];
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                   RING_IDEAL_IDEAL_GENERATED;
                   RING_OF_INTEGERS_IDEAL_GENERATED_SING_EQ_0] THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; lemma_rn; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[num_divides] THEN DISCH_TAC THEN
  MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&m:int` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `gcd(c:int,&n) = &m` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INT_GCD_DIVIDES]) ;;

let RAT_PRIME_IDEAL_NORM = prove
 (`!p. prime p
       ==> prime_ideal (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) /\
           ~(ideal_generated (ring_of_integers rational_field) {&p} =
             {ring_0 rational_field}) /\
           ideal_norm (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) = p`,
  let lemma_ri = prove
  (`!p a. real_of_int a IN
           ideal_generated (ring_of_integers rational_field) {&p} <=>
           (&p:int) divides a`,
   (* Library/rational_field.ml *)
   ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED)
  and lemma_rn = prove
   (`!j. ring_of_num rational_field j = &j`,
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_SUC])
  and lemma_ps = prove
   (`subfield_generated rational_field {} =
     rational_field`,
    MP_TAC(ISPECL [`real_ring`; `{}:real->bool`]
      PRIME_SUBFIELD_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ]) in
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field)
      (ideal_generated (ring_of_integers rational_field) {&p}) /\
    ~(ideal_generated (ring_of_integers rational_field) {&p} =
      {ring_0 rational_field})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[prime_ideal; proper_ideal; RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[PSUBSET; IDEAL_GENERATED_SUBSET] THEN CONJ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `real_of_int(&1)` o
          GEN_REWRITE_RULE I [EXTENSION]) THEN
        REWRITE_TAC[lemma_ri; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                    INTEGER_REAL_OF_INT; GSYM num_divides; DIVIDES_ONE] THEN
        ASM_MESON_TAC[PRIME_1];
        REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; RING_OF_INTEGERS;
                    RATIONAL_FIELD_CLAUSES] THEN
        REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
        DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_OF_INT_OF_REAL) THEN
        DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_OF_INT_OF_REAL) THEN
        REWRITE_TAC[GSYM int_mul_th; lemma_ri] THEN
        ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]];
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `&p:real`]
        IDEAL_GENERATED_EQ_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                  RATIONAL_FIELD_CLAUSES; INTEGER_CLOSED; REAL_OF_NUM_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `&p:int`]
    RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; INT_OF_NUM_EQ;
      PRIME_IMP_NZ;
               RING_OF_INT_OF_NUM; lemma_rn; lemma_ps; EXTENSION_DEGREE_REFL;
               FIELD_RATIONAL_FIELD; INT_ABS_NUM; NUM_OF_INT_OF_NUM; EXP_1])
                   ;;

let FIN_SCALAR_SPLIT = prove
 (`!(k:A ring) e (x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> x$i$j IN ring_carrier(finite_adele_ring(ring_of_integers k)))
     ==> ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                        else ring_0 (infinite_adele_ring k)),
                       x$i$j)
          :(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
         ring_matrix_mul (adele_ring k)
          (ring_matrix_scalar (adele_ring k)
            (ring_1(infinite_adele_ring k),e))
          (lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                        else ring_0 (infinite_adele_ring k)),
                       ring_mul (finite_adele_ring(ring_of_integers k))
                        (ring_inv (finite_adele_ring(ring_of_integers k)) e)
                        (x$i$j))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o lhand o rand)
     (SPEC_ALL RING_MATRIX_MUL_SCALAR) o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_1] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; PROD_RING; IN_CROSS] THEN
    SUBGOAL_THEN `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
  REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
  REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN SIMP_TAC[RING_MUL_LID; RING_0; RING_1];
    SUBGOAL_THEN `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring(ring_of_integers(k:A ring))) /\
       (x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$i' IN
       ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID]]) ;;

let FIN_ADJ_SCALAR_SPLIT = prove
 (`!(k:A ring) (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    (a:int) (b:int) (c:int) (d:int).
     number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) e
     ==> ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                        else ring_0 (infinite_adele_ring k)),
                       finite_adele_map (ring_of_integers k,k) I
                        ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                            (ring_of_int k (--c)) (ring_of_int k a)
                          :A^2^2)$i$j))
          :(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
         ring_matrix_mul (adele_ring k)
          (ring_matrix_scalar (adele_ring k)
            (ring_1(infinite_adele_ring k),e))
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        ring_mul (finite_adele_ring(ring_of_integers k))
                         (ring_inv (finite_adele_ring(ring_of_integers k)) e)
                         (finite_adele_map (ring_of_integers k,k) I
                          ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                            (ring_of_int k (--c)) (ring_of_int k a)
                            :A^2^2)$i$j)))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) (I:A->A))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                  RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `(lambda i j. finite_adele_map (ring_of_integers k,k) I
                   ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                            (ring_of_int k (--c)) (ring_of_int k a)
                     :A^2^2)$i$j))
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
   FIN_SCALAR_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
                CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int (k:A ring) (d:int)`;
                   `ring_of_int (k:A ring) (--b)`; `ring_of_int (k:A ring)
                     (--c)`;
                   `ring_of_int (k:A ring) (a:int)`] RING_MATRIX_MAT2) THEN
    REWRITE_TAC[RING_OF_INT; ring_matrix; DIMINDEX_2] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2];
    AP_TERM_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2]]) ;;

let FIN_LEVEL_ONE_SCALED =
  let j1 = RING_RULE
   `!R a b c d x:B.
       a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
       d IN ring_carrier R /\ x IN ring_carrier R
       ==> ring_sub R (ring_mul R (ring_mul R x d) (ring_mul R x a))
            (ring_mul R (ring_mul R x (ring_neg R b))
                        (ring_mul R x (ring_neg R c))) =
           ring_mul R (ring_mul R x x)
            (ring_sub R (ring_mul R a d) (ring_mul R b c))`
  and j2 = RING_RULE
   `!R c x:B. c IN ring_carrier R /\ x IN ring_carrier R
              ==> ring_mul R x (ring_neg R c) = ring_mul R (ring_neg R x) c`
  and j3 = RING_RULE
   `!R a x y:B.
       a IN ring_carrier R /\ x IN ring_carrier R /\ y IN ring_carrier R
       ==> ring_sub R (ring_mul R x a) (ring_mul R y x) =
           ring_mul R x (ring_sub R a y)`
  and j4a = RING_RULE
   `!R a x y:B.
       a IN ring_carrier R /\ x IN ring_carrier R /\ y IN ring_carrier R
       ==> ring_mul R (ring_mul R y y) (ring_mul R x a) =
           ring_mul R y (ring_mul R (ring_mul R y x) a)`
  and j4b = RING_RULE
   `!R b x y:B.
       b IN ring_carrier R /\ x IN ring_carrier R /\ y IN ring_carrier R
       ==> ring_mul R (ring_mul R y y)
            (ring_neg R (ring_mul R x (ring_neg R b))) =
           ring_mul R y (ring_mul R (ring_mul R y x) b)`
  and j5 = RING_RULE
   `!R a b c d y:B.
       a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
       d IN ring_carrier R /\ y IN ring_carrier R
       ==> ring_sub R (ring_mul R y d)
            (ring_sub R (ring_mul R a d) (ring_mul R b c)) =
           ring_add R
            (ring_mul R (ring_neg R (ring_1 R))
                        (ring_mul R d (ring_sub R a y)))
            (ring_mul R b c)` in
  prove
 (`!(r:A ring) (n:A->bool)
    (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) a b c d.
     ring_unit (finite_adele_ring r) e /\
     e IN integral_finite_adeles r /\
     ring_inv (finite_adele_ring r) e IN integral_finite_adeles r /\
     a IN integral_finite_adeles r /\ b IN integral_finite_adeles r /\
     c IN integral_finite_adeles r /\ d IN integral_finite_adeles r /\
     ring_sub (finite_adele_ring r) (ring_mul (finite_adele_ring r) a d)
              (ring_mul (finite_adele_ring r) b c) =
     ring_1 (finite_adele_ring r) /\
     c IN finite_adele_ideal_ball r n /\
     ring_sub (finite_adele_ring r) a e IN finite_adele_ideal_ball r n
     ==> ring_mat2
          (ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) e)
              d)
          (ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) e)
                    (ring_neg (finite_adele_ring r) b))
          (ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) e)
                    (ring_neg (finite_adele_ring r) c))
          (ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) e)
              a)
         IN finite_level_one r n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:A->bool`] ADELICGL2_BALL_IDEAL) THEN
  STRIP_TAC THEN
  ABBREV_TAC `e' = ring_inv (finite_adele_ring r)
    (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN `ring_mul (finite_adele_ring r) e e' =
                ring_1 (finite_adele_ring r) /\
                ring_unit (finite_adele_ring r)
                  (e':(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN ASM_SIMP_TAC[RING_MUL_RINV; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN integral_finite_adeles r
                    ==> x IN ring_carrier (finite_adele_ring (r:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `a IN ring_carrier (finite_adele_ring (r:A ring)) /\
      b IN ring_carrier (finite_adele_ring (r:A ring)) /\
      c IN ring_carrier (finite_adele_ring (r:A ring)) /\
      d IN ring_carrier (finite_adele_ring (r:A ring)) /\
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
        (finite_adele_ring (r:A ring)) /\
      (e':(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
        (finite_adele_ring (r:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_sub (finite_adele_ring (r:A ring)) (ring_mul
    (finite_adele_ring (r:A ring)) (ring_mul (finite_adele_ring (r:A ring)) e'
    d) (ring_mul (finite_adele_ring (r:A ring)) e' a)) (ring_mul
    (finite_adele_ring (r:A ring)) (ring_mul (finite_adele_ring (r:A ring)) e'
    (ring_neg (finite_adele_ring (r:A ring)) b)) (ring_mul (finite_adele_ring
    (r:A ring)) e' (ring_neg (finite_adele_ring (r:A ring)) c)))) = (ring_mul
    (finite_adele_ring (r:A ring)) e' e')` ASSUME_TAC THENL
   [ASM_SIMP_TAC[j1; RING_MUL_RID; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (finite_adele_ring r) e' =
    (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_inv (finite_adele_ring r) (ring_mat2 (ring_mul
    (finite_adele_ring (r:A ring)) e' d) (ring_mul (finite_adele_ring (r:A
    ring)) e' (ring_neg (finite_adele_ring (r:A ring)) b)) (ring_mul
    (finite_adele_ring (r:A ring)) e' (ring_neg (finite_adele_ring (r:A ring))
    c)) (ring_mul (finite_adele_ring (r:A ring)) e' a)) = ring_mat2 (ring_mul
    (finite_adele_ring (r:A ring)) e a) (ring_mul (finite_adele_ring (r:A
        ring))
    e b) (ring_mul (finite_adele_ring (r:A ring)) e c) (ring_mul
    (finite_adele_ring (r:A ring)) e d)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MUL; RING_NEG; RING_INV_MUL] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[j4a; j4b; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_level_one; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MUL; RING_NEG;
               RING_UNIT_MUL; ADELICGL2_LEVEL_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[j2; RING_NEG];
    UNDISCH_TAC `ring_mul (finite_adele_ring r) e e' =
                 ring_1 (finite_adele_ring (r:A ring))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[j3];
    UNDISCH_TAC `ring_sub (finite_adele_ring r) (ring_mul (finite_adele_ring
        r)
      a d)
                  (ring_mul (finite_adele_ring r) b c) =
                 ring_1 (finite_adele_ring (r:A ring))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[j5]]) ;;

let ADELIC_LEVEL_ONE_SCALED = prove
 (`!(k:A ring) (n:A->bool)
    (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    (a:int) (b:int) (c:int) (d:int).
     number_field k /\ ring_ideal (ring_of_integers k) n /\
     ring_unit (finite_adele_ring(ring_of_integers (k:A ring))) e /\
     e IN integral_finite_adeles (ring_of_integers k) /\
     ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) e IN
       integral_finite_adeles (ring_of_integers k) /\
     ring_sub (finite_adele_ring(ring_of_integers (k:A ring)))
         (finite_adele_map
       (ring_of_integers k,k) I (ring_of_int k a)) e IN
     finite_adele_ideal_ball (ring_of_integers k) n /\
     ring_of_int k c IN n /\ a * d - b * c = &1
     ==> ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                    else ring_0 (infinite_adele_ring k)),
                   ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
                      e)
                    (finite_adele_map (ring_of_integers k,k) I
                     ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j)))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
         adelic_level_one k n INTER
         {g | g IN group_carrier(general_linear_group(adele_ring k)) /\
              ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
              ring_mat2 (ring_1(infinite_adele_ring k))
                (ring_0(infinite_adele_ring k))
                (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring
                  k))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_map (ring_of_integers k,k)
     I:A->(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                  RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_1]) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. finite_adele_map (ring_of_integers k,k) I (ring_of_int (k:A ring) x)
       IN
        integral_finite_adeles (ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_MAP_INTEGRAL o snd) THEN
    ASM_REWRITE_TAC[RING_OF_INT; IMAGE_I; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (ring_of_int (k:A ring) c) IN
    finite_adele_ideal_ball (ring_of_integers k) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                   `n:A->bool`; `ring_of_int (k:A ring) c`]
                  FINITE_ADELE_MAP_IN_IDEAL_BALL) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring(ring_of_integers (k:A ring))) (ring_mul
     (finite_adele_ring(ring_of_integers (k:A ring))) (finite_adele_map
     (ring_of_integers k,k) I (ring_of_int k a)) (finite_adele_map
     (ring_of_integers k,k) I (ring_of_int k d))) (ring_mul
     (finite_adele_ring(ring_of_integers (k:A ring))) (finite_adele_map
     (ring_of_integers k,k) I (ring_of_int k b)) (finite_adele_map
     (ring_of_integers k,k) I (ring_of_int k c))) =
    ring_1 (finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `finite_adele_map (ring_of_integers k,k)
     I:A->(A->bool)->(num->A->bool)#(num->A->bool)->bool` o
                AP_TERM `ring_of_int (k:A ring)`) THEN
    REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_1] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (ring_of_int (k:A ring) (--b)) =
     ring_neg (finite_adele_ring(ring_of_integers (k:A ring)))
         (finite_adele_map
     (ring_of_integers k,k) I (ring_of_int k b)) /\
    finite_adele_map (ring_of_integers k,k) I (ring_of_int (k:A ring) (--c)) =
      ring_neg (finite_adele_ring(ring_of_integers (k:A ring)))
      (finite_adele_map (ring_of_integers k,k) I (ring_of_int k c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_NEG; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                    else ring_0 (infinite_adele_ring k)),
                   ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
                      e)
                    (finite_adele_map (ring_of_integers k,k) I
                     ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j)))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
               group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`;
     `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                  `a:int`; `b:int`; `c:int`; `d:int`] FIN_ADJ_SCALAR_SPLIT)
                      THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `d:int`; `--b:int`; `--c:int`; `a:int`]
                 FIN_PART_INT_GL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun gl -> DISCH_THEN(fun eq -> MP_TAC(REWRITE_RULE[eq] gl)))
        THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (ring_matrix_scalar (adele_ring k) (ring_1(infinite_adele_ring k),e)
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_matrix (adele_ring k) ((lambda i j. (if i = j then ring_1
        (infinite_adele_ring k)
                    else ring_0 (infinite_adele_ring k)),
                   ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
                      e)
                    (finite_adele_map (ring_of_integers k,k) I
                     ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j)))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_SCALAR THEN
        REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_1] THEN
        ASM_SMT_TAC[ring_unit];
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
        REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
        REPEAT STRIP_TAC THENL
         [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
          MATCH_MP_TAC RING_MUL THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
              ALL_TAC]
            THEN
          FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
                      CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
          MP_TAC(ISPECL [`k:A ring`; `ring_of_int (k:A ring) (d:int)`;
                         `ring_of_int (k:A ring) (--b)`;
                         `ring_of_int (k:A ring) (--c)`;
                         `ring_of_int (k:A ring) (a:int)`] RING_MATRIX_MAT2)
                           THEN
          REWRITE_TAC[RING_OF_INT; ring_matrix; DIMINDEX_2] THEN
          ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_UNIT_MUL_EQ; RING_MATRIX_DET];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; adelic_level_one; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((lambda i j. SND(((lambda i j. (if i = j then ring_1 (infinite_adele_ring
     k)
                    else ring_0 (infinite_adele_ring k)),
                   ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
                      e)
                    (finite_adele_map (ring_of_integers k,k) I
                     ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j)))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j))
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) =
    ring_mat2 (ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) e)
      (finite_adele_map (ring_of_integers k,k) I (ring_of_int k d)))
      (ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I (ring_of_int k (--b))))
      (ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I (ring_of_int k (--c))))
      (ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I (ring_of_int k a)))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. FST(((lambda i j. (if i = j then ring_1 (infinite_adele_ring
     k)
                    else ring_0 (infinite_adele_ring k)),
                   ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
                      e)
                    (finite_adele_map (ring_of_integers k,k) I
                     ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j)))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j))
                 :((A->
               complex)->complex)^2^2) = ring_mat2 (ring_1(infinite_adele_ring
               k)) (ring_0(infinite_adele_ring k))
                (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring
                    k))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIN_LEVEL_ONE_SCALED THEN ASM_REWRITE_TAC[]) ;;

let GAMMA0_FIN_CHAR = prove
 (`!(k:A ring) (w:A->real)
   (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))
   ^2^2->complex)
   (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)
   )->complex) (n:A->bool)
    (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    (a:int) (b:int) (c:int) (d:int) (z:complex).
     number_field k /\ w IN real_infinite_places k /\
     ring_ideal (ring_of_integers k) n /\
     (!x g. ring_unit (adele_ring k) x /\ g IN
       group_carrier(general_linear_group(adele_ring (k:A ring)))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) x) g) = xi x * f g) /\
     (!g x. g IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            x IN adelic_level_one k n INTER
                 {g | g IN group_carrier(general_linear_group(adele_ring (k:A
                   ring))) /\
                      ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring k))
                        (ring_0(infinite_adele_ring k))
                (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring
                    k))}
            ==> f(ring_matrix_mul (adele_ring k) g x) = f g) /\
     ring_unit (finite_adele_ring(ring_of_integers (k:A ring))) e /\
     e IN integral_finite_adeles (ring_of_integers k) /\
     ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) e IN
       integral_finite_adeles (ring_of_integers k) /\
     ring_sub (finite_adele_ring(ring_of_integers (k:A ring)))
         (finite_adele_map
       (ring_of_integers k,k) I (ring_of_int k a)) e IN
     finite_adele_ideal_ball (ring_of_integers k) n /\
     ring_of_int k c IN n /\ a * d - b * c = &1 /\ &0 < Im z
     ==> inv(Cx(Im z)) * f(ring_matrix_mul (adele_ring k) ((lambda i j. (if i
         =
       j then ring_1 (infinite_adele_ring k) else ring_0 (infinite_adele_ring
       k)),
      finite_adele_map (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d)
        (ring_of_int k (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j)):(((A->complex)->complex)#((A->bool)->(num->A->
                   bool)
                 #(num->A->bool)->bool))^2^2)
                            (arch_gl_incl_at k w ((lambda i j.
                            Cx(iwasawa_section_gl z$i$j)):complex^2^2))) =
         xi(ring_1(infinite_adele_ring k),e) *
         (inv(Cx(Im z)) * f(arch_gl_incl_at k w ((lambda i j.
           Cx(iwasawa_section_gl z$i$j)):complex^2^2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
  SUBGOAL_THEN `!x
    y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))
    ^2^2. x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\ y
    IN group_carrier(general_linear_group(adele_ring (k:A ring))) ==>
    ring_matrix_mul (adele_ring k) x y IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
      MP_TAC(MATCH_MP GROUP_MUL (CONJ th2 th1)))) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(arch_gl_incl_at k w (ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0))
    (Cx(&1)))) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MESON_TAC[REAL_MAT2_ENTRIES; REAL_CX]; ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NEG_0;
                COMPLEX_ADD_RID; CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`;
      `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                `a:int`; `b:int`; `c:int`; `d:int`] FIN_ADJ_SCALAR_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `n:A->bool`;
                `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                `a:int`; `b:int`; `c:int`; `d:int`] ADELIC_LEVEL_ONE_SCALED)
                  THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_INTER; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `ring_unit (adele_ring k)
    (ring_1(infinite_adele_ring (k:A ring)),
     e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; adele_ring; PROD_RING; IN_CROSS; EXISTS_PAIR_THM;
                RING_1; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    EXISTS_TAC `ring_1(infinite_adele_ring (k:A ring))` THEN
    EXISTS_TAC `ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) e`
      THEN
    ASM_SIMP_TAC[RING_1; RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_LID;
                 RING_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k) (ring_matrix_scalar (adele_ring k)
    (ring_1(infinite_adele_ring
    k),e):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2) /\ ring_matrix (adele_ring k) ((lambda i j. (if i = j then
    ring_1 (infinite_adele_ring k) else ring_0 (infinite_adele_ring k)),
      ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):(((A->complex)->complex)#((A->bool)->(num->A->
                 bool)#(num->A->bool)->bool))^2^2) /\
                ring_matrix (adele_ring k) (arch_gl_incl_at k w (ring_mat2
                  (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_SCALAR THEN ASM_SMT_TAC[ring_unit];
      UNDISCH_TAC `((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
        else ring_0 (infinite_adele_ring k)),
      ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):(((A->complex)->complex)#((A->bool)->(num->A->
                 bool)#(num->A->bool)->bool))^2^2) IN
                 group_carrier(general_linear_group(adele_ring (k:A ring)))`;
      UNDISCH_TAC `(arch_gl_incl_at k w (ring_mat2 (Cx(Im z)) (Cx(Re z))
        (Cx(&0)) (Cx(&1)))) IN group_carrier(general_linear_group(adele_ring
        (k:A ring)))`] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
      else
    ring_0 (infinite_adele_ring k)), ((lambda i j. ring_mul
    (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
    (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
    (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                 ^2^2)$i$j):(((A->complex)->complex)#((A->bool)->(num->A->
                     bool)
                 #(num->A->bool)->bool))^2^2) = ((lambda i j. (if i = j then
                 ring_1 (infinite_adele_ring k) else ring_0
                     (infinite_adele_ring
                 k)),
      ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):(((A->complex)->complex)#((A->bool)->(num->A->
                 bool)#(num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_mul (adele_ring k) ((lambda i j. (if i = j then
    ring_1 (infinite_adele_ring k) else ring_0 (infinite_adele_ring k)),
      ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):(((A->complex)->complex)#((A->bool)->(num->A->
                 bool)#(num->A->bool)->bool))^2^2) (arch_gl_incl_at k w
                 (ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1))))) =
                 (ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w
                     (ring_mat2
                 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1)))) ((lambda i j. (if i
                     =
                 j then ring_1 (infinite_adele_ring k) else ring_0
                 (infinite_adele_ring k)),
      ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):(((A->complex)->complex)#((A->bool)->(num->A->
                 bool)#(num->A->bool)->bool))^2^2))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `((lambda i j. ring_mul
     (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
     (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
     (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
     (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                 ^2^2)`; `(ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0))
                     (Cx(&1)))`]
                 FIN_ARCH_COMMUTE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[REAL_MAT2_ENTRIES; REAL_CX]] THEN
    UNDISCH_TAC `ring_matrix (adele_ring k) ((lambda i j. (if i = j then
        ring_1
      (infinite_adele_ring k) else ring_0 (infinite_adele_ring k)),
      ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
        (finite_adele_ring(ring_of_integers (k:A ring))) e) (finite_adele_map
        (ring_of_integers k,k) I ((ring_mat2 (ring_of_int k d) (ring_of_int k
        (--b))
                         (ring_of_int k (--c)) (ring_of_int k a)
               :A^2^2)$i$j))):(((A->complex)->complex)#((A->bool)->(num->A->
                 bool)#(num->A->bool)->bool))^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; adele_ring; PROD_RING; IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]) ;;

let XI_CENTRAL_MUL = prove
 (`!(k:A ring)
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)
     (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))->complex).
     (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
          ~(f g = Cx(&0))) /\
     (!x g. ring_unit (adele_ring k) x /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) x) g) = xi x * f g)
     ==> xi(ring_1(adele_ring k)) = Cx(&1) /\
         (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                ==> xi(ring_mul (adele_ring k) x y) = xi x * xi y) /\
         (!x. ring_unit (adele_ring k) x
              ==> xi(ring_inv (adele_ring k) x) = inv(xi x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN
       `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2` STRIP_ASSUME_TAC) (fun law ->
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring))
      (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC
       `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2) IN group_carrier(general_linear_group(adele_ring (k:A
       ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
      `(xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool))->complex)(ring_1(adele_ring (k:A ring))) = Cx(&1)` ASSUME_TAC
      THENL
   [MP_TAC(SPECL [`ring_1(adele_ring (k:A ring))`;
       `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2`] law) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID] THEN
    UNDISCH_TAC
        `~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->complex) g = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
          ==> (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))->complex)(ring_mul (adele_ring k) x y) = xi x *
              xi y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
       [`x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))`;
       `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
         k) y) (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
         GENERAL_LINEAR_GROUP)))] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    MP_TAC(SPECL [`ring_mul (adele_ring (k:A ring)) x y`;
        `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2`] law) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; GSYM RING_MATRIX_SCALAR_MUL;
        RING_UNIT_IN_CARRIER] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
        RING_UNIT_IN_CARRIER] THEN
    MP_TAC(SPECL
        [`x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`; `ring_matrix_mul (adele_ring (k:A ring))
                     (ring_matrix_scalar (adele_ring k) y)
                         (g:(((A->complex)->complex)#((A->bool)->(num->A->
                         bool)#(num->A->bool)->bool))^2^2)`] law) THEN
    MP_TAC(SPECL
        [`y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`;
        `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2`] law) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
        `~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->complex) g = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
      [`x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`; `ring_inv (adele_ring (k:A ring)) x`]) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; RING_UNIT_IN_CARRIER] THEN
  CONV_TAC COMPLEX_FIELD))) ;;

let XI_FIN_PRINCIPAL_ARCH = prove
 (`!(k:A ring) (w:A->real)
    (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))
        ^2^2)->complex)
    (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))
        ->complex) (x:A) (t:real).
     number_field k /\ w IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\
     (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
          ~(f g = Cx(&0))) /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) g) = f g) /\
     (!x g. ring_unit (adele_ring k) x /\
            g IN group_carrier(general_linear_group(adele_ring (k:A ring)))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) x) g) = xi x * f g) /\
     x IN ring_carrier k /\ &0 < t /\ infinite_place_embedding k w x = Cx t
     ==> xi(ring_1(infinite_adele_ring k),
            finite_adele_map (ring_of_integers k,k) I x) = inv(Cx t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:((((A->complex)->complex)#((A->bool)->
     (num->A->bool)#(num->A->bool)->bool))^2^2)` STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) (I:A->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                  RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `infinite_place_embedding k w (ring_0 k:A) = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS)
       THEN
    DISCH_THEN(MP_TAC o SPEC `w:A->real` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    MESON_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `infinite_place_embedding k w (x:A) = Cx t`
       THEN
    ASM_REWRITE_TAC[CX_INJ] THEN UNDISCH_TAC `&0 < (t:real)` THEN
        REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I (x:A))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit k (x:A)` MP_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:A`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I (y:A)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = finite_adele_map (ring_of_integers k,k) I (x:A)` THEN
  ABBREV_TAC `S = ring_matrix_scalar (adele_ring k)
     (ring_1(infinite_adele_ring k),e):((((A->complex)->complex)#((A->bool)->
     (num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC `C = arch_gl_incl_at (k:A ring) w
     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t))` THEN
  SUBGOAL_THEN
      `(S:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool))^2^2)) IN group_carrier(general_linear_group(adele_ring (k:A
      ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    ASM_SIMP_TAC[ADELE_RING_UNIT_ONE_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `(C:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool))^2^2)) IN group_carrier(general_linear_group(adele_ring (k:A
      ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_mat2] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC[REAL_CX];
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_NEG_0; REAL_ADD_RID; REAL_ENTIRE] THEN
          UNDISCH_TAC `&0 < (t:real)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map (adele_map k) (ring_matrix_scalar k
      (x:A):A^2^2) =
                ring_matrix_mul (adele_ring k)
                    (C:((((A->complex)->complex)#((A->bool)->(num->A->bool)
                    #(num->A->bool)->bool))^2^2))
                    (S:((((A->complex)->complex)#((A->bool)->(num->A->bool)
                    #(num->A->bool)->bool))^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
      `ring_matrix_scalar k (x:A):A^2^2`;
      `ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)`] ADELE_MAP_ARCH_FIN_SPLIT)
          THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ring_matrix_scalar; ring_mat2; ring_matrix] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      (SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)` MP_TAC
          THENL
       [MAP_EVERY UNDISCH_TAC [`1 <= (i:num)`; `(i:num) <= 2`; `1 <= (j:num)`;
                            `(j:num) <= 2`] THEN ARITH_TAC;
        ALL_TAC]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ; REAL_CX; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXPAND_TAC ["C"; "S"] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ring_matrix_scalar] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_matrix_scalar k (x:A):A^2^2`;
    `g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`]) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC]
      THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
      (C:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))
      (S:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)))
     (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) =
     ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) S g) C`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_MATRIX_MUL_ASSOC o lhand o snd)
       THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; DISCH_THEN(SUBST1_TAC
         o SYM)] THEN
    EXPAND_TAC "C" THEN MATCH_MP_TAC ARCH_GL_INCL_SCALAR_CENTRAL THEN
    ASM_MESON_TAC[GROUP_MUL; GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
      (S:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))
     (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_MUL; GENERAL_LINEAR_GROUP]; ALL_TAC]
      THEN
  EXPAND_TAC "C" THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "S" THEN
  ASM_SIMP_TAC[ADELE_RING_UNIT_ONE_FINITE] THEN
  UNDISCH_TAC `~(f(g:((((A->complex)->complex)#((A->bool)->
    (num->A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))` THEN
  SUBGOAL_THEN `~(Cx t = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN UNDISCH_TAC `&0 < (t:real)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD) ;;

let XI_FIN_UNIFORMIZER_QUOT = prove
 (`!(xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool)->complex) p.
     prime p /\
     xi(ring_1(adele_ring rational_field)) = Cx(&1) /\
     (!x y. ring_unit (adele_ring rational_field) x /\
            ring_unit (adele_ring rational_field) y
            ==> xi(ring_mul (adele_ring rational_field) x y) = xi x * xi y) /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi(ring_inv (adele_ring rational_field) x) = inv(xi x))
     ==> xi(ring_1(infinite_adele_ring rational_field),
            ring_mul (finite_adele_ring(ring_of_integers rational_field))
             (finite_adele_map (ring_of_integers
                 rational_field,rational_field)
               I (&p:real))
             (ring_inv (finite_adele_ring(ring_of_integers rational_field))
               (SND(ring_matrix_det (adele_ring rational_field)
                 (hecke_generator rational_field
                   (ideal_generated (ring_of_integers rational_field)
                     {&p:real})))))) =
         xi(ring_1(infinite_adele_ring rational_field),
            finite_adele_map (ring_of_integers rational_field,rational_field)
              I (&p:real)) *
         inv(xi(ring_matrix_det (adele_ring rational_field)
                 (hecke_generator rational_field
                   (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  ABBREV_TAC `D = ring_matrix_det (adele_ring rational_field)
                    (hecke_generator rational_field P)` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field) P /\
    ~(P = {ring_0 rational_field})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_0 rational_field = ring_0(ring_of_integers
       rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring rational_field)
      (D:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; GENERAL_LINEAR_GROUP;
                    IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `FST(D:((real->complex)->complex)#((real->bool)->(num->real->bool)
      #(num->real->bool)->bool)) = ring_1(infinite_adele_ring rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`]
      HECKE_GENERATOR_DET_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
       (SND(D:((real->complex)->complex)#((real->bool)->(num->real->bool)
       #(num->real->bool)->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (adele_ring rational_field)
       (D:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))` THEN
    SPEC_TAC(`D:((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool)`,`z:((real->complex)->complex)#((real->bool)
        ->(num->real->bool)#(num->real->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (&p:real))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field /\
                  ~((&p:real) = ring_0 rational_field)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                  REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `&p:real`] RING_UNIT_ADELE_MAP) THEN
    ASM_SIMP_TAC[adele_map; adele_ring; RING_UNIT_PROD_RING;
                 NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `fp = finite_adele_map (ring_of_integers rational_field,
                    rational_field) I (&p:real)` THEN
  ABBREV_TAC `V = ring_mul (finite_adele_ring(ring_of_integers
      rational_field))
                    fp (ring_inv (finite_adele_ring(ring_of_integers
                        rational_field))
                        (SND(D:((real->complex)->complex)#((real->bool)->
                            (num->real->bool)#(num->real->bool)->bool))))`
                            THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field)) V`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC]
       THEN
  SUBGOAL_THEN
   `(ring_1(infinite_adele_ring rational_field),fp) =
    ring_mul (adele_ring rational_field)
      (ring_1(infinite_adele_ring rational_field),V)
          (D:((real->complex)->complex)#((real->bool)->(num->real->bool)
          #(num->real->bool)->bool))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `D:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool) = (ring_1(infinite_adele_ring rational_field),SND
         D)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN CONJ_TAC THENL
     [SIMP_TAC[RING_MUL_LID; RING_1];
      EXPAND_TAC "V" THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID;
                   RING_INV; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `~((xi:((real->complex)->complex)#((real->bool)->(num->real->bool)
      #(num->real->bool)->bool)->complex) D = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
        [`D:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool)`; `ring_inv (adele_ring rational_field)
        (D:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))`]) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; COMPLEX_MUL_LZERO] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELE_RING_UNIT_ONE_FINITE] THEN
  UNDISCH_TAC
      `~((xi:((real->complex)->complex)#((real->bool)->(num->real->bool)
      #(num->real->bool)->bool)->complex) D = Cx(&0))` THEN CONV_TAC
      COMPLEX_FIELD) ;;

let RAT_XI_FIN_UNIT_REP = prove
 (`!(xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool)->complex) (chi:num->complex) (n:real->bool) (N:num)
     (K:num).
     xi(ring_1(adele_ring rational_field)) = Cx(&1) /\
     (!x y. ring_unit (adele_ring rational_field) x /\
            ring_unit (adele_ring rational_field) y
            ==> xi(ring_mul (adele_ring rational_field) x y) = xi x * xi y) /\
     chi 1 = Cx(&1) /\ (!a b. chi(a * b) = chi a * chi b) /\
     ~(N = 0) /\
     ring_ideal (ring_of_integers rational_field) n /\
     (!c. ring_of_int rational_field c IN n ==> (&N:int) divides c) /\
     (!c. (&N:int) divides c ==> ring_of_int rational_field c IN n) /\
     (!p. prime p /\ coprime(p,K)
          ==> xi(ring_1(infinite_adele_ring rational_field),
                 ring_mul (finite_adele_ring(ring_of_integers rational_field))
                  (finite_adele_map (ring_of_integers
                      rational_field,rational_field)
                    I (&p:real))
                  (ring_inv (finite_adele_ring(ring_of_integers
                      rational_field))
                    (SND(ring_matrix_det (adele_ring rational_field)
                      (hecke_generator rational_field
                        (ideal_generated (ring_of_integers rational_field)
                          {&p:real})))))) = chi p)
     ==> !m a. 0 < m /\ coprime(m,K) /\ coprime(m,N) /\ (&m:int == a) (mod &N)
             ==> ?e. ring_unit (finite_adele_ring(ring_of_integers
                 rational_field)) e /\
                     e IN integral_finite_adeles (ring_of_integers
                         rational_field) /\
                     ring_inv (finite_adele_ring(ring_of_integers
                         rational_field)) e IN
                       integral_finite_adeles (ring_of_integers
                           rational_field) /\
                     ring_sub (finite_adele_ring(ring_of_integers
                         rational_field))
                       (finite_adele_map (ring_of_integers
                           rational_field,rational_field) I
                         (ring_of_int rational_field a))
                       e IN finite_adele_ideal_ball (ring_of_integers
                           rational_field) n /\
                     xi(ring_1(infinite_adele_ring rational_field),e) = chi
                         m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `a:int`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
      [`xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool)->complex`; `chi:num->complex`; `K:num`]
    FINITE_UNIT_PRIME_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [UNDISCH_TAC `0 < m` THEN ARITH_TAC; FIRST_ASSUM
       ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
      STRIP_ASSUME_TAC o BETA_RULE) THEN
  EXISTS_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
      `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
    FINITE_ADELE_VALUATION_ZERO_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,finite_adele_ring(ring_of_integers
       rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_MAP THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ring_of_num rational_field j = &j` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_of_num; RATIONAL_FIELD_CLAUSES;
       REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_ADELE_IDEAL_BALL_LOCAL THEN
  ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers rational_field`
       INTEGRAL_FINITE_ADELES_SUBRING) THEN
    DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rational_field`; `finite_adele_ring(ring_of_integers
        rational_field)`;
                   `finite_adele_map (ring_of_integers
                       rational_field,rational_field) I`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IN_SUBRING_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:real->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&m:real) IN q)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:real->bool`; `m:num`; `N:num`] lemma_notin) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    SUBGOAL_THEN `(&N:real) = ring_of_int rational_field (&N)` SUBST1_TAC
        THENL
     [ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[INT_DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. ring_sub (finite_adele_ring(ring_of_integers rational_field)) u v q
       =
          ring_sub (fraction_ring(adic_completion_ring (ring_of_integers
              rational_field) q))
            (u q) (v q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub] THEN ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION;
       IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (ring_of_int rational_field a)) e q =
    finite_adele_map (ring_of_integers rational_field,rational_field) I
      (I(ring_of_int rational_field (a - &m))) q`
  SUBST1_TAC THENL
   [REWRITE_TAC[I_THM] THEN
    SUBGOAL_THEN
     `ring_of_int rational_field (a - &m) =
      ring_sub rational_field (ring_of_int rational_field a) (&m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INT_SUB] THEN ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&m:real) IN ring_carrier rational_field` ASSUME_TAC THENL
     [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `(e:(real->bool)->(num->real->bool)#(num->real->bool)->bool) q =
      finite_adele_map (ring_of_integers rational_field,rational_field) I (&m)
          q`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `finite_adele_ring(ring_of_integers
        rational_field)`;
                   `finite_adele_map (ring_of_integers
                       rational_field,rational_field) I`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; RING_OF_INT;
      ASSUME `(&m:real) IN ring_carrier rational_field`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
      `I:real->real`;
                 `n:real->bool`; `ring_of_int rational_field (a - &m)`]
    FINITE_ADELE_MAP_IN_IDEAL_BALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(&m:int == a) (mod &N)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:real->bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[])
      ;;
