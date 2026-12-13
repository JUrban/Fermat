(* ========================================================================= *)
(* Openness of lines in GL_2 of the infinite adeles (a helper of the         *)
(* split matching and of the smoothness block).                              *)
(*                                                                           *)
(* For x in GL_2 of the infinite adele ring of a number field k and a matrix *)
(* u with infinite adele entries, x + t u stays in GL_2 for all real t near  *)
(* 0: at each of the finitely many complex embeddings of k the determinant   *)
(* of x + t u is a quadratic polynomial in t that is nonzero at t = 0, and   *)
(* a uniform bound over the embeddings gives one radius.                     *)
(*                                                                           *)
(* ring_unit_iadele is a local copy of RING_UNIT_INFINITE_ADELE_RING of      *)
(* ideles.ml, so that the needs stay minimal (the GL topology file and the   *)
(* infinite adele ring file only).                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/gltopology.ml";;
needs "FLT/adele_ring.ml";;
type_invention_error := true;;

(* For x in GL_2 of the infinite adeles and any matrix u of infinite         *)
(* adeles, x + t u is in GL_2 for all real t near 0.                         *)
let GL_INFINITE_ADELE_LINE_OPEN =
  let ring_unit_iadele = prove
   (`!(k:A ring) z.
          ring_unit (infinite_adele_ring k) z <=>
          z IN ring_carrier(infinite_adele_ring k) /\
          !g. g IN complex_embeddings k ==> ~(z g = Cx(&0))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
    ASM_CASES_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_RING] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `g:A->complex`) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (complex_embeddings k)
                    (\g. inv((z:(A->complex)->complex) g))` THEN
      UNDISCH_TAC
       `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
                  RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_INV;
                   COMPLEX_MUL_RINV]]) in
  let SPM_ADELE_LINE_ENTRY = prove
   (`!(k:A ring) z w t.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. z g + Cx t * w g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD; CNJ_MUL;
                 CNJ_CX]) in
  let SPM_FINITE_UNIFORM_EPS = prove
   (`!(s:C->bool) (P:C->real->bool).
       FINITE s /\
       (!g. g IN s ==> ?e. &0 < e /\ !t. abs t < e ==> P g t)
       ==> ?e. &0 < e /\ !g t. g IN s /\ abs t < e ==> P g t`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_TAC `ee:C->real` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
    EXISTS_TAC `inf((&1) INSERT IMAGE (ee:C->real) s)` THEN
    MP_TAC(ISPEC `(&1) INSERT IMAGE (ee:C->real) s` INF_FINITE) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_INSERT; IN_IMAGE] THEN
    STRIP_TAC THEN CONJ_TAC THEN
    ASM_SMT_TAC[REAL_LT_01; REAL_LTE_TRANS]) in
  let SPM_CPOLY_NONZERO_NEAR = prove
   (`!a b c d p q r s:complex.
       ~(a * c - p * r = Cx(&0))
       ==> ?e. &0 < e /\
               !t. abs t < e
                   ==> ~((a + Cx t * b) * (c + Cx t * d) -
                         (p + Cx t * q) * (r + Cx t * s) = Cx(&0))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `d0:complex = a * c - p * r` THEN
    ABBREV_TAC `d1:complex = a * d + b * c - p * s - q * r` THEN
    ABBREV_TAC `d2:complex = b * d - q * s` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!t. (a + Cx t * b) * (c + Cx t * d) - (p + Cx t * q) * (r + Cx t * s) =
          d0 + Cx t * d1 + Cx t * Cx t * d2`
     (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY EXPAND_TAC ["d0"; "d1"; "d2"] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    EXISTS_TAC
     `min (&1) (norm(d0:complex) /
                (&2 * (norm(d1:complex) + norm(d2:complex) + &1)))` THEN
    SUBGOAL_THEN `&0 < norm(d0:complex)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    MP_TAC(ISPEC `d1:complex` NORM_POS_LE) THEN
    MP_TAC(ISPEC `d2:complex` NORM_POS_LE) THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &2 * (norm(d1:complex) + norm(d2:complex) + &1)`
    ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_LT_01; REAL_LT_RDIV_EQ] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm(d0:complex) = norm(Cx t * d1 + Cx t * Cx t * d2)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (COMPLEX_RING
       `x + y:complex = Cx(&0) ==> x = --y`)) THEN
      SIMP_TAC[NORM_NEG];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Cx t * d1`; `Cx t * Cx t * d2`] NORM_TRIANGLE) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `abs t * abs t * norm(d2:complex) <= abs t * norm d2`
    ASSUME_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= abs t * norm(d1:complex) /\ &0 <= abs t * norm(d2:complex)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC) in
  prove
   (`!(k:A ring) (x:((A->complex)->complex)^2^2)
      (u:((A->complex)->complex)^2^2).
       number_field k /\
       x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
       ==> ?e. &0 < e /\
               !t. abs t < e
                   ==> ((lambda i j. RESTRICTION (complex_embeddings k)
                           (\g. (x$i$j) g + Cx t * (u$i$j) g))
                        :((A->complex)->complex)^2^2) IN
                       group_carrier(general_linear_group
                                      (infinite_adele_ring k))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> (x:((A->complex)->complex)^2^2)$i$j IN
                ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN complex_embeddings k
          ==> ~(((x:((A->complex)->complex)^2^2)$1$1) g * (x$2$2) g -
                (x$1$2) g * (x$2$1) g = Cx(&0))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (infinite_adele_ring k)
        (ring_matrix_det (infinite_adele_ring k)
           (x:((A->complex)->complex)^2^2))` THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
      REWRITE_TAC[ring_unit_iadele; ring_sub; INFINITE_ADELE_RING] THEN
      SIMP_TAC[RESTRICTION; complex_sub];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_embeddings (k:A ring)`;
      `\(g:A->complex) (t:real).
         ~((((x:((A->complex)->complex)^2^2)$1$1) g +
            Cx t * ((u:((A->complex)->complex)^2^2)$1$1) g) *
           ((x$2$2) g + Cx t * (u$2$2) g) -
           ((x$1$2) g + Cx t * (u$1$2) g) *
           ((x$2$1) g + Cx t * (u$2$1) g) = Cx(&0))`]
     SPM_FINITE_UNIFORM_EPS) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC SPM_CPOLY_NONZERO_NEAR THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (infinite_adele_ring k)
       ((lambda i j. RESTRICTION (complex_embeddings (k:A ring))
          (\g. ((x:((A->complex)->complex)^2^2)$i$j) g +
               Cx t * ((u:((A->complex)->complex)^2^2)$i$j) g))
        :((A->complex)->complex)^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(x:((A->complex)->complex)^2^2)$i$j`;
        `(u:((A->complex)->complex)^2^2)$i$j`; `t:real`]
        SPM_ADELE_LINE_ENTRY) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_unit_iadele; RING_MATRIX_DET] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->complex`; `t:real`]) THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; ring_sub; INFINITE_ADELE_RING;
                 RESTRICTION; LAMBDA_BETA; DIMINDEX_2; ARITH; complex_sub]);;
