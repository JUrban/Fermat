(* ========================================================================= *)
(* The adelic box: a fundamental domain for k in its adele ring              *)
(* (coordinates, Borel, unique translates, measure-free domains).            *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "FLT/measurespace.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "Multivariate/metric_lemmas.ml";;

let infinite_adele_box = new_definition
 `infinite_adele_box (k:A ring) (w:num->A) =
        {z | z IN ring_carrier(infinite_adele_ring k) /\
             ?t. (!i. i < extension_degree
                            (subfield_generated k {},k) I
                      ==> &0 <= t i /\ t i < &1) /\
                 !e. e IN complex_embeddings k
                     ==> z e =
                         vsum {i | i < extension_degree
                                         (subfield_generated k {},k) I}
                              (\i. Cx(t i) * e(w i))}`;;

let adelic_box = new_definition
 `adelic_box (k:A ring) (w:num->A) =
        {x | x IN ring_carrier(adele_ring k) /\
             FST x IN infinite_adele_box k w /\
             SND x IN integral_finite_adeles(ring_of_integers k)}`;;

let INFINITE_ADELE_REAL_COORDINATES = prove
 (`!(k:A ring) n w z.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> ?!t. (!i. ~(i < n) ==> t i = &0) /\
                 !e. e IN complex_embeddings k
                     ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`]
    RING_OF_INTEGERS_FREE_BASIS_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
      check (free_in `w:num->A` o concl)) THEN
    MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det complex_ring {i | i < n}
       (\i j. (e:num->A->complex) i ((w:num->A) j)) = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `e:num->A->complex`]
      NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC
     `ring_det complex_ring {i | i < n}
       (\i j. (e:num->A->complex) i ((w:num->A) j)) pow 2 =
      Cx(real_of_int(number_field_discriminant (k:A ring)))` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; CX_INJ] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(number_field_discriminant (k:A ring) = &0)` THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`t1:num->real`; `t2:num->real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                   `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                   `\j. Cx((t1:num->real) j) - Cx((t2:num->real) j)`]
      RING_DET_DEPENDENT_COLUMNS) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
                 IN_UNIV; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!i. i < (n:num)
          ==> vsum {j | j < n}
               (\j. (e:num->A->complex) i ((w:num->A) j) *
                    (Cx((t1:num->real) j) - Cx((t2:num->real) j))) =
              Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_0] THEN
      GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV o ABS_CONV)
       [COMPLEX_MUL_SYM] THEN
      TRANS_TAC EQ_TRANS
       `(z:(A->complex)->complex) ((e:num->A->complex) i)` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NOT_EXISTS_THM; COMPLEX_SUB_0; CX_INJ] THEN
      DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `j < (n:num)` THEN ASM_SMT_TAC[]]] THEN
  MP_TAC(ISPECL [`{i:num | i < n}`;
                 `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                 `\i. (z:(A->complex)->complex) ((e:num->A->complex) i)`]
    COMPLEX_MATRIX_SOLVE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num->complex`) THEN
  SUBGOAL_THEN
   `!i. ?i'. i < n
             ==> i' < n /\
                 (e:num->A->complex) i' =
                 RESTRICTION (ring_carrier k) (cnj o e i)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < (n:num)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o (e:num->A->complex) i) IN
      complex_embeddings k`
    MP_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:num->num`)] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (e:num->A->complex) (p i) ((w:num->A) j) = cnj(e i (w j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (z:(A->complex)->complex) ((e:num->A->complex) (p i)) =
            cnj(z (e i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(z:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> vsum {j | j < n}
             (\j. (e:num->A->complex) i ((w:num->A) j) *
                  cnj((t:num->complex) j)) =
            (z:(A->complex)->complex) (e i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(p:num->num) i` o check
     (free_in `t:num->complex` o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
    ASM_SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CNJ_CNJ; RESTRICTION; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> real((t:num->complex) j)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN
    MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                   `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                   `\j. cnj((t:num->complex) j) - t j`]
      RING_DET_DEPENDENT_COLUMNS) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
                 IN_UNIV; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> vsum {j | j < n}
               (\j. (e:num->A->complex) i ((w:num->A) j) *
                    (cnj((t:num->complex) j) - t j)) = Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
      ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_REFL];
      REWRITE_TAC[NOT_EXISTS_THM; COMPLEX_SUB_0] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i < (n:num) then Re((t:num->complex) i) else &0` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?m. (m:num) < n /\ (e:num->A->complex) m = h`
   (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {i | i < n}
         (\i. (e:num->A->complex) m ((w:num->A) i) * (t:num->complex) i)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(Re((t:num->complex) j)) = t j` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL]; MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]]);;

let BOREL_IN_INFINITE_ADELE_BOX =
  let unif_lemma = prove
   (`!n (t:num->real).
          (!i. i < n ==> t i < &1)
          ==> ?m. !i. i < n ==> t i <= &1 - inv(&m + &1)`,
    INDUCT_TAC THEN REWRITE_TAC[LT] THEN X_GEN_TAC `t:num->real` THEN
    REWRITE_TAC[TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
    REWRITE_TAC[FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th))) THEN
    DISCH_THEN(X_CHOOSE_TAC `m1:num`) THEN
    MP_TAC(SPEC `&1 - (t:num->real) n` REAL_ARCH_INV) THEN
    ASM_REWRITE_TAC[REAL_SUB_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m1 + m2:num` THEN
    SUBGOAL_THEN
     `inv(&(m1 + m2) + &1) <= inv(&m1 + &1) /\
      inv(&(m1 + m2) + &1) <= inv(&m2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
      UNDISCH_TAC `~(m2 = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC) in
  let boxeq_lemma = prove
   (`!(k:A ring) (w:num->A) n.
          n = extension_degree (subfield_generated k {},k) I
          ==> infinite_adele_box k w =
              ring_carrier(infinite_adele_ring k) INTER
              UNIONS {IMAGE (\t. RESTRICTION (complex_embeddings k)
                                   (\e. vsum {i | i < n}
                                             (\i. Cx(t i) * e(w i))))
                            (cartesian_product {i | i < n}
                              (\i. real_interval[&0,&1 - inv(&m + &1)])) |
                      m IN (:num)}`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[infinite_adele_box] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:(A->complex)->complex` THEN
    REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; IN_ELIM_THM; IN_INTER; IN_UNIV;
                IN_IMAGE] THEN
    ASM_CASES_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) IN
      cartesian_product (complex_embeddings (k:A ring)) (\emb. (:complex))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`n:num`; `t:num->real`] unif_lemma) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
      MAP_EVERY EXISTS_TAC
       [`m:num`; `RESTRICTION {i:num | i < n} (t:num->real)`] THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
                  IN_REAL_INTERVAL] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
      MAP_EVERY EXISTS_TAC
       [`complex_embeddings (k:A ring)`;
        `(\emb. (:complex)):(A->complex)->complex->bool`] THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->real`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `x:num->real` THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CARTESIAN_PRODUCT]) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `&m + &1:real` REAL_LT_INV) THEN
        REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; ARITH_RULE `0 < m + 1`]
          THEN
        REAL_ARITH_TAC;
        ASM_REWRITE_TAC[RESTRICTION] THEN SIMP_TAC[]]]) in
  let cont_lemma = prove
   (`!(k:A ring) (w:num->A) n.
          continuous_map
           (product_topology {i | i < n} (\i. euclideanreal),
            product_topology (complex_embeddings k) (\emb. euclidean))
           (\t. RESTRICTION (complex_embeddings k)
                  (\e. vsum {i | i < n} (\i. Cx(t i) * e(w i))))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_MUL THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    MP_TAC(ISPECL [`\i:num. euclideanreal`; `{i:num | i < n}`; `i:num`]
           CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]) in
  prove
   (`!(k:A ring) (w:num->A).
          borel_in (infinite_adele_topology k) (infinite_adele_box k w)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:num->A`;
      `extension_degree (subfield_generated k {},k:A ring) I`]
     boxeq_lemma) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SPEC_TAC(`extension_degree (subfield_generated k {},k:A ring) I`,
             `n:num`) THEN
    GEN_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
    GEN_REWRITE_TAC RAND_CONV [INTER_COMM] THEN
    MATCH_MP_TAC BOREL_IN_INTER_SUBTOPOLOGY THEN
    MATCH_MP_TAC BOREL_IN_UNIONS_IMAGE_COMPACT_IN THEN
    EXISTS_TAC `product_topology {i:num | i < n} (\i. euclideanreal)` THEN
    REWRITE_TAC[cont_lemma; HAUSDORFF_SPACE_PRODUCT_TOPOLOGY;
                HAUSDORFF_SPACE_EUCLIDEAN; COMPACT_IN_CARTESIAN_PRODUCT;
                COMPACT_IN_EUCLIDEANREAL_INTERVAL]);;

let BOREL_IN_ADELIC_BOX = prove
 (`!(k:A ring) w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
        ==> borel_in (adele_topology k) (adelic_box k w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `adelic_box (k:A ring) w =
    {x | x IN topspace(adele_topology k) /\
         FST x IN infinite_adele_box k w} INTER
    {x | x IN topspace(adele_topology k) /\
         SND x IN integral_finite_adeles(ring_of_integers k)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[adelic_box] THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THENL
   [EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
    REWRITE_TAC[BOREL_IN_INFINITE_ADELE_BOX; adele_topology;
      CONTINUOUS_MAP_FST];
    EXISTS_TAC `finite_adele_topology(ring_of_integers (k:A ring))` THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES; DEDEKIND_RING_OF_INTEGERS]]);;

let COMPLEX_EMBEDDINGS_INTEGER_COMBINATION = prove
 (`!(k:A ring) (e:A->complex) n (w:num->A) (c:num->int).
        e IN complex_embeddings k /\ (!i. i < n ==> w i IN ring_carrier k)
        ==> e(ring_sum k {i | i < n}
               (\i. ring_mul k (ring_of_int k (c i)) (w i))) =
            vsum {i | i < n} (\i. Cx(real_of_int(c i)) * e(w i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (e:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; COMPLEX_RING_CLAUSES] o
    check (fun th -> concl th =
     `ring_homomorphism(k,complex_ring) (e:A->complex)`)) THEN
  MP_TAC(ISPECL
   [`\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`;
    `{i:num | i < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism(k,complex_ring) (e:A->complex)`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; o_DEF] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT; COMPLEX_RING_OF_INT]);;

let INFINITE_ADELE_BOX_INTEGER_TRANSLATE =
  let sumok_lemma = prove
   (`!(k:A ring) n (w:num->A) (c:num->int).
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
          ==> ring_sum k {i | i < n}
                (\i. ring_mul k (ring_of_int k (c i)) (w i)) IN
              ring_carrier(ring_of_integers k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m j. j < n
            ==> ring_mul k (ring_of_int k m) ((w:num->A) j) IN
                ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_int (k:A ring) m`;
                     `(w:num->A) j`] RING_MUL) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
      UNDISCH_TAC
       `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                   (w:num->A)` THEN
      REWRITE_TAC[free_basis] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `{i:num | i < n}`;
      `\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`]
     RING_SUM_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_SUM]) in
  prove
   (`!(k:A ring) (w:num->A) a.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          a IN ring_carrier(infinite_adele_ring k)
          ==> ?s. s IN ring_carrier(ring_of_integers k) /\
                  ring_sub (infinite_adele_ring k) a (infinite_adele_map k s) IN
                  infinite_adele_box k w`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`;
                   `a:(A->complex)->complex`] INFINITE_ADELE_REAL_COORDINATES)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC o EXISTENCE) THEN
    EXISTS_TAC
     `ring_sum k {j | j < n}
       (\j. ring_mul k (ring_of_int k (int_of_real(floor((t:num->real) j))))
                       ((w:num->A) j))` THEN
    SUBGOAL_THEN
     `ring_sum k {j | j < n}
       (\j. ring_mul k (ring_of_int k (int_of_real(floor((t:num->real) j))))
                       ((w:num->A) j)) IN
      ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC sumok_lemma THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_INTEGERS_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `\j. (t:num->real) j - floor(t j)` THEN BETA_TAC THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `(t:num->real) i` FLOOR) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING_SUB; infinite_adele_map] THEN BETA_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_INTEGER_COMBINATION;
      REAL_OF_INT_OF_REAL; FLOOR] THEN
    ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* RING_OF_INTEGERS_INFINITE_PLACE_APPROX. There is a bound U such that      *)
(* every family xi of complex numbers indexed by the infinite places, real   *)
(* at the real places, is within U at every infinite place of the embedding  *)
(* of some algebraic integer b (the ring of integers is cocompact in the     *)
(* mixed space): an integer translate of the adele lifting xi lies in the    *)
(* box. The local helper mrl_lift gives that adele.                          *)
(* ------------------------------------------------------------------------- *)

let ADELIC_BOX_UNIQUE_TRANSLATE =
  let coordeq_lemma = prove
   (`!(k:A ring) n (w:num->A) z (s:num->real) (t:num->real).
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
          z IN ring_carrier(infinite_adele_ring k) /\
          (!e. e IN complex_embeddings k
               ==> z e = vsum {i | i < n} (\i. Cx(s i) * e(w i))) /\
          (!e. e IN complex_embeddings k
               ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
          ==> !i. i < n ==> s i = t i`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`;
                   `z:(A->complex)->complex`] INFINITE_ADELE_REAL_COORDINATES)
                     THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\i. if i < n then (s:num->real) i else &0`;
      `\i. if i < n then (t:num->real) i else &0`] o CONJUNCT2) THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `!(x:num->real) (f:num->complex).
          vsum {i | i < n} (\i. Cx(if i < n then x i else &0) * f i) =
          vsum {i | i < n} (\i. Cx(x i) * f i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(BETA_RULE(AP_THM th `i:num`))) THEN
    ASM_REWRITE_TAC[]) in
  let okzero_lemma = prove
   (`!(k:A ring) n (w:num->A) d (t:num->real).
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
          d IN ring_carrier(ring_of_integers k) /\
          (!i. i < n ==> abs(t i) < &1) /\
          (!e. e IN complex_embeddings k
               ==> e d = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
          ==> d = ring_0 k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m j. j < n
            ==> ring_mul k (ring_of_int k m) ((w:num->A) j) IN
                ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_int (k:A ring) m`;
                     `(w:num->A) j`] RING_MUL) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
      UNDISCH_TAC
       `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                   (w:num->A)` THEN
      REWRITE_TAC[free_basis] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `d:A` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` MP_TAC) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `{i:num | i < n}`;
      `\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`]
     RING_SUM_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `!e. e IN complex_embeddings k
          ==> e(d:A) = vsum {i | i < n}
               (\i. Cx(real_of_int((c:num->int) i)) * e((w:num->A) i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `d:A`))
        THEN
      MATCH_MP_TAC COMPLEX_EMBEDDINGS_INTEGER_COMBINATION THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`;
                   `infinite_adele_map k (d:A)`; `t:num->real`;
                   `\i. real_of_int((c:num->int) i)`] coordeq_lemma) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(REWRITE_TAC[infinite_adele_map; RESTRICTION] THEN SIMP_TAC[] THEN
          FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_INTEGERS_SUBSET;
                    SUBSET];
      DISCH_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (c:num->int) i = &0` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `abs(real_of_int((c:num->int) i)) < &1` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th; GSYM int_lt] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `d:A`))
      THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_OF_INT_0; RING_MUL_LZERO]) in
  let negadd_lemma = prove
   (`!(r:A ring) (r':B ring) (f:A->B) p q a.
          ring_homomorphism(r,r') f /\
          p IN ring_carrier r /\ q IN ring_carrier r /\ a IN ring_carrier r'
          ==> ring_add r' (f(ring_neg r (ring_add r p q))) a =
              ring_sub r' (ring_sub r' a (f p)) (f q)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (R:B ring) (ring_neg R (ring_add R x y)) z =
      ring_sub R (ring_sub R z x) y`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]) in
  let subadd_lemma = prove
   (`!(r:A ring) (r':B ring) (f:A->B) y1 y2 a.
          ring_homomorphism(r,r') f /\
          y1 IN ring_carrier r /\ y2 IN ring_carrier r /\ a IN ring_carrier r'
          ==> ring_sub r' (ring_add r' (f y1) a) (ring_add r' (f y2) a) =
              f(ring_sub r y1 y2)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (R:B ring) (ring_add R x z) (ring_add R y z) =
      ring_sub R x y`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]) in
  let exist_lemma = prove
   (`!(k:A ring) (w:num->A) x.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          x IN ring_carrier(adele_ring k)
          ==> ?y. y IN ring_carrier k /\
                  ring_add (adele_ring k) (adele_map k y) x IN adelic_box k w`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `w:num->A`; `a1:(A->complex)->complex`;
      `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[adele_ring; adelic_box; adele_map; PROD_RING; IN_CROSS;
                IN_ELIM_THM; FST; SND] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_APPROXIMATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:num->A`;
      `ring_sub (infinite_adele_ring k) a1 (infinite_adele_map k (x0:A))`]
     INFINITE_ADELE_BOX_INTEGER_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `infinite_adele_map k (x0:A) IN ring_carrier(infinite_adele_ring k) /\
      infinite_adele_map k (s:A) IN ring_carrier(infinite_adele_ring k) /\
      finite_adele_map (ring_of_integers k,k) I (x0:A) IN
      ring_carrier(finite_adele_ring(ring_of_integers k)) /\
      finite_adele_map (ring_of_integers k,k) I (s:A) IN
      ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (s:A) IN
      integral_finite_adeles (ring_of_integers k)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; IMAGE_I]; ALL_TAC] THEN
    EXISTS_TAC `ring_neg k (ring_add k x0 s):A` THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_adele_ring(k:A ring)`;
                   `infinite_adele_map(k:A ring)`; `x0:A`; `s:A`;
                   `a1:(A->complex)->complex`] negadd_lemma) THEN
    MP_TAC(ISPECL [`k:A ring`; `finite_adele_ring(ring_of_integers(k:A ring))`;
                   `finite_adele_map(ring_of_integers k,k) (I:A->A)`;
                   `x0:A`; `s:A`;
                   `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
                  negadd_lemma) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_SUB; IN_SUBRING_SUB;
                 INTEGRAL_FINITE_ADELES_SUBRING]) in
  let unique_lemma = prove
   (`!(k:A ring) (w:num->A) x y1 y2.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          x IN ring_carrier(adele_ring k) /\
          y1 IN ring_carrier k /\ y2 IN ring_carrier k /\
          ring_add (adele_ring k) (adele_map k y1) x IN adelic_box k w /\
          ring_add (adele_ring k) (adele_map k y2) x IN adelic_box k w
          ==> y1 = y2`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `w:num->A`; `a1:(A->complex)->complex`;
      `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `y1:A`; `y2:A`] THEN
    REWRITE_TAC[adele_ring; adelic_box; adele_map; PROD_RING; IN_CROSS;
                IN_ELIM_THM; FST; SND] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (ring_sub k y1 y2:A) IN
      integral_finite_adeles (ring_of_integers k)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `finite_adele_ring(ring_of_integers(k:A
       ring))`;
                     `finite_adele_map(ring_of_integers k,k) (I:A->A)`;
                     `y1:A`; `y2:A`;
                     `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
                    subadd_lemma) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
      ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; RING_SUB; IMAGE_I] THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `!e. e IN complex_embeddings k
          ==> e(ring_sub k y1 y2:A) =
              ring_add (infinite_adele_ring k) (infinite_adele_map k y1) a1 e -
              ring_add (infinite_adele_ring k) (infinite_adele_map k y2) a1 e`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `infinite_adele_ring(k:A ring)`;
                     `infinite_adele_map(k:A ring)`; `y1:A`; `y2:A`;
                     `a1:(A->complex)->complex`] subadd_lemma) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `e:A->complex`) THEN
      ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; RESTRICTION] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add (infinite_adele_ring k) (infinite_adele_map k y2) a1 IN
      infinite_adele_box k (w:num->A)` THEN
    UNDISCH_TAC
     `ring_add (infinite_adele_ring k) (infinite_adele_map k y1) a1 IN
      infinite_adele_box k (w:num->A)` THEN
    REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t1:num->real` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t2:num->real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `extension_degree (subfield_generated k {},k) (I:A->A)`;
      `w:num->A`; `ring_sub k y1 y2:A`; `\i. (t1:num->real) i - t2 i`]
     okzero_lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH
         `(&0 <= (a:real) /\ a < &1) /\ (&0 <= (b:real) /\ b < &1)
          ==> abs(a - b) < &1`) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG_LT]];
      ASM_SIMP_TAC[RING_SUB_EQ_0]]) in
  prove
   (`!(k:A ring) w x.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          x IN ring_carrier(adele_ring k)
          ==> ?!y. y IN ring_carrier k /\
                   ring_add (adele_ring k) (adele_map k y) x IN adelic_box k w`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC exist_lemma THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[unique_lemma]]);;

let FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE =
  let shift_lemma = prove
   (`!(R:B ring) z w s1 s2.
          z IN ring_carrier R /\ w IN ring_carrier R /\
          s1 IN ring_carrier R /\ s2 IN ring_carrier R /\
          ring_add R z s1 = ring_add R w s2
          ==> ring_add R (ring_sub R w z) s2 = s1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `z:B`; `ring_add R (ring_sub R w z) (s2:B)`;
                   `s1:B`] RING_ADD_LCANCEL) THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_RULE
     `!(R:B ring) z w s2.
          z IN ring_carrier R /\ w IN ring_carrier R /\ s2 IN ring_carrier R
          ==> ring_add R z (ring_add R (ring_sub R w z) s2) =
              ring_add R w s2`]) in
  prove
   (`!(R:B ring) (h:B->bool) (m:B measure_space) (s:B->bool).
          measure_carrier m = ring_carrier R /\ s IN measure_sets m /\
          s SUBSET ring_carrier R /\ h SUBSET ring_carrier R /\
          (!z w. z IN h /\ w IN h ==> ring_sub R w z IN h) /\
          (!x. x IN ring_carrier R ==> ?z. z IN h /\ ring_add R z x IN s) /\
          (!x y1 y2. x IN ring_carrier R /\ y1 IN h /\ y2 IN h /\
                     ring_add R y1 x IN s /\ ring_add R y2 x IN s
                     ==> y1 = y2)
          ==> fundamental_domain h (ring_add R) m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[fundamental_domain] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[measure_ae] THEN EXISTS_TAC `{}:B->bool` THEN
      ASM_REWRITE_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_NULL_EMPTY]
     `!(m:B measure_space) t. t = {} ==> measure_null m t`) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    X_GEN_TAC `u:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s1:B` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `s2:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier R /\ (w:B) IN ring_carrier R /\
                  (s1:B) IN ring_carrier R /\ (s2:B) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 R IN (h:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_SUB_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add R (ring_sub R w z) (s2:B) = s1` ASSUME_TAC THENL
     [MATCH_MP_TAC shift_lemma THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s2:B`; `ring_0 R:B`; `ring_sub R w z:B`])
      THEN
    ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    ASM_MESON_TAC[RING_SUB_EQ_0]);;

let BOREL_IN_TOPOLOGICAL_RING_MUL_PREIMAGE = prove
 (`!(R:B ring) (topo:B topology) c t.
        topological_ring R topo /\ c IN ring_carrier R /\ borel_in topo t
        ==> borel_in topo {x | x IN ring_carrier R /\ ring_mul R c x IN t}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [topological_ring]) THEN
  MP_TAC(ISPECL [`topo:B topology`; `topo:B topology`;
                 `\x. ring_mul (R:B ring) c x`; `t:B->bool`]
         BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST]);;

let ADELIC_BOX_FUNDAMENTAL_DOMAIN = prove
 (`!(k:A ring) w m.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w /\
        measure_carrier m = ring_carrier(adele_ring k) /\
        (!s. borel_in (adele_topology k) s ==> s IN measure_sets m)
        ==> fundamental_domain (IMAGE (adele_map k) (ring_carrier k))
                               (ring_add (adele_ring k)) m (adelic_box k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_sets m` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC(BOREL_IN_ADELIC_BOX) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (adele_map(k:A ring)) (ring_carrier k) SUBSET
                ring_carrier(adele_ring k)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [ring_homomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(adele_ring k)
        ==> ?!y. y IN ring_carrier k /\
                 ring_add (adele_ring k) (adele_map k y) x IN
                 adelic_box (k:A ring) w`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ADELIC_BOX_UNIQUE_TRANSLATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_AND_THM;
              TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")) THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE THEN REPEAT CONJ_TAC
    THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[adelic_box; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_IMAGE] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_sub k (b:A) a` THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_SUB]);
    REWRITE_TAC[EXISTS_IN_IMAGE] THEN USE_THEN "ex" MATCH_ACCEPT_TAC;
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]]);;

let ADELIC_BOX_PREIMAGE_MUL_FUNDAMENTAL_DOMAIN =
  let scale_lemma = prove
   (`!(R:B ring) (h:B->bool) (s:B->bool) c d.
          c IN ring_carrier R /\ d IN ring_carrier R /\
          ring_mul R c d = ring_1 R /\ h SUBSET ring_carrier R /\
          (!z. z IN h ==> ring_mul R c z IN h) /\
          (!z. z IN h ==> ring_mul R d z IN h)
          ==> (!x. x IN ring_carrier R ==> ?z. z IN h /\ ring_add R z x IN s)
          ==> (!x y1 y2. x IN ring_carrier R /\ y1 IN h /\ y2 IN h /\
                         ring_add R y1 x IN s /\ ring_add R y2 x IN s
                         ==> y1 = y2)
          ==> (!x. x IN ring_carrier R
                   ==> ?z. z IN h /\
                           ring_add R z x IN
                           {x | x IN ring_carrier R /\ ring_mul R c x IN s}) /\
              (!x y1 y2. x IN ring_carrier R /\ y1 IN h /\ y2 IN h /\
                         ring_add R y1 x IN
                         {x | x IN ring_carrier R /\ ring_mul R c x IN s} /\
                         ring_add R y2 x IN
                         {x | x IN ring_carrier R /\ ring_mul R c x IN s}
                         ==> y1 = y2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(LABEL_TAC "ex") THEN DISCH_THEN(LABEL_TAC "un") THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `ring_mul R d c = ring_1 (R:B ring)` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul R c d:B` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REMOVE_THEN "un" (K ALL_TAC) THEN
      REMOVE_THEN "ex" (MP_TAC o SPEC `ring_mul R c x:B`) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul R d z:B` THEN
      SUBGOAL_THEN `(z:B) IN ring_carrier R` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
                   RING_MUL_LID];
      REMOVE_THEN "ex" (K ALL_TAC) THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y1:B`; `y2:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y1:B) IN ring_carrier R /\ (y2:B) IN ring_carrier R`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul R c y1:B = ring_mul R c y2` MP_TAC THENL
       [REMOVE_THEN "un" MATCH_MP_TAC THEN EXISTS_TAC `ring_mul R c x:B` THEN
        ASM_SIMP_TAC[RING_MUL; GSYM RING_ADD_LDISTRIB];
        REMOVE_THEN "un" (K ALL_TAC) THEN
        DISCH_THEN(MP_TAC o AP_TERM `ring_mul R (d:B)`) THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]]]) in
  prove
   (`!(k:A ring) w a m.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          a IN ring_carrier k /\ ~(a = ring_0 k) /\
          measure_carrier m = ring_carrier(adele_ring k) /\
          (!s. borel_in (adele_topology k) s ==> s IN measure_sets m)
          ==> fundamental_domain (IMAGE (adele_map k) (ring_carrier k))
               (ring_add (adele_ring k)) m
               {x | x IN ring_carrier(adele_ring k) /\
                    ring_mul (adele_ring k) (adele_map k a) x
                    IN adelic_box k w}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (adele_map(k:A ring)) (ring_carrier k) SUBSET
                  ring_carrier(adele_ring k)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
                  GEN_REWRITE_RULE I [ring_homomorphism]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> adele_map k x IN ring_carrier(adele_ring(k:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (adele_map(k:A ring)) (ring_carrier k) SUBSET
                   ring_carrier(adele_ring k)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b z. b IN ring_carrier k /\ z IN IMAGE (adele_map k) (ring_carrier k)
            ==> ring_mul (adele_ring k) (adele_map k b) z IN
                IMAGE (adele_map(k:A ring)) (ring_carrier k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `ring_mul k (b:A) u` THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier(adele_ring k) /\
           ring_mul (adele_ring k) (adele_map k a) x IN adelic_box (k:A ring) w}
      IN measure_sets m`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC
       BOREL_IN_TOPOLOGICAL_RING_MUL_PREIMAGE THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING] THEN
      MATCH_MP_TAC(BOREL_IN_ADELIC_BOX) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(adele_ring k)
          ==> ?!y. y IN ring_carrier k /\
                   ring_add (adele_ring k) (adele_map k y) x IN
                   adelic_box (k:A ring) w`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ADELIC_BOX_UNIQUE_TRANSLATE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_AND_THM;
                TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")) THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `IMAGE (adele_map(k:A ring)) (ring_carrier k)`;
      `adelic_box(k:A ring) w`; `adele_map k (a:A)`;
      `adele_map k (ring_inv k (a:A))`] scale_lemma) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        TRANS_TAC EQ_TRANS `adele_map k (ring_mul k a (ring_inv k (a:A)))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD] THEN
          FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1)];
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[EXISTS_IN_IMAGE] THEN USE_THEN "ex" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN MATCH_MP_TAC FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE
      THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_IMAGE] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
       (X_CHOOSE_THEN `v:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `ring_sub k (v:A) u` THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_SUB]);
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]);;
