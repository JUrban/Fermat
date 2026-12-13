(* ========================================================================= *)
(* Finite Haar volume of centre-cut Siegel sets of GL_2 over the adeles of   *)
(* a number field and of the norm-det bands of fundamental domains of        *)
(* GL_2(k).                                                                  *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/adelic_height_compact.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/lattice_tree.ml";;

(* ------------------------------------------------------------------------- *)
(* Finite slab covers from a finite cover modulo the centre.                 *)
(* ------------------------------------------------------------------------- *)
let CENTRE_CUT_SIEGEL_SET_SLAB_COVER = prove
 (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real)
    (t:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
    (a:real) (b:real).
     number_field k /\
     FINITE t /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     d1 < d2 /\
     covers_mod_centre k
      (UNIONS (IMAGE (\x. IMAGE (\h. ring_matrix_mul (adele_ring k) h x)
                                (centre_cut_siegel_set k c u d1 d2))
                     t)) /\
     &0 < a
     ==> ?t'. FINITE t' /\
              t' SUBSET group_carrier(general_linear_group(adele_ring k)) /\
              !g. g IN group_carrier(general_linear_group(adele_ring k)) /\
                  a <= idele_norm k (ring_matrix_det (adele_ring k) g) /\
                  idele_norm k (ring_matrix_det (adele_ring k) g) <= b
                  ==> ?q:A^2^2.
                        q IN group_carrier(general_linear_group k) /\
                        ring_matrix_mul (adele_ring k)
                         (ring_matrix_map (adele_map k) q) g IN
                        UNIONS
                         (IMAGE (\x. IMAGE (\h. ring_matrix_mul (adele_ring k)
                                                 h x)
                                     (centre_cut_siegel_set k c u d1 d2))
                                t')`,
  INTRO_TAC "!k c u d1 d2 t a b; nf fin sub d12 cov a0" THEN
  MP_TAC(SPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `t:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`;
    `a:real`; `b:real`] CENTRE_CUT_SIEGEL_SET_CENTRAL_SLAB_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cv")))) THEN
  EXISTS_TAC `IMAGE (\p. ring_matrix_mul (adele_ring k)
      (ring_matrix_scalar (adele_ring k) (FST p))
      (SND p:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))
    ((n:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool) CROSS
     (t:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `x:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SMT_TAC[SUBSET];
    X_GEN_TAC `g:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    DISCH_TAC THEN REMOVE_THEN "cv" (MP_TAC o SPEC `g:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
               (X_CHOOSE_THEN `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      (X_CHOOSE_THEN `x:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
       STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `q:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_CROSS] THEN
    EXISTS_TAC `(z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool),
      x:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` THEN
    ASM_REWRITE_TAC[IN_CROSS]]);;

(* ------------------------------------------------------------------------- *)
(* The contraction at a complex place s: [[1/2,b],[0,2]] at s and its        *)
(* conjugate, the identity elsewhere.                                        *)
(* ------------------------------------------------------------------------- *)
let siegel_contraction = new_definition
 `siegel_contraction (k:A ring) (s:A->complex) (b:real) =
        ring_mat2
         (RESTRICTION (complex_embeddings k)
           (\t. if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
                then Cx(inv(&2)) else Cx(&1)),
          ring_1 (finite_adele_ring (ring_of_integers k)))
         (RESTRICTION (complex_embeddings k)
           (\t. if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
                then Cx b else Cx(&0)),
          ring_0 (finite_adele_ring (ring_of_integers k)))
         (ring_0 (adele_ring k))
         (RESTRICTION (complex_embeddings k)
           (\t. if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
                then Cx(&2) else Cx(&1)),
          ring_1 (finite_adele_ring (ring_of_integers k)))`;;

let SV_GL_MUL = prove
 (`!(r:A ring) (x:A^N^N) (y:A^N^N).
     group_mul (general_linear_group r) x y = ring_matrix_mul r x y`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Centre-cut Siegel sets have finite Haar measure.                          *)
(* ------------------------------------------------------------------------- *)
let CENTRE_CUT_SIEGEL_SET_HAAR_FINITE =
  let left_invariant_measure_contraction_doubling = prove
   (`!(G:A group) (m:A measure_space) (d:A->bool) (f:A->real) (c:real)
      (r:real) (p:A) (q:A).
       left_invariant_measure G m /\ d SUBSET group_carrier G /\
       (!t. {x | x IN d /\ f x < t} IN measure_sets m) /\
       &0 < c /\ &1 < r /\ (!x. x IN d ==> c <= f x) /\
       p IN group_carrier G /\ q IN group_carrier G /\
       (!x. x IN d /\ r * c <= f x
            ==> group_mul G p x IN d /\ f(group_mul G p x) = f x / r /\
                group_mul G q x IN d /\ f(group_mul G q x) = f x / r) /\
       (!x y. x IN d /\ y IN d /\ r * c <= f x /\ r * c <= f y
              ==> ~(group_mul G p x = group_mul G q y)) /\
       {x | x IN d /\ f x < r * c} IN measure_finite m
       ==> d IN measure_finite m /\
           measure_value m d <=
           &2 * measure_value m {x | x IN d /\ f x < r * c}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `A = \n. {x:A | x IN d /\ f x < (r:real) pow n * c}` THEN
    ABBREV_TAC `L = \j. (A:num->A->bool)(SUC j) DIFF A j` THEN
    SUBGOAL_THEN `!n. (A:num->A->bool) n IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "A" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. (L:num->A->bool) j IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN ASM_SIMP_TAC[MEASURE_SETS_DIFF]; ALL_TAC] THEN
    SUBGOAL_THEN `!j x. x IN (L:num->A->bool) j <=>
                        x IN d /\ (r:real) pow j * c <= f x /\ f x < r pow SUC
                          j * c`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["L"; "A"] THEN
      REWRITE_TAC[IN_DIFF; IN_ELIM_THM; DE_MORGAN_THM; REAL_NOT_LT] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(A:num->A->bool) 1 = {x | x IN d /\ f x < (r:real) * c} /\
                  L 0 = A 1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "A" THEN REWRITE_TAC[REAL_POW_1]; ALL_TAC] THEN
      ASM_REWRITE_TAC[EXTENSION] THEN EXPAND_TAC "A" THEN
      REWRITE_TAC[IN_ELIM_THM; real_pow; REAL_MUL_LID; REAL_MUL_RID; ARITH_RULE
                  `SUC 0 = 1`;
                  REAL_POW_1] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j x. x IN (L:num->A->bool)(SUC j)
            ==> group_mul G p x IN L j /\ group_mul G q x IN L j`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `r * c <= (f:A->real) x` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r:real) pow SUC j * c` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
        check (fun th -> can (find_term ((=) `group_mul (G:A group) p`))
                            (concl th) && is_forall(concl th) &&
                         not(can (find_term ((=) `y:A`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < (r:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
      REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[real_pow] THEN
      REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. (L:num->A->bool) j IN measure_finite m /\
          measure_value m (L j) <= measure_value m (L 0) / &2 pow j`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_REWRITE_TAC[real_pow; REAL_DIV_1; REAL_LE_REFL]; ALL_TAC] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      SUBGOAL_THEN `(L:num->A->bool)(SUC j) SUBSET group_carrier G`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[SUBSET] THEN ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `p:A`;
                     `(L:num->A->bool)(SUC j)`]
                       LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `q:A`;
                     `(L:num->A->bool)(SUC j)`]
                       LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `IMAGE (group_mul G p) ((L:num->A->bool)(SUC j)) SUBSET L j /\
        IMAGE (group_mul G q) ((L:num->A->bool)(SUC j)) SUBSET L j /\
        DISJOINT (IMAGE (group_mul G p) ((L:num->A->bool)(SUC j)))
                 (IMAGE (group_mul G q) ((L:num->A->bool)(SUC j)))`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; DISJOINT; EXTENSION; IN_INTER;
                    NOT_IN_EMPTY; IN_IMAGE] THEN
        ASM_SIMP_TAC[] THEN X_GEN_TAC `z:A` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
                                   (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `r * c <= (f:A->real) x /\ r * c <= f y`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `(r:real) pow SUC j * c` THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN
          (CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]) THEN
          GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
          MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
          ARITH_TAC;
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (group_mul G p) ((L:num->A->bool)(SUC j)) IN measure_finite m /\
        IMAGE (group_mul G q) ((L:num->A->bool)(SUC j)) IN measure_finite m`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `(L:num->A->bool) j` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(L:num->A->bool)(SUC j) IN measure_finite m`
        ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `&2 * measure_value m ((L:num->A->bool)(SUC j)) <=
        measure_value m (L j)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`;
          `IMAGE (group_mul G p) ((L:num->A->bool)(SUC j))`;
          `IMAGE (group_mul G q) ((L:num->A->bool)(SUC j))`]
          MEASURE_VALUE_DISJOINT_UNION) THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `IMAGE (group_mul G p) ((L:num->A->bool)(SUC j)) UNION
           IMAGE (group_mul G q) ((L:num->A->bool)(SUC j))`;
          `(L:num->A->bool) j`] MEASURE_VALUE_MONO) THEN
        ASM_SIMP_TAC[MEASURE_SETS_UNION; UNION_SUBSET] THEN ASM_SMT_TAC[
          REAL_ARITH `(a:real) + a = &2 * a`];
        ALL_TAC] THEN
      REWRITE_TAC[real_pow] THEN
      MP_TAC(SPEC `j:num` (MATCH_MP REAL_POW_LT (REAL_ARITH `&0 < (&2:real)`)))
        THEN
      SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL; REAL_ARITH `&0 < (&2:real)`] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `measure_value m ((L:num->A->bool) j) * &2 pow j` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(a:real) * &2 * b = (&2 * a) * b`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_ARITH `&0 < (&2:real)`]
        THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (A:num->A->bool) n SUBSET A(SUC n)` ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(r:real) pow n * c` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `M = measure_value m {x:A | x IN d /\ f x < (r:real) * c}` THEN
    SUBGOAL_THEN `&0 <= (M:real)` ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (A:num->A->bool) n IN measure_finite m /\
          measure_value m (A n) <= (&2 - &2 / &2 pow n) * M`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [SUBGOAL_THEN `(A:num->A->bool) 0 = {}` SUBST1_TAC THENL
         [EXPAND_TAC "A" THEN
          REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; real_pow;
                      REAL_MUL_LID] THEN
          ASM_SMT_TAC[REAL_NOT_LT];
          REWRITE_TAC[MEASURE_FINITE_EMPTY; MEASURE_VALUE_EMPTY; real_pow;
                      REAL_DIV_1] THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `(A:num->A->bool)(SUC n) = A n UNION L n /\
                    DISJOINT (A n) (L n)` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "L" THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `!n. (A:num->A->bool) n SUBSET A(SUC n)` THEN
        DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SET_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      FIRST_ASSUM(MP_TAC o SPEC `n:num` o
        check (fun th -> can (find_term ((=) `(&2:real) pow j`)) (concl th)))
          THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_DISJOINT_UNION] THEN
      SUBGOAL_THEN `measure_value m ((L:num->A->bool) 0) = M` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 - &2 / &2 pow n) * M + M / &2 pow n` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[REAL_LE_ADD2]; ALL_TAC] THEN
      MP_TAC(SPEC `n:num` (MATCH_MP REAL_POW_LT (REAL_ARITH `&0 < (&2:real)`)))
        THEN
      REWRITE_TAC[real_pow] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `UNIONS {(A:num->A->bool) n | n IN (:num)} = d`
      ASSUME_TAC THENL
     [EXPAND_TAC "A" THEN REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM;
                                       IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`r:real`; `(f:A->real) x / c`] REAL_ARCH_POW) THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `A:num->A->bool`]
      MEASURE_INCREASING_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!n. measure_value m ((A:num->A->bool) n) <= &2 * M`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 - &2 / &2 pow n) * M` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &2 - x <= &2`) THEN
      SIMP_TAC[REAL_LE_DIV; REAL_POW_LE; REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `?b. !n. measure_value m ((A:num->A->bool) n) <= b`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\n. measure_value m ((A:num->A->bool) n)` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; ALWAYS_EVENTUALLY]) in
  let siegel_contraction_entry_infinite_adele = prove
   (`!(k:A ring) (s:A->complex) (z:real) (w:real).
       s IN complex_embeddings k
       ==> RESTRICTION (complex_embeddings k)
            (\t. if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
                 then Cx z else Cx w) IN ring_carrier(infinite_adele_ring k)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    SUBGOAL_THEN
     `(RESTRICTION (ring_carrier k) (cnj o g) = s <=>
       g = RESTRICTION (ring_carrier k) (cnj o (s:A->complex))) /\
      (RESTRICTION (ring_carrier k) (cnj o g) =
       RESTRICTION (ring_carrier k) (cnj o s) <=> g = s)`
    (fun th -> REWRITE_TAC[th]) THENL
     [(ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]); ALL_TAC] THEN
    ASM_CASES_TAC `g:A->complex = s` THEN
    ASM_CASES_TAC `g = RESTRICTION (ring_carrier k) (cnj o (s:A->complex))` THEN
    ASM_REWRITE_TAC[CNJ_CX]) in
  let siegel_contraction_in_gl2 = prove
   (`!(k:A ring) (s:A->complex) (b:real).
       s IN complex_embeddings k
       ==> siegel_contraction k s b IN
           group_carrier(general_linear_group(adele_ring k))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
                siegel_contraction_entry_infinite_adele) THEN
    ABBREV_TAC `F1 = ring_1
                (finite_adele_ring (ring_of_integers (k:A ring)))` THEN
    ABBREV_TAC `F0 = ring_0
                (finite_adele_ring (ring_of_integers (k:A ring)))` THEN
    ABBREV_TAC `e = \z w. RESTRICTION (complex_embeddings (k:A ring))
            (\t. if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
                 then Cx z else Cx w)` THEN
    SUBGOAL_THEN `!z w. (e:real->real->(A->complex)->complex) z w IN
                        ring_carrier(infinite_adele_ring k)` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `siegel_contraction k s b =
      ring_mat2 ((e:real->real->(A->complex)->complex) (inv(&2)) (&1),F1)
                (e b (&0),F0) (ring_0 (adele_ring k)) (e (&2) (&1),F1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[siegel_contraction] THEN EXPAND_TAC "e" THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(F1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
                  ring_carrier(finite_adele_ring(ring_of_integers k)) /\
                  F0 IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["F1"; "F0"] THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
    SUBGOAL_THEN `!z w. ((e:real->real->(A->complex)->complex) z w,F1) IN
                        ring_carrier(adele_ring k) /\
                        (e z w,F0) IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k)
        ((e:real->real->(A->complex)->complex) (inv(&2)) (&1),F1)
        (e (&2) (&1),F1) = ring_1 (adele_ring k)`
    (fun th -> REWRITE_TAC[th; RING_UNIT_1]) THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
    CONJ_TAC THENL
     [ALL_TAC; MAP_EVERY EXPAND_TAC ["F1"] THEN
      SIMP_TAC[RING_MUL_LID; RING_1]] THEN
    EXPAND_TAC "e" THEN
    (REWRITE_TAC[INFINITE_ADELE_RING; PRODUCT_RING] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:A->complex` THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      REWRITE_TAC[GSYM CX_MUL; CX_INJ; COMPLEX_RING_CLAUSES] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC)) in
  let siegel_contraction_mul_component = prove
   (`!(k:A ring) (s:A->complex) (b:real) g (t:A->complex).
       s IN complex_embeddings k /\ t IN complex_embeddings k /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> (lambda i j. FST((ring_matrix_mul (adele_ring k)
                              (siegel_contraction k s b) g)$i$j) t)
           :complex^2^2 =
           if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
           then ring_matrix_mul complex_ring
                  (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2)))
                  (lambda i j. FST(g$i$j) t)
           else (lambda i j. FST(g$i$j) t)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `b:real`]
      siegel_contraction_in_gl2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) (siegel_contraction k s b) /\
                  ring_matrix (adele_ring k)
                   (g:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2; ADELE_RING_FST_COMPONENTS] THEN
    REWRITE_TAC[siegel_contraction; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS; RESTRICTION] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    (COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC COMPLEX_RING)) in
  let siegel_local_contraction_height_det = prove
   (`!(b:real) (m:complex^2^2).
       ring_matrix_det complex_ring
        (ring_matrix_mul complex_ring
          (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m) =
       ring_matrix_det complex_ring m /\
       arch_local_height
        (ring_matrix_mul complex_ring
          (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m) =
       arch_local_height m / &4`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
      [`a1:complex`; `a2:complex`; `a3:complex`; `a4:complex`] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[arch_local_height; COMPLEX_RING_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `(Cx(inv(&2)) * a1 + Cx b * a3) * (Cx(&0) * a2 + Cx(&2) * a4) -
      (Cx(inv(&2)) * a2 + Cx b * a4) * (Cx(&0) * a1 + Cx(&2) * a3) =
      a1 * a4 - a2 * a3`
    SUBST1_TAC THENL
    [(REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD); ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    REWRITE_TAC[real_div; REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB;
                REAL_INV_MUL] THEN
    (CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC)) in
  let siegel_local_window_sq_eq_norm = prove
   (`!m:complex^2^2.
       ~(m$2$1 = Cx(&0) /\ m$2$2 = Cx(&0))
       ==> arch_window_sq m =
           norm((m$1$1 * cnj(m$2$1) + m$1$2 * cnj(m$2$2)) /
                Cx(norm(m$2$1) pow 2 + norm(m$2$2) pow 2)) pow 2`,
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
      [`a1:complex`; `a2:complex`; `a3:complex`; `a4:complex`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[arch_window_sq; arch_local_height; COMPLEX_RING_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN `&0 < norm(a3:complex) pow 2 + norm(a4:complex) pow 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 <= (x:real) /\ &0 <= y /\ ~(x = &0 /\ y = &0) ==> &0 < x + y`) THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; COMPLEX_NORM_ZERO;
                      REAL_LE_POW_2; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(a1 * cnj a3 + a2 * cnj a4) pow 2 =
      (norm(a1:complex) pow 2 + norm(a2:complex) pow 2) *
      (norm(a3:complex) pow 2 + norm(a4:complex) pow 2) -
      norm(a1 * a4 - a2 * a3) pow 2`
    ASSUME_TAC THENL
     [(REWRITE_TAC[GSYM CX_INJ; CX_SUB; CX_MUL; CX_ADD; CX_POW;
                  COMPLEX_NORM_POW_2; CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_CNJ] THEN
        CONV_TAC COMPLEX_RING);
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_POW_DIV;
                 REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
    (POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
      CONV_TAC REAL_FIELD)) in
  let siegel_local_contraction_x = prove
   (`!(b:real) (x:complex^2^2->complex) (m:complex^2^2).
       (!n. x n = (n$1$1 * cnj(n$2$1) + n$1$2 * cnj(n$2$2)) /
                  Cx(norm(n$2$1) pow 2 + norm(n$2$2) pow 2)) /\
       ~(m$2$1 = Cx(&0) /\ m$2$2 = Cx(&0))
       ==> x (ring_matrix_mul complex_ring
               (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m) =
           x m / Cx(&4) + Cx(b / &2)`,
    REPEAT GEN_TAC THEN
    SPEC_TAC(`m:complex^2^2`,`m:complex^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
      [`a1:complex`; `a2:complex`; `a3:complex`; `a4:complex`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN `~(a3 * cnj a3 + a4 * cnj a4 = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_POW_2; GSYM CX_POW; GSYM CX_ADD;
                  CX_INJ] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (x:real) /\ &0 <= y /\ ~(x = &0 /\ y = &0) ==> ~(x + y = &0)`)
         THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; COMPLEX_NORM_ZERO;
                      REAL_LE_POW_2; ARITH_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_POW_MUL] THEN
    REWRITE_TAC[CX_ADD; CX_MUL; CX_POW; COMPLEX_NORM_POW_2; CNJ_MUL; CNJ_CX;
                CX_INV; CX_DIV] THEN
    (CONV_TAC COMPLEX_FIELD)) in
  let siegel_contraction_mul_snd =
    let lemma = prove
     (`!(k:A ring)
        (x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) y.
         SND(ring_0 (adele_ring k)) =
         ring_0 (finite_adele_ring (ring_of_integers k)) /\
         SND(ring_add (adele_ring k) x y) =
         ring_add (finite_adele_ring (ring_of_integers k)) (SND x) (SND y) /\
         SND(ring_mul (adele_ring k) x y) =
         ring_mul (finite_adele_ring (ring_of_integers k)) (SND x) (SND y)`,
      GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]) in
    prove
     (`!(k:A ring) (s:A->complex) (b:real)
        (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
         s IN complex_embeddings k /\
         g IN group_carrier(general_linear_group(adele_ring k))
         ==> ((lambda i j. SND((ring_matrix_mul (adele_ring k)
                                 (siegel_contraction k s b) g)$i$j))
              :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) =
             (lambda i j. SND(g$i$j))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `b:real`]
        siegel_contraction_in_gl2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_matrix (adele_ring k) (siegel_contraction k s b) /\
                    ring_matrix (adele_ring k)
                     (g:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
      STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> SND((g:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                      $i$j) IN
                  ring_carrier(finite_adele_ring(ring_of_integers k))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        UNDISCH_TAC
         `ring_matrix (adele_ring k)
           (g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_ring; PROD_RING] THEN
        SPEC_TAC(`(g:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                  $i$j`,
                 `p:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_2; lemma] THEN
      REWRITE_TAC[siegel_contraction; RING_MAT2_COMPONENT; lemma; SND] THEN
      (ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_LZERO;
                   RING_ADD_RZERO; RING_MUL; RING_0; ARITH; LE_REFL])) in
  let siegel_local_contraction_mem = prove
   (`!(b:real) (u:real) (c:real) (d1:real) (d2:real) (m:complex^2^2).
       &4 * c <= arch_local_height m /\ arch_window_sq m <= u pow 2 /\
       d1 <= norm(ring_matrix_det complex_ring m) /\
       norm(ring_matrix_det complex_ring m) <= d2 /\
       &0 < d1 /\ abs b <= &3 * abs u / &2
       ==> c <= arch_local_height
                (ring_matrix_mul complex_ring
                  (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m) /\
           arch_window_sq
            (ring_matrix_mul complex_ring
              (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m)
           <= u pow 2 /\
           d1 <= norm(ring_matrix_det complex_ring
                  (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m)) /\
           norm(ring_matrix_det complex_ring
                 (ring_matrix_mul complex_ring
                   (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m))
           <= d2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[siegel_local_contraction_height_det] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n:complex^2^2. ~(ring_matrix_det complex_ring n = Cx(&0))
                      ==> ~(n$2$1 = Cx(&0) /\ n$2$2 = Cx(&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                  COMPLEX_RING_MATRIX_DET_MAT2] THEN
      MAP_EVERY X_GEN_TAC
       [`a1:complex`; `a2:complex`; `a3:complex`; `a4:complex`] THEN
      ASM_CASES_TAC `a3 = Cx(&0)` THEN ASM_CASES_TAC `a4 = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `(d1:real) <= norm(ring_matrix_det complex_ring
                                      (m:complex^2^2))` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `P = ring_matrix_mul complex_ring
           (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2)))
           (m:complex^2^2)` THEN
    SUBGOAL_THEN
     `~((m:complex^2^2)$2$1 = Cx(&0) /\ m$2$2 = Cx(&0)) /\
      ~((P:complex^2^2)$2$1 = Cx(&0) /\ P$2$2 = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXPAND_TAC "P" THEN ASM_REWRITE_TAC[siegel_local_contraction_height_det];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`b:real`;
      `\n:complex^2^2. (n$1$1 * cnj(n$2$1) + n$1$2 * cnj(n$2$2)) /
                       Cx(norm(n$2$1) pow 2 + norm(n$2$2) pow 2)`;
      `m:complex^2^2`] siegel_local_contraction_x) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `m:complex^2^2` siegel_local_window_sq_eq_norm) THEN
    MP_TAC(ISPEC `P:complex^2^2` siegel_local_window_sq_eq_norm) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    ABBREV_TAC
     `X = ((m:complex^2^2)$1$1 * cnj(m$2$1) + m$1$2 * cnj(m$2$2)) /
          Cx(norm(m$2$1) pow 2 + norm(m$2$2) pow 2)` THEN
    UNDISCH_TAC `arch_window_sq (m:complex^2^2) <= u pow 2` THEN
    ASM_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS; REAL_ABS_NORM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`X / Cx(&4)`; `Cx(b / &2)`] NORM_TRIANGLE) THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM;
                REAL_ABS_DIV] THEN
    ASM_REAL_ARITH_TAC) in
  let centre_cut_siegel_set_contraction_mul_mem = prove
   (`!(k:A ring) (s:A->complex) (b:real) (c:real) (u:real) (d1:real) (d2:real)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       s IN complex_embeddings k /\ &0 < d1 /\ abs b <= &3 * abs u / &2 /\
       g IN centre_cut_siegel_set k c u d1 d2 /\
       &4 * c <= arch_local_height (lambda i j. FST(g$i$j) s)
       ==> ring_matrix_mul (adele_ring k) (siegel_contraction k s b) g IN
           centre_cut_siegel_set k c u d1 d2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      centre_cut_siegel_set k c u d1 d2` THEN
    REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM; adelic_level_zero] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[siegel_contraction_mul_snd] THEN
      MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring))
          :((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `siegel_contraction (k:A ring) s b`;
        `g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL) THEN
      ASM_SIMP_TAC[siegel_contraction_in_gl2] THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    X_GEN_TAC `t:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `b:real`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `t:A->complex`] siegel_contraction_mul_component) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `&4 * c <= arch_local_height (lambda i j. FST((g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j) t)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[ARCH_LOCAL_HEIGHT_CNJ_EMBEDDING];
      ALL_TAC] THEN
    MATCH_MP_TAC siegel_local_contraction_mem THEN ASM_SIMP_TAC[]) in
  let siegel_local_contraction_ne = prove
   (`!(b:real) (u:real) (m:complex^2^2) (m':complex^2^2).
       abs u / &2 < b /\
       arch_window_sq m <= u pow 2 /\ arch_window_sq m' <= u pow 2 /\
       ~(ring_matrix_det complex_ring m = Cx(&0)) /\
       ~(ring_matrix_det complex_ring m' = Cx(&0))
       ==> ~(ring_matrix_mul complex_ring
              (ring_mat2 (Cx(inv(&2))) (Cx b) (Cx(&0)) (Cx(&2))) m =
             ring_matrix_mul complex_ring
              (ring_mat2 (Cx(inv(&2))) (Cx(--b)) (Cx(&0)) (Cx(&2))) m')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n:complex^2^2. ~(ring_matrix_det complex_ring n = Cx(&0))
                      ==> ~(n$2$1 = Cx(&0) /\ n$2$2 = Cx(&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                  COMPLEX_RING_MATRIX_DET_MAT2] THEN
      MAP_EVERY X_GEN_TAC
       [`a1:complex`; `a2:complex`; `a3:complex`; `a4:complex`] THEN
      ASM_CASES_TAC `a3 = Cx(&0)` THEN ASM_CASES_TAC `a4 = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((m:complex^2^2)$2$1 = Cx(&0) /\ m$2$2 = Cx(&0)) /\
      ~((m':complex^2^2)$2$1 = Cx(&0) /\ m'$2$2 = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `m:complex^2^2` siegel_local_window_sq_eq_norm) THEN
    MP_TAC(ISPEC `m':complex^2^2` siegel_local_window_sq_eq_norm) THEN
    MP_TAC(ISPECL
     [`--b:real`;
      `\n:complex^2^2. (n$1$1 * cnj(n$2$1) + n$1$2 * cnj(n$2$2)) /
                       Cx(norm(n$2$1) pow 2 + norm(n$2$2) pow 2)`;
      `m':complex^2^2`] siegel_local_contraction_x) THEN
    MP_TAC(ISPECL
     [`b:real`;
      `\n:complex^2^2. (n$1$1 * cnj(n$2$1) + n$1$2 * cnj(n$2$2)) /
                       Cx(norm(n$2$1) pow 2 + norm(n$2$2) pow 2)`;
      `m:complex^2^2`] siegel_local_contraction_x) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC
     `X = ((m:complex^2^2)$1$1 * cnj(m$2$1) + m$1$2 * cnj(m$2$2)) /
          Cx(norm(m$2$1) pow 2 + norm(m$2$2) pow 2)` THEN
    ABBREV_TAC
     `Y = ((m':complex^2^2)$1$1 * cnj(m'$2$1) + m'$1$2 * cnj(m'$2$2)) /
          Cx(norm(m'$2$1) pow 2 + norm(m'$2$2) pow 2)` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `abs(norm(X:complex)) <= abs u /\
                  abs(norm(Y:complex)) <= abs u`
    MP_TAC THENL
     [REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN ASM_SMT_TAC[];
      REWRITE_TAC[REAL_ABS_NORM] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `(Y:complex) - X = Cx(&4 * b)` ASSUME_TAC THENL
     [UNDISCH_TAC `(X:complex) / Cx(&4) + Cx(b / &2) =
                   Y / Cx(&4) + Cx(--b / &2)` THEN
      REWRITE_TAC[CX_DIV; CX_NEG; CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(NORM_ARITH `norm((Y:complex) - X) <= norm Y + norm X`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(SPEC `u:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC) in
  let centre_cut_siegel_set_contraction_mul_ne = prove
   (`!(k:A ring) (s:A->complex) (b:real) (c:real) (u:real) (d1:real) (d2:real)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (g':(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       s IN complex_embeddings k /\ &0 < d1 /\ abs u / &2 < b /\
       g IN centre_cut_siegel_set k c u d1 d2 /\
       g' IN centre_cut_siegel_set k c u d1 d2
       ==> ~(ring_matrix_mul (adele_ring k) (siegel_contraction k s b) g =
             ring_matrix_mul (adele_ring k) (siegel_contraction k s (--b)) g')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        h IN centre_cut_siegel_set k c u d1 d2
        ==> arch_window_sq (lambda i j. FST(h$i$j) s) <= u pow 2 /\
            ~(ring_matrix_det complex_ring
               ((lambda i j. FST(h$i$j) s):complex^2^2) = Cx(&0)) /\
            h IN group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM; adelic_level_zero] THEN
      X_GEN_TAC
       `h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
                 RULE_ASSUM_TAC(REWRITE_RULE[th; COMPLEX_NORM_0])) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `g:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
                       th) THEN
      MP_TAC(SPEC `g':(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
                        th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `\h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        (lambda i j. FST(h$i$j) (s:A->complex)):complex^2^2`) THEN
    BETA_TAC THEN ONCE_REWRITE_TAC[TAUT `(p ==> F) <=> ~p`] THEN
    ASM_SIMP_TAC[siegel_contraction_mul_component] THEN
    MATCH_MP_TAC siegel_local_contraction_ne THEN
    EXISTS_TAC `u:real` THEN ASM_REWRITE_TAC[]) in
  let sv_closed_le = prove
     (`!(tp:B topology) (f:B->real) (g:B->real).
         continuous_map (tp,euclideanreal) f /\
         continuous_map (tp,euclideanreal) g
         ==> closed_in tp {x | x IN topspace tp /\ f x <= g x}`,
      (* Multivariate/metric.ml *)
      ACCEPT_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE) in
  let sv_closed_forall = prove
     (`!(tp:B topology) (t:C->bool) (P:C->B->bool).
         (!i. i IN t ==> closed_in tp {x | x IN topspace tp /\ P i x})
         ==> closed_in tp {x | x IN topspace tp /\ !i. i IN t ==> P i x}`,
      (* Multivariate/metric.ml *)
      ACCEPT_TAC CLOSED_IN_FORALL_IN) in
  let sv_closed_conj = prove
     (`!(tp:B topology) (P:B->bool) (Q:B->bool).
         closed_in tp {x | x IN topspace tp /\ P x} /\
         closed_in tp {x | x IN topspace tp /\ Q x}
         ==> closed_in tp {x | x IN topspace tp /\ P x /\ Q x}`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `{x | x IN topspace tp /\ (P:B->bool) x /\ Q x} =
        {x | x IN topspace tp /\ P x} INTER {x | x IN topspace tp /\ Q x}`
      SUBST1_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[CLOSED_IN_INTER]]) in
  let sv_den_nz = prove
     (`!a b c d:complex.
           ~(a * d - b * c = Cx(&0)) ==> ~(norm c pow 2 + norm d pow 2 = &0)`,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[REAL_SOS_EQ_0; COMPLEX_NORM_ZERO; DE_MORGAN_THM] THEN
      ASM_CASES_TAC `c = Cx(&0)` THEN ASM_CASES_TAC `d = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]) in
  let sv_arch_cont = prove
     (`!(k:A ring) (s:A->complex).
         number_field k /\ s IN complex_embeddings k
         ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k)
                :((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 topology,
               euclideanreal)
              (\m. arch_local_height (lambda i j. FST(m$i$j) s)) /\
             continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k)
                :((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 topology,
               euclideanreal)
              (\m. arch_window_sq (lambda i j. FST(m$i$j) s)) /\
             continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k)
                :((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 topology,
               euclideanreal)
              (\m. norm(ring_matrix_det complex_ring
                         ((lambda i j. FST(m$i$j) s):complex^2^2)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[arch_window_sq] THEN
      REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; ARCH_LOCAL_HEIGHT_MAT2;
                  RING_MAT2_COMPONENT; COMPLEX_RING_MATRIX_DET_MAT2] THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> continuous_map
                   (general_linear_topology (adele_ring k) (adele_topology k)
                     :((((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                      topology,
                    euclidean)
                   (\m. FST(m$i$j) (s:A->complex))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `(\m:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
             FST(m$i$j) (s:A->complex)) =
          (\y:(A->complex)->complex. y s) o FST o
          (\m:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. m$i$j)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `infinite_adele_topology(k:A ring)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `adele_topology(k:A ring)` THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY;
                         TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2];
            REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST]];
          REWRITE_TAC[infinite_adele_topology] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
          MP_TAC(ISPECL [`(\g:A->complex. (euclidean:complex topology))`;
                         `complex_embeddings(k:A ring)`;
                         `s:A->complex`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
          ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN MATCH_ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!m. m IN topspace
              (general_linear_topology (adele_ring k) (adele_topology k)
                :((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 topology)
            ==> ~(norm(FST(m$2$1) (s:A->complex)) pow 2 +
                  norm(FST(m$2$2) s) pow 2 = &0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; FORALL_RING_MAT2] THEN
        MAP_EVERY X_GEN_TAC
         [`a:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `b:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `c:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `d:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
                    RING_MAT2_COMPONENT] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`;
                       `ring_matrix_det (adele_ring(k:A ring))
                          (ring_mat2 a b c d)`;
                       `s:A->complex`] IDELE_FST_COMPONENT_NONZERO) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; ADELE_RING_FST_COMPONENTS] THEN
        MATCH_ACCEPT_TAC sv_den_nz;
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
          MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
          ASM_SIMP_TAC[ARITH];
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC THEN
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
          MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_SIMP_TAC[ARITH]];
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC THEN
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
          MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_SIMP_TAC[ARITH];
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
            MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
            MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
            ASM_SIMP_TAC[ARITH];
            MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC THEN
            MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
            MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_SIMP_TAC[ARITH]]];
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
        ASM_SIMP_TAC[ARITH]]) in
  let sv_centre_cut_siegel_set_borel = prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real).
       number_field k
       ==> borel_in (general_linear_topology (adele_ring k) (adele_topology k))
                    (centre_cut_siegel_set k c u d1 d2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `centre_cut_siegel_set (k:A ring) c u d1 d2 =
      adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
      {g | g IN topspace
                 (general_linear_topology (adele_ring k) (adele_topology k)) /\
           !s. s IN complex_embeddings k
               ==> c <= arch_local_height (lambda i j. FST(g$i$j) s) /\
                   arch_window_sq (lambda i j. FST(g$i$j) s) <= u pow 2 /\
                   d1 <= norm(ring_matrix_det complex_ring
                               ((lambda i j. FST(g$i$j) s):complex^2^2)) /\
                   norm(ring_matrix_det complex_ring
                         ((lambda i j. FST(g$i$j) s):complex^2^2)) <= d2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; centre_cut_siegel_set; IN_INTER; IN_ELIM_THM;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      REWRITE_TAC[adelic_level_zero; IN_ELIM_THM] THEN SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      ASM_SIMP_TAC[OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER];
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN] THEN
    MATCH_MP_TAC sv_closed_forall THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] sv_arch_cont) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC sv_closed_conj THEN CONJ_TAC) THEN
    MATCH_MP_TAC sv_closed_le THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]) in
  let sv_height_cap_borel = prove
   (`!(k:A ring) (Q:(A->complex)->bool) (e:real).
       number_field k /\ Q SUBSET complex_embeddings k
       ==> borel_in (general_linear_topology (adele_ring k) (adele_topology k))
            {g:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
             g IN topspace
                   (general_linear_topology (adele_ring k)
                    (adele_topology k)) /\
             !t. t IN Q ==> arch_local_height (lambda i j. FST(g$i$j) t) < e}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
       g IN topspace
             (general_linear_topology (adele_ring k) (adele_topology k)) /\
       !t. t IN Q ==> arch_local_height (lambda i j. FST(g$i$j) t) < e} =
      topspace (general_linear_topology (adele_ring k) (adele_topology k)) DIFF
      UNIONS (IMAGE (\t:A->complex.
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
         g IN topspace
               (general_linear_topology (adele_ring k) (adele_topology k)) /\
         e <= arch_local_height (lambda i j. FST(g$i$j) t)}) Q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNIONS; EXISTS_IN_IMAGE;
                  IN_ELIM_THM] THEN
      MESON_TAC[REAL_NOT_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_DIFF THEN REWRITE_TAC[BOREL_IN_TOPSPACE] THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN MATCH_MP_TAC CLOSED_IN_UNIONS THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_MESON_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `t:A->complex` THEN
    DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A->complex`] sv_arch_cont) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC sv_closed_le THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]) in
  let sv_contraction_mul_height = prove
   (`!(k:A ring) (s:A->complex) (b:real)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (t:A->complex).
       s IN complex_embeddings k /\ t IN complex_embeddings k /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> arch_local_height
            (lambda i j. FST((ring_matrix_mul (adele_ring k)
                               (siegel_contraction k s b) g)$i$j) t) =
           if t = s \/ t = RESTRICTION (ring_carrier k) (cnj o s)
           then arch_local_height (lambda i j. FST(g$i$j) t) / &4
           else arch_local_height (lambda i j. FST(g$i$j) t)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[siegel_contraction_mul_component] THEN
    COND_CASES_TAC THEN REWRITE_TAC[siegel_local_contraction_height_det]) in
  let sv_cap_contraction = prove
   (`!(k:A ring) (s:A->complex) (b:real) (c:real) (u:real) (d1:real) (d2:real)
      (Q:(A->complex)->bool)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       s IN complex_embeddings k /\ Q SUBSET complex_embeddings k /\
       ~(s IN Q) /\ &0 < c /\ &0 < d1 /\ abs b <= &3 * abs u / &2 /\
       x IN centre_cut_siegel_set k c u d1 d2 /\
       (!t. t IN Q ==> arch_local_height (lambda i j. FST(x$i$j) t) < &4 * c) /\
       &4 * c <= arch_local_height (lambda i j. FST(x$i$j) s)
       ==> ring_matrix_mul (adele_ring k) (siegel_contraction k s b) x IN
           centre_cut_siegel_set k c u d1 d2 /\
           (!t. t IN Q
                ==> arch_local_height
                     (lambda i j. FST((ring_matrix_mul (adele_ring k)
                       (siegel_contraction k s b) x)$i$j) t) < &4 * c) /\
           arch_local_height
            (lambda i j. FST((ring_matrix_mul (adele_ring k)
                       (siegel_contraction k s b) x)$i$j) s) =
           arch_local_height (lambda i j. FST(x$i$j) s) / &4`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring))) /\
      !t. t IN complex_embeddings k
          ==> c <= arch_local_height (lambda i j. FST(x$i$j) t)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `x IN centre_cut_siegel_set (k:A ring) c u d1 d2` THEN
      REWRITE_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC centre_cut_siegel_set_contraction_mul_mem THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `arch_local_height (lambda i j. FST((x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
          (t:A->complex)) < &4 * c /\
        c <= arch_local_height (lambda i j. FST(x$i$j) t)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[sv_contraction_mul_height] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[sv_contraction_mul_height]]) in
  let sv_cap_induction = prove
   (`!(k:A ring)
     (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)measure_space) (c:real) (U:real) (d1:real) (d2:real).
       number_field k /\
       haar_measure (general_linear_group (adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) m /\
       &0 < c /\ &0 < d1 /\ &0 < U
       ==> !P. FINITE P
               ==> P SUBSET complex_embeddings k
                   ==>
                     {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2 | g IN centre_cut_siegel_set
                       k c U d1 d2 /\
                         !t. t IN complex_embeddings k DIFF P
                             ==> arch_local_height (lambda i j. FST((g)$i$j) t)
                               < &4 * c} IN measure_finite m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN
     `abs U <= &3 * abs U / &2 /\ abs(--U) <= &3 * abs U / &2 /\ abs U / &2 < U`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2. g IN centre_cut_siegel_set (k:A ring) c U d1 d2
             ==> g IN
               group_carrier(general_linear_group(adele_ring(k:A ring))) /\
                 !t. t IN complex_embeddings(k:A ring) ==> c <=
                   arch_local_height (lambda i j. FST((g)$i$j) t)`
    ASSUME_TAC THENL
     [REWRITE_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(Q1:(A->complex)->bool) (Q2:(A->complex)->bool) (e1:real) (e2:real).
        Q1 SUBSET complex_embeddings(k:A ring) /\ Q2 SUBSET
          complex_embeddings(k:A ring)
        ==>
          {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | g IN centre_cut_siegel_set (k:A ring) c U d1 d2
            /\
                    (!t. t IN Q1 ==> arch_local_height
                     (lambda i j. FST((g)$i$j) t) < e1) /\
                    (!t. t IN Q2 ==> arch_local_height
                     (lambda i j. FST((g)$i$j) t) < e2)} IN measure_sets m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [radon_measure]) THEN
      SUBGOAL_THEN
       `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2 | g IN centre_cut_siegel_set (k:A ring) c U d1 d2 /\
                (!t. t IN Q1 ==> arch_local_height
                 (lambda i j. FST((g)$i$j) t) < e1) /\
                (!t. t IN Q2 ==> arch_local_height
                 (lambda i j. FST((g)$i$j) t) < e2)} =
        centre_cut_siegel_set (k:A ring) c U d1 d2 INTER
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2 | g IN topspace (general_linear_topology (adele_ring k)
          (adele_topology k)) /\ !t. t IN Q1 ==> arch_local_height (lambda i j.
          FST((g)$i$j) t) < e1} INTER
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2 | g IN topspace (general_linear_topology (adele_ring k)
          (adele_topology k)) /\ !t. t IN Q2 ==> arch_local_height (lambda i j.
          FST((g)$i$j) t) < e2}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        X_GEN_TAC
          `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2` THEN
        ASM_CASES_TAC
          `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) IN centre_cut_siegel_set (k:A ring) c U d1 d2`
            THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[BOREL_IN_INTER; sv_centre_cut_siegel_set_borel;
                     sv_height_cap_borel]];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[DIFF_EMPTY; EMPTY_SUBSET] THEN
      MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC
       `centre_cut_siegel_set (k:A ring) c U d1 d2 INTER
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2 | !s. s IN complex_embeddings(k:A ring) ==>
          arch_local_height (lambda i j. FST((g)$i$j) s) <= &4 * c}` THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`complex_embeddings(k:A ring)`; `{}:(A->complex)->bool`;
                       `&4 * (c:real)`; `&0:real`]
          (ASSUME
           `!(Q1:(A->complex)->bool) (Q2:(A->complex)->bool)
            (e1:real) (e2:real).
              Q1 SUBSET complex_embeddings(k:A ring) /\ Q2 SUBSET
                complex_embeddings(k:A ring)
              ==>
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool))^2^2 | g IN centre_cut_siegel_set (k:A ring) c U
                  d1 d2 /\
                          (!t. t IN Q1 ==> arch_local_height
                           (lambda i j. FST((g)$i$j) t) < e1) /\
                          (!t. t IN Q2 ==> arch_local_height
                           (lambda i j. FST((g)$i$j) t) < e2)} IN
                            measure_sets m`)) THEN
        REWRITE_TAC[SUBSET_REFL; EMPTY_SUBSET; NOT_IN_EMPTY] THEN SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
                    GEN_REWRITE_RULE I [radon_measure]) THEN
        MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_HEIGHT_CAP_COMPACT THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        MESON_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:A->complex`; `P:(A->complex)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP
                  (ASSUME `P SUBSET complex_embeddings(k:A ring)`)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `~((s:A->complex) IN complex_embeddings(k:A ring) DIFF (s INSERT P)) /\
      complex_embeddings(k:A ring) DIFF (s INSERT P) SUBSET
        complex_embeddings(k:A ring)`
    STRIP_ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `d =
      {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2 | g IN centre_cut_siegel_set (k:A ring) c U d1 d2 /\
                  !t. t IN complex_embeddings(k:A ring) DIFF (s INSERT P) ==>
                    arch_local_height (lambda i j. FST((g)$i$j) t) <
                    &4 * c}` THEN
    SUBGOAL_THEN
      `(d:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool) SUBSET
        group_carrier(general_linear_group(adele_ring(k:A ring)))` ASSUME_TAC
        THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `!e. {x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2 | x IN d /\ arch_local_height (lambda i j.
        FST((x)$i$j) s) < e} IN measure_sets m`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:real` THEN
      MP_TAC(REWRITE_RULE[SING_SUBSET; ASSUME
                          `(s:A->complex) IN complex_embeddings(k:A ring)`;
                          ASSUME `complex_embeddings(k:A ring) DIFF
                                  (s INSERT P) SUBSET
                                  complex_embeddings(k:A ring)`]
       (ISPECL [`complex_embeddings(k:A ring) DIFF (s INSERT P)`;
                `{s:A->complex}`; `&4 * (c:real)`; `e:real`]
       (ASSUME
         `!(Q1:(A->complex)->bool) (Q2:(A->complex)->bool) (e1:real) (e2:real).
            Q1 SUBSET complex_embeddings(k:A ring) /\ Q2 SUBSET
              complex_embeddings(k:A ring)
            ==>
              {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2 | g IN centre_cut_siegel_set (k:A ring) c U
                d1 d2 /\
                        (!t. t IN Q1 ==> arch_local_height
                         (lambda i j. FST((g)$i$j) t) < e1) /\
                        (!t. t IN Q2 ==> arch_local_height
                         (lambda i j. FST((g)$i$j) t) < e2)} IN
                          measure_sets m`))) THEN
      MATCH_MP_TAC(MESON[]
       `(a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2->bool) = b ==> a IN measure_sets m ==> b IN measure_sets
         m`) THEN
      EXPAND_TAC "d" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2;
                  CONJ_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. x IN d ==> c <= arch_local_height (lambda i j. FST((x)$i$j)
        s)` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2. x IN d /\ &4 * c <= arch_local_height (lambda i j.
       FST((x)$i$j) s)
             ==> ring_matrix_mul (adele_ring k)
               (siegel_contraction k s U) x IN d /\
                 arch_local_height
                   (lambda i j. FST((ring_matrix_mul (adele_ring k)
                                     (siegel_contraction k s U) x)$i$j) s) =
                   arch_local_height (lambda i j. FST((x)$i$j) s) / &4 /\
                 ring_matrix_mul (adele_ring k) (siegel_contraction k s (--U)) x
                 IN d /\
                 arch_local_height
                   (lambda i j. FST((ring_matrix_mul (adele_ring k)
                                     (siegel_contraction k s (--U)) x)$i$j) s) =
                   arch_local_height (lambda i j. FST((x)$i$j) s) / &4`
    ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC
        `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `U:real`; `c:real`; `U:real`;
                     `d1:real`; `d2:real`;
                     `complex_embeddings(k:A ring) DIFF (s INSERT P)`;
                     `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2`]
             sv_cap_contraction) THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `--U:real`; `c:real`; `U:real`;
                     `d1:real`; `d2:real`;
                     `complex_embeddings(k:A ring) DIFF (s INSERT P)`;
                     `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2`]
             sv_cap_contraction) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x
      y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. x IN d /\ y IN d /\ &4 * c <= arch_local_height (lambda i
        j. FST((x)$i$j) s) /\ &4 * c <= arch_local_height (lambda i j.
        FST((y)$i$j) s)
               ==> ~(ring_matrix_mul (adele_ring k)
                     (siegel_contraction k s U) x =
                     ring_matrix_mul (adele_ring k)
                      (siegel_contraction k s (--U)) y)`
    ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `U:real`; `c:real`; `U:real`;
                     `d1:real`; `d2:real`;
                     `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2`; `y:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
             centre_cut_siegel_set_contraction_mul_ne) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `{x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2 | x IN d /\ arch_local_height (lambda i j. FST((x)$i$j) s) <
        &4 * c} IN measure_finite m`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `{x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2 | x IN d /\ arch_local_height (lambda i j. FST((x)$i$j) s)
         < &4 * c} =
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2 | g IN centre_cut_siegel_set (k:A ring) c U d1 d2 /\ !t. t
          IN complex_embeddings(k:A ring) DIFF P ==> arch_local_height (lambda
          i j. FST((g)$i$j) t) < &4 * c}`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      EXPAND_TAC "d" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_INSERT] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring(k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
      `m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)measure_space`; `d:(((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. arch_local_height (lambda i j. FST((g)$i$j) s)`; `c:real`;
        `&4:real`;
      `siegel_contraction (k:A ring) s U`;
      `siegel_contraction (k:A ring) s (--U)`]
     left_invariant_measure_contraction_doubling) THEN
    BETA_TAC THEN REWRITE_TAC[SV_GL_MUL] THEN
    ASM_SIMP_TAC[siegel_contraction_in_gl2; REAL_ARITH `&1 < (&4:real)`]) in
 prove
 (`!(k:A ring)
   (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)measure_space) (c:real) (u:real) (d1:real) (d2:real).
     number_field k /\
     haar_measure (general_linear_group (adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) m /\
     &0 < c /\ &0 < d1
     ==> centre_cut_siegel_set k c u d1 d2 IN measure_finite m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                   A->bool)->bool))^2^2)measure_space`; `c:real`; `abs (u:real)
                     + &1`;
                 `d1:real`; `d2:real`] sv_cap_induction) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < abs (u:real) + &1`] THEN
  DISCH_THEN(MP_TAC o SPEC `complex_embeddings(k:A ring)`) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SUBSET_REFL; DIFF_EQ_EMPTY;
               NOT_IN_EMPTY] THEN
  REWRITE_TAC[SET_RULE
              `{x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2 | x IN s} = s`] THEN DISCH_TAC THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC `centre_cut_siegel_set (k:A ring) c (abs u + &1) d1 d2` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
                GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[sv_centre_cut_siegel_set_borel];
    REWRITE_TAC[SUBSET; centre_cut_siegel_set; IN_ELIM_THM] THEN
    X_GEN_TAC
      `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(u:real) pow 2` THEN
    ASM_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Norm-det bands of fundamental domains of GL_2(k) have finite Haar         *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)
let ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_DET_BAND_FINITE =
  let fundamental_domain_measure_le_translate_cover = prove
   (`!(G:A group) (gam:A->bool) (m:A measure_space) (d:A->bool) (s:A->bool).
       gam subgroup_of G /\ COUNTABLE gam /\
       (!g t. g IN gam /\ t IN measure_sets m /\ t SUBSET group_carrier G
              ==> IMAGE (group_mul G g) t IN measure_sets m /\
                  (IMAGE (group_mul G g) t IN measure_finite m <=>
                   t IN measure_finite m) /\
                  measure_value m (IMAGE (group_mul G g) t) =
                  measure_value m t) /\
       fundamental_domain gam (group_mul G) m d /\ d SUBSET group_carrier G /\
       s IN measure_finite m /\ s SUBSET group_carrier G /\
       d SUBSET UNIONS {IMAGE (group_mul G g) s | g IN gam}
       ==> d IN measure_finite m /\ measure_value m d <= measure_value m s`,
    REPEAT GEN_TAC THEN INTRO_TAC "sg cnt inv fd dsub sfin ssub cov" THEN
    SUBGOAL_THEN `(d:A->bool) IN measure_sets m /\ s IN measure_sets m`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain; MEASURE_FINITE_SUBSET_SETS; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z w. z IN gam /\ w IN gam /\ ~(z = w)
                        ==> measure_null m (IMAGE (group_mul G z) d INTER
                                            IMAGE (group_mul G w) (d:A->bool))`
    (LABEL_TAC "fdn") THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN gam ==> z IN group_carrier G /\
                                      group_inv G z IN gam`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->A` (X_CHOOSE_THEN `k:num->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))) THEN
    ABBREV_TAC `c = \n. if n IN k
                        then IMAGE (group_mul G (group_inv G ((e:num->A) n))) d
                             INTER s
                        else {}` THEN
    ABBREV_TAC `a = \n. if n IN k
                        then (d:A->bool) INTER
                             IMAGE (group_mul G ((e:num->A) n)) s
                        else {}` THEN
    SUBGOAL_THEN `!n. n IN k ==> (e:num->A) n IN gam` ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e:num->A) n IN IMAGE e k` MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (c:num->A->bool) n IN measure_finite m /\ c n SUBSET s /\
          (a:num->A->bool) n IN measure_finite m /\
          measure_value m (a n) = measure_value m (c n)`
    (LABEL_TAC "cl") THENL
     [X_GEN_TAC `n:num` THEN MAP_EVERY EXPAND_TAC ["a"; "c"] THEN
      ASM_CASES_TAC `(n:num) IN k` THEN
      ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY; EMPTY_SUBSET; INTER_SUBSET] THEN
      SUBGOAL_THEN `(e:num->A) n IN gam` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(d:A->bool) INTER IMAGE (group_mul G ((e:num->A) n)) s =
        IMAGE (group_mul G (e n))
          (IMAGE (group_mul G (group_inv G (e n))) d INTER s)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
        SUBGOAL_THEN `(e:num->A) n IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        EQ_TAC THENL
         [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)) THEN
          FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `y:A` o lhs o concl)) THEN
          SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
           [UNDISCH_TAC `(x:A) IN s` THEN
            UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN
            REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
          EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
          EXISTS_TAC `group_mul G ((e:num->A) n) x` THEN ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_LID];
          DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
                             ASSUME_TAC))) THEN
          FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `y:A` o lhs o concl)) THEN
          SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
           [UNDISCH_TAC `(z:A) IN d` THEN
            UNDISCH_TAC `(d:A->bool) SUBSET group_carrier G` THEN
            REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
          CONJ_TAC THENL
           [SUBGOAL_THEN `group_mul G ((e:num->A) n) x = z` SUBST1_TAC THENL
             [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                           GROUP_MUL_LID];
              ASM_REWRITE_TAC[]];
            EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (group_mul G (group_inv G ((e:num->A) n))) d IN measure_sets m`
      ASSUME_TAC THENL
       [USE_THEN "inv" (MP_TAC o SPECL [`group_inv G ((e:num->A) n)`;
                                       `d:A->bool`]) THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (group_mul G (group_inv G ((e:num->A) n))) d INTER s IN
        measure_finite m` ASSUME_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_INTER]; ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (group_mul G (group_inv G ((e:num->A) n))) d INTER s SUBSET
        group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "inv" (MP_TAC o SPECL [`(e:num->A) n`;
        `IMAGE (group_mul G (group_inv G ((e:num->A) n))) d INTER s`]) THEN
      ASM_SIMP_TAC[REWRITE_RULE[SUBSET] MEASURE_FINITE_SUBSET_SETS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. ~(i = j) ==> measure_null m ((c:num->A->bool) i INTER c j)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
      ASM_CASES_TAC `(i:num) IN k` THEN ASM_CASES_TAC `(j:num) IN k` THEN
      ASM_REWRITE_TAC[INTER_EMPTY; measure_null; MEASURE_FINITE_EMPTY;
                      MEASURE_VALUE_EMPTY] THEN
      REWRITE_TAC[GSYM measure_null] THEN
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `IMAGE (group_mul G (group_inv G ((e:num->A) i))) d INTER
                  IMAGE (group_mul G (group_inv G ((e:num->A) j))) d` THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      SUBGOAL_THEN `(e:num->A) i IN gam /\ e j IN gam` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "fdn" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `group_inv (G:A group)`) THEN
      SUBGOAL_THEN `(e:num->A) i IN group_carrier G /\ e j IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(i:num = j)` THEN REWRITE_TAC[] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `d = UNIONS {(a:num->A->bool) n | n IN (:num)}`
      ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
      REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "cov" (MP_TAC o SPEC `y:A` o
          REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; EXISTS_IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `n:num` THEN EXPAND_TAC "a" THEN ASM_REWRITE_TAC[IN_INTER];
        DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN EXPAND_TAC "a" THEN
        COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_INTER] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(f:num->A->bool) N. {f n | n < SUC N} = f N INSERT {f n | n < N}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!N. UNIONS {(a:num->A->bool) n | n < N} IN measure_finite m /\
          UNIONS {(c:num->A->bool) n | n < N} IN measure_finite m /\
          measure_value m (UNIONS {a n | n < N}) <=
          measure_value m (UNIONS {c n | n < N}) /\
          (!j. N <= j ==> measure_null m (UNIONS {c n | n < N} INTER c j))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[ARITH_RULE `(n:num) < 0 <=> F`;
                    SET_RULE `{(f:num->A->bool) n | n | F} = {}`; UNIONS_0;
                    MEASURE_FINITE_EMPTY; INTER_EMPTY; REAL_LE_REFL;
                    measure_null; MEASURE_VALUE_EMPTY];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[UNIONS_INSERT] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "le") (LABEL_TAC "nul")))) THEN
      USE_THEN "cl" (STRIP_ASSUME_TAC o SPEC `N:num`) THEN
      ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_UNION] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `measure_value m ((c:num->A->bool) N INTER
                       UNIONS {c n | n < N}) = &0` SUBST1_TAC THENL
         [ONCE_REWRITE_TAC[INTER_COMM] THEN
          USE_THEN "nul" (MP_TAC o SPEC `N:num`) THEN
          SIMP_TAC[measure_null; LE_REFL];
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH
          `!x y z c:real. x <= y /\ &0 <= z ==> c + x - z <= c + y - &0`) THEN
        REWRITE_TAC[MEASURE_VALUE_POS] THEN
        USE_THEN "le" (fun th -> REWRITE_TAC[th]);
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[SET_RULE
          `!s t u:A->bool.
             (s UNION t) INTER u = (s INTER u) UNION (t INTER u)`] THEN
        MATCH_MP_TAC MEASURE_NULL_UNION THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC
          `SUC N <= j` THEN ARITH_TAC;
          USE_THEN "nul" MATCH_MP_TAC THEN UNDISCH_TAC `SUC N <= j` THEN
          ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\N. UNIONS {(a:num->A->bool) n | n < N}`] MEASURE_INCREASING_UNIONS) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `UNIONS
                  {UNIONS {(a:num->A->bool) n | n < N} | N IN (:num)} = d`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM;
        IN_UNIV] THEN MESON_TAC[ARITH_RULE `n < SUC n`];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN GEN_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[SUBSET] MEASURE_FINITE_SUBSET_SETS) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[UNIONS_INSERT] THEN SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. measure_value m (UNIONS {(a:num->A->bool) n | n < N}) <=
                      measure_value m s` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `measure_value m (UNIONS {(c:num->A->bool) n | n < N})` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[REWRITE_RULE[SUBSET] MEASURE_FINITE_SUBSET_SETS] THEN
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?b. !N. measure_value m (UNIONS {(a:num->A->bool) n | n < N})
                          <= b` ASSUME_TAC THENL
     [EXISTS_TAC `measure_value (m:A measure_space) (s:A->bool)` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\N. measure_value m (UNIONS {(a:num->A->bool) n | n < N})` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[]) in
  let sv_right_translate_haar_finite =
    let sv_haar_right_translate = prove
     (`!(G:A group) (top:A topology) (m:A measure_space) (y:A).
         haar_measure G top m /\ y IN group_carrier G
         ==> haar_measure G top
              (pushforward_measure (\x:A. group_mul G x y)
               (group_carrier G) m)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                  [left_invariant_measure]) THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [topological_group]) THEN
      SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> group_mul G x y IN
                    group_carrier G`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`top:A topology`; `top:A topology`;
                       `\x:A. group_mul G x y`;
                       `\x:A. group_mul G x (group_inv G y)`;
                       `m:A measure_space`]
                      RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[homeomorphic_maps] THEN REPEAT CONJ_TAC THENL
         [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `y:A`]
                        TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
          ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
          MP_TAC(ISPECL [`G:A group`; `top:A topology`; `group_inv G (y:A)`]
                        TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
          ASM_SIMP_TAC[GROUP_INV; HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                       GROUP_MUL_RID];
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_RID]];
        REWRITE_TAC[left_invariant_measure] THEN
        ASM_SIMP_TAC[PUSHFORWARD_MEASURE] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\x:A. group_mul G x y`; `group_mul G (a:A)`;
                       `\x:A. group_mul G (group_mul G a x) y`;
                       `group_carrier G:A->bool`; `group_carrier G:A->bool`;
                       `m:A measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
        MP_TAC(ISPECL [`group_mul G (a:A)`; `\x:A. group_mul G x y`;
                       `\x:A. group_mul G (group_mul G a x) y`;
                       `group_carrier G:A->bool`; `group_carrier G:A->bool`;
                       `m:A measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
        SUBGOAL_THEN `{x:A | x IN group_carrier G /\ group_mul G x y IN
                       group_carrier G} =
                      group_carrier G` ASSUME_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL];
          ALL_TAC] THEN
        UNDISCH_TAC `~measure_null m (group_carrier G:A->bool)` THEN
        REWRITE_TAC[measure_null] THEN
        ASM_SIMP_TAC[PUSHFORWARD_MEASURE; IN_ELIM_THM; SUBSET_REFL]]) in
    prove
     (`!(k:A ring) m c u d1 d2 x.
         number_field k /\
         haar_measure (general_linear_group (adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m /\
         &0 < c /\ &0 < d1 /\
         x IN group_carrier (general_linear_group (adele_ring k))
         ==> IMAGE (\h. ring_matrix_mul (adele_ring k) h x)
                   (centre_cut_siegel_set k c u d1 d2) IN measure_finite m`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SV_GL_MUL] THEN
      SUBGOAL_THEN `measure_carrier
                    (m:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)) measure_space) =
                    group_carrier (general_linear_group
                                   (adele_ring (k:A ring)))`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
         `pushforward_measure
           (\h. group_mul (general_linear_group (adele_ring (k:A ring))) h
                 (group_inv (general_linear_group (adele_ring k))
                  (x:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)))))
           (group_carrier (general_linear_group (adele_ring k))) m`;
         `c:real`; `u:real`; `d1:real`; `d2:real`]
         CENTRE_CUT_SIEGEL_SET_HAAR_FINITE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC sv_haar_right_translate THEN
        ASM_SIMP_TAC[GROUP_INV];
        ALL_TAC] THEN
      MP_TAC(ISPECL
        [`\h. group_mul (general_linear_group (adele_ring (k:A ring))) h
               (group_inv (general_linear_group (adele_ring k))
                (x:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2))))`;
         `group_carrier (general_linear_group
                         (adele_ring
                          (k:A ring))):(((((A->complex)->complex)#((A->bool)->
                            (num->A->bool)#
                     (num->A->bool)->bool))^2^2))->bool`;
         `m:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)) measure_space`]
        PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
      MATCH_MP_TAC(MESON[] `(a:B) = b ==> a IN s ==> b IN s`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC
        `h:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2))` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN
        EXISTS_TAC `group_mul (general_linear_group (adele_ring (k:A ring))) h
                     (group_inv (general_linear_group (adele_ring k))
                      (x:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2))))` THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        DISCH_THEN(X_CHOOSE_THEN
                   `s:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2))` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(s:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2))) IN
          group_carrier (general_linear_group (adele_ring (k:A ring)))`
        ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID]]) in
  let sv_countable_gl2 = prove
   (`!k:A ring. number_field k
       ==> COUNTABLE (group_carrier(general_linear_group k:(A^2^2)group))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `COUNTABLE (ring_carrier (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        COUNTABLE_FIELD_OF_FRACTIONS) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\(j:num) (a:A). a IN ring_carrier k`
      (INST_TYPE [`:2`,`:N`] COUNTABLE_CART)) THEN
    REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `\(i:num) (w:A^2).
                    !j. 1 <= j /\ j <= dimindex(:2) ==> w$j IN ring_carrier k`
      (INST_TYPE [`:2`,`:N`; `:A^2`,`:A`] COUNTABLE_CART)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] COUNTABLE_SUBSET) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM; ring_matrix] THEN
    MESON_TAC[]) in
  let sv_global_mul_det_norm = prove
   (`!(k:A ring) (q:A^2^2)
      (h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool))^2^2)).
       number_field k /\ q IN group_carrier (general_linear_group k) /\
       h IN group_carrier (general_linear_group (adele_ring k))
       ==> ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q) h IN
           group_carrier (general_linear_group (adele_ring k)) /\
           idele_norm k (ring_matrix_det (adele_ring k)
             (ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map k) q) h)) =
           idele_norm k (ring_matrix_det (adele_ring k) h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_map (adele_map k) (q:A^2^2) IN
                  group_carrier (general_linear_group (adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP;
                    RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SV_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_matrix_map (adele_map k) (q:A^2^2) IN
       group_carrier (general_linear_group (adele_ring (k:A ring)))`;
      `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool))^2^2)) IN
       group_carrier (general_linear_group (adele_ring (k:A ring)))`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL;
                 IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID]) in
  let sv_restrict_left_invariant = prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (s:A->bool).
       left_invariant_measure G m /\ gam SUBSET group_carrier G /\
       s IN measure_sets m /\
       (!g x. g IN gam /\ x IN s ==> group_mul G g x IN s)
       ==> !g t. g IN gam /\ t IN measure_sets (restrict_measure m s) /\
                 t SUBSET group_carrier G
                 ==> IMAGE (group_mul G g) t IN
                     measure_sets (restrict_measure m s) /\
                     (IMAGE (group_mul G g) t IN
                      measure_finite (restrict_measure m s) <=>
                      t IN measure_finite (restrict_measure m s)) /\
                     measure_value (restrict_measure m s)
                       (IMAGE (group_mul G g) t) =
                     measure_value (restrict_measure m s) t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (group_mul G (g:A)) t SUBSET s` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `g:A`; `t:A->bool`]
           LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) m a b
     (phi0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)->bool).
       number_field k /\
       haar_measure (general_linear_group (adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) m /\
       &0 < a /\ a < b /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier (general_linear_group k)))
         (group_mul (general_linear_group (adele_ring k)))
         (restrict_measure m
           {g | g IN group_carrier (general_linear_group (adele_ring k)) /\
                idele_norm k (ring_matrix_det (adele_ring k) g) IN
                real_interval[a,b]})
         phi0
       ==> phi0 INTER
           {g | g IN group_carrier (general_linear_group (adele_ring k)) /\
                idele_norm k (ring_matrix_det (adele_ring k) g) IN
                real_interval[a,b]} IN measure_finite m`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `B =
      {g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2) | g IN group_carrier (general_linear_group (adele_ring k))
        /\
                  idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g) IN
                  real_interval[a,b]}` THEN
    ABBREV_TAC
     `gam = IMAGE (ring_matrix_map (adele_map (k:A ring)))
                  (group_carrier (general_linear_group
                                  k)):((((A->complex)->complex)#((A->bool)->
                                    (num->A->bool)#(num->A->bool)->bool))^2^2)->
                                    bool` THEN
    INTRO_TAC "nf haar a0 ab fd" THEN
    SUBGOAL_THEN
     `topological_group
      (general_linear_group
       (adele_ring
        (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2))group)
        (general_linear_topology (adele_ring k) (adele_topology k)) /\
      radon_measure (general_linear_topology (adele_ring k) (adele_topology k))
        (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2) measure_space) /\
      left_invariant_measure
        (general_linear_group
         (adele_ring
          (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2))group) m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (general_linear_topology (adele_ring (k:A ring))
                (adele_topology k))
      = group_carrier (general_linear_group
                       (adele_ring
                        (k:A ring)):(((((A->complex)->complex)#((A->bool)->
                          (num->A->bool)#(num->A->bool)->bool))^2^2))group)`
                          ASSUME_TAC THENL
     [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier
                  (m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                    A->bool)->bool))^2^2) measure_space) = group_carrier
                    (general_linear_group (adele_ring (k:A ring)):(((((A->
                    complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                    bool)->bool))^2^2))group)`
    ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->bool) IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [radon_measure]) THEN
      EXPAND_TAC "B" THEN
      MP_TAC(ISPECL [`k:A ring`; `a:real`; `b:real`]
             BOREL_IN_IDELE_NORM_DET_REAL_INTERVAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `(B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->bool) SUBSET group_carrier (general_linear_group
        (adele_ring (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))group)` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(gam:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->bool) subgroup_of (general_linear_group (adele_ring
        (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))^2^2))group)` ASSUME_TAC THENL
     [EXPAND_TAC "gam" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
      REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `COUNTABLE
                  (gam:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "gam" THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
      ASM_SIMP_TAC[sv_countable_gl2];
      ALL_TAC] THEN
    SUBGOAL_THEN `!g
                  (x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                    A->bool)->bool))^2^2)). g IN gam /\ x IN B ==> group_mul
                    (general_linear_group (adele_ring (k:A ring)):(((((A->
                    complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                    bool)->bool))^2^2))group) g x IN B`
    ASSUME_TAC THENL
     [EXPAND_TAC "gam" THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[SV_GL_MUL; sv_global_mul_det_norm];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group
                     (adele_ring
                      (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->
                        A->bool)#(num->A->bool)->bool))^2^2))group)`; `m:((((A->
                        complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                        bool)->bool))^2^2) measure_space`; `gam:((((A->
                        complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                        bool)->bool))^2^2)->bool`;
                   `B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)->bool`]
                     sv_restrict_left_invariant) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; DISCH_TAC] THEN
    MP_TAC(ISPEC `k:A ring` CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
               `t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2)->bool` (X_CHOOSE_THEN `c:real`
      (X_CHOOSE_THEN `u:real` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (MP_TAC o SPECL [`&1:real`; `&2:real`]))))))) THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `&1:real`; `&2:real`;
                   `t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)->bool`; `a:real`; `b:real`]
           CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
               `t':((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "slab")))) THEN
    ABBREV_TAC
     `U = UNIONS (IMAGE
                  (\x. IMAGE (\h. ring_matrix_mul (adele_ring (k:A ring)) h x)
                            (centre_cut_siegel_set k c u (&1) (&2)))
                        (t':((((A->complex)->complex)#((A->bool)->(num->A->
                          bool)#(num->A->bool)->bool))^2^2)->bool))` THEN
    ABBREV_TAC
      `S =
       (B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2)->bool) INTER U` THEN
    SUBGOAL_THEN
      `(U:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->bool) IN measure_finite m` ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN MATCH_MP_TAC MEASURE_FINITE_UNIONS_FINITE THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC sv_right_translate_haar_finite THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC
        `(t':((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)->bool) SUBSET group_carrier (general_linear_group
          (adele_ring (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2))group)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `(S:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->bool) IN measure_finite (restrict_measure m B)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[INTER_SUBSET] THEN
      MP_TAC(ISPECL
             [`m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
               bool)->bool))^2^2) measure_space`; `U:((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`;
               `B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
               bool)->bool))^2^2)->bool`]
             MEASURE_FINITE_INTER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `phi0 SUBSET
                  (B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                    A->bool)->bool))^2^2)->bool) /\ phi0 IN measure_sets m`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fd" (MP_TAC o CONJUNCT1 o REWRITE_RULE[fundamental_domain]) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `phi0 SUBSET UNIONS
                  {IMAGE (group_mul
                          (general_linear_group
                           (adele_ring
                            (k:A ring)):(((((A->complex)->complex)#((A->bool)->
                              (num->A->bool)#(num->A->bool)->bool))^2^2))group)
                              g) S | g IN gam}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
      X_GEN_TAC
        `h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2)` THEN DISCH_TAC THEN
      SUBGOAL_THEN
        `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) IN B` MP_TAC THENL
       [MATCH_MP_TAC(SET_RULE
                     `!s t (x:B). s SUBSET t /\ x IN s ==> x IN t`) THEN
        EXISTS_TAC
          `phi0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      STRIP_TAC THEN REMOVE_THEN "slab"
        (MP_TAC o SPEC
         `h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_matrix_map (adele_map k) (q:A^2^2) IN gam`
      ASSUME_TAC THENL
       [EXPAND_TAC "gam" THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `q:A^2^2` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`;
                     `h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)`] sv_global_mul_det_norm)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `IMAGE
                  (group_mul (general_linear_group
                              (adele_ring
                               (k:A ring)):(((((A->complex)->complex)#((A->
                                 bool)->(num->A->bool)#(num->A->bool)->
                                 bool))^2^2))group)
                   (group_inv (general_linear_group
                               (adele_ring
                                (k:A ring)):(((((A->complex)->complex)#((A->
                                  bool)->(num->A->bool)#(num->A->bool)->
                                  bool))^2^2))group) (ring_matrix_map
                                  (adele_map k) (q:A^2^2)))) S` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `group_inv
                    (general_linear_group
                     (adele_ring
                      (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->
                        A->bool)#(num->A->bool)->bool))^2^2))group)
                        (ring_matrix_map (adele_map k) (q:A^2^2))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_matrix_mul (adele_ring k)
                    (ring_matrix_map (adele_map k) (q:A^2^2))
                      (h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))^2^2))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SV_GL_MUL] THEN
        SUBGOAL_THEN `ring_matrix_map (adele_map k) (q:A^2^2) IN
                      group_carrier (general_linear_group
                                     (adele_ring
                                      (k:A ring)):(((((A->complex)->complex)#
                                        ((A->bool)->(num->A->bool)#(num->A->
                                        bool)->bool))^2^2))group) /\ (h:((((A->
                                        complex)->complex)#((A->bool)->(num->A->
                                        bool)#(num->A->bool)->bool))^2^2)) IN
                                        group_carrier (general_linear_group
                                        (adele_ring (k:A ring)):(((((A->
                                        complex)->complex)#((A->bool)->(num->A->
                                        bool)#(num->A->bool)->
                                        bool))^2^2))group)`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`(general_linear_group
                           (adele_ring
                            (k:A ring)):(((((A->complex)->complex)#((A->bool)->
                              (num->A->bool)#(num->A->bool)->
                              bool))^2^2))group)`; `gam:((((A->complex)->
                              complex)#((A->bool)->(num->A->bool)#(num->A->
                              bool)->bool))^2^2)->bool`]
                              SUBGROUP_OF_IMP_SUBSET) THEN
          ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
        EXPAND_TAC "S" THEN REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "B" THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group
                     (adele_ring
                      (k:A ring)):(((((A->complex)->complex)#((A->bool)->(num->
                        A->bool)#(num->A->bool)->bool))^2^2))group)`;
                        `gam:((((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2)->bool`;
                        `restrict_measure m (B:((((A->complex)->complex)#((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->
                        bool)`;
                   `phi0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)->bool`; `S:((((A->complex)->
                     complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
                     bool))^2^2)->bool`]
           fundamental_domain_measure_le_translate_cover) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
        `B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2)->bool` THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "S" THEN MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC
          `B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `phi0 INTER
                  (B:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                    A->bool)->bool))^2^2)->bool) = phi0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SET_RULE `(s:B->bool) INTER t = s <=> s SUBSET t`];
      ASM_REWRITE_TAC[]]);;
