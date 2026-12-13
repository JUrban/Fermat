(* ========================================================================= *)
(* Siegel sets for GL_2 of the adeles: windowed and centre-cut Siegel sets   *)
(* and their compactness.                                                    *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - arch_window_sq, arch_height, integral_windowed_siegel_set,              *)
(* centre_cut_siegel_set, covers_mod_centre (the local height is             *)
(* arch_local_height of adelic_height.ml);                                   *)
(* - NUMBER_FIELD_UNIT_LOG_APPROXIMATION: every trace-zero vector on the     *)
(* infinite places is within a bounded distance of the weighted log          *)
(* vector of a unit;                                                         *)
(* - CENTRE_CUT_SIEGEL_SET_HEIGHT_CAP_COMPACT: a centre-cut Siegel set       *)
(* cut by a height cap is compact;                                           *)
(* - INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER: an integral                 *)
(* windowed Siegel set cut by an arch height bound is covered, after an      *)
(* upper triangular q in GL_2(k) and a central unit z, by one compact        *)
(* set.                                                                      *)
(* - CENTRE_CUT_SIEGEL_SET_CENTRAL_SLAB_COVER: finitely many                 *)
(* central slabs (translates of a centre-cut Siegel set by z x, x in t, z in *)
(* a finite set of ideles) cover, after GL2(k) on the left, the elements of  *)
(* GL2(A_k) with idele norm of the determinant in [a,b].                     *)
(* - ADELIC_HEIGHT_GLOBAL_POINTS_MUL_LOWER_BOUND (the height floor HF): a    *)
(* uniform c > 0 such that every GL2(k)-orbit in GL2 of the adeles has a     *)
(* point of adelic height at least c; with its route steps A1-A5.            *)
(* - adelic_principal_level: the g of level one for n                        *)
(* with w g w of level one, w the swap matrix;                               *)
(* OPEN_IN_ADELIC_PRINCIPAL_LEVEL: it is open for n nonzero;                 *)
(* COMPACT_IN_ADELIC_LEVEL_ONE_FINITE_GL: the level one subgroup meets the   *)
(* finite adelic GL2 subgroup in a compact set;                              *)
(* COMPACT_IN_COMPLEX_ROW_ISOMETRY_DET_1: the complex row isometries of      *)
(* determinant 1 form a compact set.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 82 of the 84 theorems of this file are kept.  *)

needs "FLT/automorphic.ml";;
needs "FLT/adele_gltopology.ml";;
needs "ANT/regulator.ml";;
needs "Library/products_lemmas.ml";;

(* |row 1|^2 / |row 2|^2 - height^2, the square of the x-coordinate of *)
(* g in the upper half space. *)

let arch_window_sq = new_definition
 `arch_window_sq (m:complex^2^2) =
        (norm(m$1$1) pow 2 + norm(m$1$2) pow 2) /
        (norm(m$2$1) pow 2 + norm(m$2$2) pow 2) -
        arch_local_height m pow 2`;;

(* arch_height k h, h in GL2 of the infinite adeles.                         *)

let arch_height = new_definition
 `arch_height (k:A ring) (h:((A->complex)->complex)^2^2) =
        product (complex_embeddings k)
                (\s. arch_local_height (lambda i j. (h$i$j) s))`;;

let centre_cut_siegel_set = new_definition
 `centre_cut_siegel_set (k:A ring) (c:real) (u:real) (d1:real) (d2:real) =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
         g IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
         !s. s IN complex_embeddings k
             ==> c <= arch_local_height (lambda i j. FST(g$i$j) s) /\
                 arch_window_sq (lambda i j. FST(g$i$j) s) <= u pow 2 /\
                 d1 <= norm(ring_matrix_det complex_ring
                             ((lambda i j. FST(g$i$j) s):complex^2^2)) /\
                 norm(ring_matrix_det complex_ring
                       ((lambda i j. FST(g$i$j) s):complex^2^2)) <= d2}`;;

(* Every g in GL2(A_k) has q in GL2(k) and an idele z with q g z in d (z     *)
(* acting as a central scalar).                                              *)

let covers_mod_centre = new_definition
 `covers_mod_centre (k:A ring)
    (d:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool) <=>
        !g. g IN group_carrier(general_linear_group(adele_ring k))
            ==> ?(q:A^2^2) z.
                  q IN group_carrier(general_linear_group k) /\
                  ring_unit (adele_ring k) z /\
                  ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                     (ring_matrix_map (adele_map k) q) g)
                   (ring_matrix_scalar (adele_ring k) z) IN d`;;

(* Prerequisite of INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER: the unit log  *)
(* lattice is cocompact in the trace-zero hyperplane; multiplicity n_v as in *)
(* ANT/regulator.ml.                                                         *)

let NUMBER_FIELD_UNIT_LOG_APPROXIMATION =
  let lemma = prove
   (`!(s:A->bool) (x:A->real) (a:A->real) (c:real) (t:real) (l:real)
      (r:real).
        FINITE s /\ t = sum s (\i. x i * c * a i) /\
        l = sum s (\i. floor(x i) * a i) /\
        sum s (\i. abs(c * a i)) <= r
        ==> abs(t - c * l) <= r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB] THEN
    TRANS_TAC REAL_LE_TRANS `sum s (\i:A. abs((c:real) * a i))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_ABS_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `(x:A->real) i * c * a i - c * floor(x i) * a i =
      (x i - floor(x i)) * (c * a i)`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN
    MP_TAC(SPEC `(x:A->real) i` FLOOR) THEN REAL_ARITH_TAC) in
  prove
  (`!(k:A ring).
         number_field k
         ==> ?r. !t:(A->real)->real.
                   sum (infinite_places k) t = &0
                   ==> ?u. ring_unit (ring_of_integers k) u /\
                           !v. v IN infinite_places k
                               ==> abs(t v -
                                       &(CARD {g | g IN complex_embeddings k /\
                                                   (\x. norm(g x)) = v}) *
                                       log(v u)) <= r`,
   X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `?s:A->bool.
        FINITE s /\ (!i. i IN s ==> ring_unit (ring_of_integers k) i) /\
        !y. sum (infinite_places k) y = &0
            ==> ?x. !v. v IN infinite_places k
                        ==> y v =
                            sum s (\i. x i *
                                       &(CARD {g | g IN complex_embeddings k /\
                                                   (\x. norm(g x)) = v}) *
                                       log(v i))`
   (X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span")))) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_FUNDAMENTAL_UNITS) THEN
    REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACES_LOCAL_DEGREES) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\v:A->real. &(CARD {g | g IN complex_embeddings k /\
                               (\x. norm(g x)) = v}):real`;
      `s:A->bool`; `\i:A. i`] NUMBER_FIELD_LOG_UNITS_LATTICE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    ALL_TAC] THEN
   MP_TAC(ISPECL
    [`\v:A->real. sum s (\i:A. abs(&(CARD {g | g IN complex_embeddings k /\
                                               (\x. norm(g x)) = v}) *
                                   log(v i)))`;
     `infinite_places(k:A ring)`] UPPER_BOUND_FINITE_SET_REAL) THEN
   ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN BETA_TAC THEN
   DISCH_THEN(X_CHOOSE_TAC `r:real`) THEN EXISTS_TAC `r:real` THEN
   X_GEN_TAC `t:(A->real)->real` THEN DISCH_TAC THEN
   REMOVE_THEN "span" (MP_TAC o SPEC `t:(A->real)->real`) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:A->real`) THEN
   ABBREV_TAC
    `u = group_sum (unit_group(ring_of_integers k)) s
           (\i:A. group_zpow (unit_group(ring_of_integers k)) i
                    (int_of_real(floor((x:A->real) i))))` THEN
   SUBGOAL_THEN `ring_unit (ring_of_integers k) (u:A)` ASSUME_TAC THENL
    [EXPAND_TAC "u" THEN
     MP_TAC(ISPECL
      [`unit_group(ring_of_integers(k:A ring))`; `s:A->bool`;
       `\i:A. group_zpow (unit_group(ring_of_integers k)) i
                (int_of_real(floor((x:A->real) i)))`] GROUP_SUM) THEN
     SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
     ALL_TAC] THEN
   SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
    [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
     REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
     MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`k:A ring`; `s:A->bool`; `\i:A. i`;
     `\i:A. int_of_real(floor((x:A->real) i))`; `ring_1(k:A ring)`;
     `v:A->real`] NUMBER_FIELD_LOG_UNIT_COMBINATION) THEN
   BETA_TAC THEN ASM_SIMP_TAC[RING_1; RING_POW_ONE; RING_MUL_LID;
                             REAL_OF_INT_OF_REAL; FLOOR] THEN
   ANTS_TAC THENL [EXISTS_TAC `1:num` THEN REWRITE_TAC[LE_REFL]; DISCH_TAC] THEN
   MATCH_MP_TAC(ISPECL [`s:A->bool`; `x:A->real`; `\i:A. log((v:A->real) i)`]
     lemma) THEN
   BETA_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The centre-cut Siegel set cut by a height cap is compact (one compact box *)
(* of entries and inverse entries, infinite box CROSS integral finite        *)
(* adeles).                                                                  *)
(* ------------------------------------------------------------------------- *)

let CENTRE_CUT_SIEGEL_SET_HEIGHT_CAP_COMPACT =
  let real_core = prove
   (`!(n1:real) (n2:real) (x:real) (y:real) (h:real) (e:real) (u:real)
      (d2:real).
       &0 < h /\ &0 < n2 /\ h <= x / n2 /\ x / n2 <= e /\
       n1 / n2 - (x / n2) pow 2 <= u pow 2 /\ x <= d2 /\ y <= n1 + n2
       ==> y <= (u pow 2 + e pow 2 + &1) * d2 / h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:real) * n2 <= x` ASSUME_TAC THENL
     [UNDISCH_TAC `(h:real) <= x / n2` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `((x:real) / n2) pow 2 <= e pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(n1:real) <= (u pow 2 + e pow 2) * n2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(n2:real) <= d2 / h` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((u:real) pow 2 + e pow 2 + &1) * n2` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC) in
  let entry_bound = prove
   (`!(z:complex) (w:complex) (r0:real) (x:real) (d1:real).
       &0 < d1 /\ d1 <= x /\ norm z <= r0 /\ norm w <= r0
       ==> norm z <= r0 * (&1 + inv d1) /\
           inv x * norm w <= r0 * (&1 + inv d1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (r0:real) /\ &0 < (x:real)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `inv x * norm(w:complex) <= inv d1 * r0` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV2; REAL_LE_INV; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv d1 * r0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC) in
  let mat_bound = prove
   (`!(h:real) (u:real) (e:real) (d1:real) (d2:real).
       &0 < h /\ &0 < d1
       ==> ?r. !m:complex^2^2.
                 h <= arch_local_height m /\ arch_local_height m <= e /\
                 arch_window_sq m <= u pow 2 /\
                 d1 <= norm(ring_matrix_det complex_ring m) /\
                 norm(ring_matrix_det complex_ring m) <= d2
                 ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                           ==> norm(m$i$j) <= r /\
                               norm((ring_matrix_inv complex_ring m)$i$j) <= r`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     `sqrt(((u:real) pow 2 + e pow 2 + &1) * d2 / h) * (&1 + inv d1)` THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
    REWRITE_TAC[arch_window_sq; RING_MAT2_COMPONENT; ARCH_LOCAL_HEIGHT_MAT2;
                COMPLEX_RING_MATRIX_DET_MAT2] THEN
    SIMP_TAC[RING_MATRIX_INV_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             COMPLEX_RING_INV; COMPLEX_RING_SUB] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < norm(c:complex) pow 2 + norm(d:complex) pow 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC `norm(c:complex)` REAL_LE_POW_2) THEN
        MP_TAC(SPEC `norm(d:complex)` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_SOS_EQ_0; COMPLEX_NORM_ZERO] THEN STRIP_TAC THEN
        UNDISCH_TAC `d1 <= norm(a * d - b * c:complex)` THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL;
                        COMPLEX_NORM_0] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:complex. norm z pow 2 <=
                  (norm(a:complex) pow 2 + norm(b:complex) pow 2) +
                                 (norm(c:complex) pow 2 + norm(d:complex) pow 2)
                  ==> norm z <= sqrt(((u:real) pow 2 + e pow 2 + &1) * d2 / h)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
      MATCH_MP_TAC real_core THEN
      MAP_EVERY EXISTS_TAC
       [`norm(a:complex) pow 2 + norm(b:complex) pow 2`;
        `norm(c:complex) pow 2 + norm(d:complex) pow 2`;
        `norm(a * d - b * c:complex)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(a:complex) <= sqrt(((u:real) pow 2 + e pow 2 + &1) * d2 / h) /\
      norm(b:complex) <= sqrt(((u:real) pow 2 + e pow 2 + &1) * d2 / h) /\
      norm(c:complex) <= sqrt(((u:real) pow 2 + e pow 2 + &1) * d2 / h) /\
      norm(d:complex) <= sqrt(((u:real) pow 2 + e pow 2 + &1) * d2 / h)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(SPEC `norm(a:complex)` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `norm(b:complex)` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `norm(c:complex)` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `norm(d:complex)` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST1_TAC) o MATCH_MP
     (ARITH_RULE `1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
                  ==> (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
                NORM_NEG] THEN
    MATCH_MP_TAC entry_bound THEN ASM_REWRITE_TAC[]) in
  let box_compact = prove
   (`!(k:A ring) (r:real).
       number_field k
       ==> compact_in
            (general_linear_topology (adele_ring k) (adele_topology k))
            {g:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
             g IN group_carrier(general_linear_group(adele_ring k)) /\
             !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
                   ==> g$i$j IN
                       {z | z IN ring_carrier(infinite_adele_ring k) /\
                            !s. s IN complex_embeddings k ==> norm(z s) <= r}
                       CROSS integral_finite_adeles(ring_of_integers k) /\
                       (ring_matrix_inv (adele_ring k) g)$i$j IN
                       {z | z IN ring_carrier(infinite_adele_ring k) /\
                            !s. s IN complex_embeddings k ==> norm(z s) <= r}
                       CROSS integral_finite_adeles(ring_of_integers k)}`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING;
                 HAUSDORFF_SPACE_ADELE_TOPOLOGY] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN REPEAT DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
    MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]) in
  let eval_inv = prove
   (`!(k:A ring) (s:A->complex)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) i j.
       s IN complex_embeddings k /\
       g IN group_carrier(general_linear_group(adele_ring k)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> FST((ring_matrix_inv (adele_ring k) g)$i$j) s =
           (ring_matrix_inv complex_ring
             ((lambda i j. FST(g$i$j) s):complex^2^2))$i$j`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. FST((g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
                      (s:A->complex)):complex^2^2) =
      ring_matrix_map (\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST x s) g`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `complex_ring`;
      `\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       FST x (s:A->complex)`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     RING_MATRIX_MAP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]) in
  let in_cross = IN_CROSS_FST_SND in
  let entries_carrier = prove
   (`!(k:A ring)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) i j.
       g IN group_carrier(general_linear_group(adele_ring k)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> FST(g$i$j) IN ring_carrier(infinite_adele_ring k) /\
           FST((ring_matrix_inv (adele_ring k) g)$i$j) IN
           ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> FST(h$i$j) IN ring_carrier(infinite_adele_ring (k:A ring))`
    MP_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                  DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[adele_ring; PROD_RING; in_cross] THEN SIMP_TAC[];
      ASM_MESON_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_INV]]) in
  let closed_le = prove
   (`!(tp:B topology) (f:B->real) (g:B->real).
       continuous_map (tp,euclideanreal) f /\
       continuous_map (tp,euclideanreal) g
       ==> closed_in tp {x | x IN topspace tp /\ f x <= g x}`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE) in
  let closed_forall = prove
   (`!(tp:B topology) (t:C->bool) (P:C->B->bool).
       (!i. i IN t ==> closed_in tp {x | x IN topspace tp /\ P i x})
       ==> closed_in tp {x | x IN topspace tp /\ !i. i IN t ==> P i x}`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC CLOSED_IN_FORALL_IN) in
  let closed_conj = prove
   (`!(tp:B topology) (P:B->bool) (Q:B->bool).
       closed_in tp {x | x IN topspace tp /\ P x} /\
       closed_in tp {x | x IN topspace tp /\ Q x}
       ==> closed_in tp {x | x IN topspace tp /\ P x /\ Q x}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace tp /\ (P:B->bool) x /\ Q x} =
      {x | x IN topspace tp /\ P x} INTER {x | x IN topspace tp /\ Q x}`
    SUBST1_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[CLOSED_IN_INTER]]) in
  let den_nz = prove
   (`!a b c d:complex.
         ~(a * d - b * c = Cx(&0)) ==> ~(norm c pow 2 + norm d pow 2 = &0)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[REAL_SOS_EQ_0; COMPLEX_NORM_ZERO; DE_MORGAN_THM] THEN
    ASM_CASES_TAC `c = Cx(&0)` THEN ASM_CASES_TAC `d = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]) in
  let arch_cont = prove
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
      MATCH_ACCEPT_TAC den_nz;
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
  prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real) (e:real).
          number_field k /\ &0 < c /\ &0 < d1
          ==> compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               (centre_cut_siegel_set k c u d1 d2 INTER
                {g:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
                 !s. s IN complex_embeddings k
                     ==> arch_local_height (lambda i j. FST(g$i$j) s) <= e})`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:real`; `u:real`; `e:real`; `d1:real`; `d2:real`]
      mat_bound) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:real`) THEN
    SUBGOAL_THEN
     `!g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        (!s. s IN complex_embeddings k
             ==> c <= arch_local_height (lambda i j. FST(g$i$j) s) /\
                 arch_window_sq (lambda i j. FST(g$i$j) s) <= u pow 2 /\
                 d1 <= norm(ring_matrix_det complex_ring
                             ((lambda i j. FST(g$i$j) s):complex^2^2)) /\
                 norm(ring_matrix_det complex_ring
                       ((lambda i j. FST(g$i$j) s):complex^2^2)) <= d2) /\
        (!s. s IN complex_embeddings k
             ==> arch_local_height (lambda i j. FST(g$i$j) s) <= e)
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> (!s. s IN complex_embeddings k
                           ==> norm(FST(g$i$j) s) <= r) /\
                      (!s. s IN complex_embeddings k
                           ==> norm(FST((ring_matrix_inv (adele_ring k) g)$i$j)
                                     s) <= r)`
    ASSUME_TAC THENL
     [X_GEN_TAC
       `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
      (X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `(lambda i j. FST((g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
                      (s:A->complex)):complex^2^2`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; eval_inv]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `centre_cut_siegel_set k c u d1 d2 INTER
      {g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
       !s. s IN complex_embeddings k
           ==> arch_local_height (lambda i j. FST(g$i$j) s) <= e} =
      {g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
       g IN topspace(general_linear_topology (adele_ring k)
                                              (adele_topology k)) /\
       !s. s IN complex_embeddings k
           ==> c <= arch_local_height (lambda i j. FST(g$i$j) s) /\
               arch_local_height (lambda i j. FST(g$i$j) s) <= e /\
               arch_window_sq (lambda i j. FST(g$i$j) s) <= u pow 2 /\
               d1 <= norm(ring_matrix_det complex_ring
                           ((lambda i j. FST(g$i$j) s):complex^2^2)) /\
               norm(ring_matrix_det complex_ring
                     ((lambda i j. FST(g$i$j) s):complex^2^2)) <= d2} INTER
      {g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
       g IN group_carrier(general_linear_group(adele_ring k)) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> g$i$j IN
                 {z | z IN ring_carrier(infinite_adele_ring k) /\
                      !s. s IN complex_embeddings k ==> norm(z s) <= r}
                 CROSS integral_finite_adeles(ring_of_integers k) /\
                 (ring_matrix_inv (adele_ring k) g)$i$j IN
                 {z | z IN ring_carrier(infinite_adele_ring k) /\
                      !s. s IN complex_embeddings k ==> norm(z s) <= r}
                 CROSS integral_finite_adeles(ring_of_integers k)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC
       `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      ASM_SIMP_TAC[centre_cut_siegel_set; ADELIC_LEVEL_ZERO_CARRIER_ENTRIES;
                   IN_ELIM_THM] THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  DIMINDEX_2; in_cross] THEN
      ASM_CASES_TAC
       `(g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[entries_carrier] THEN
      EQ_TAC THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC
         `g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[box_compact]] THEN
    MATCH_MP_TAC closed_forall THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] arch_cont) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC closed_conj THEN CONJ_TAC) THEN
    MATCH_MP_TAC closed_le THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* An integral windowed Siegel set cut by an arch height bound t is covered, *)
(* after an upper triangular q in GL2(k) on the left and a central unit z on *)
(* the right, by ONE compact w (a centre-cut Siegel set cut by a height      *)
(* cap).                                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Four locals of INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER lifted to the   *)
(* top level; that theorem binds them by the aliases t3_balance, t3_laws and *)
(* t3_qfin.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* NUMBER_FIELD_UNIT_LOG_BALANCE: the unit log balance of                    *)
(* INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER.                               *)
let NUMBER_FIELD_UNIT_LOG_BALANCE =
  let t3_arith0 = prove
   (`!(n:real) (l:real). ~(n = &0) ==> n * (l / n) - l = &0`,
    CONV_TAC REAL_FIELD) in
  let t3_arith1 = prove
   (`!(m:real) (l:real) (a:real) (b:real) (r:real).
          &1 <= m ==> abs(m * (l - a) - m * b) <= r ==> abs(l - (b + a)) <= r`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `(m:real) * (l - a) - m * b = m * (l - (b + a))`;
                REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= (m:real) ==> abs m = m`] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(m:real) * abs(l - (b + a))` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]) in
  prove
   (`!k:A ring.
       number_field k
       ==> ?r. !h:(A->complex)->real.
             (!s. s IN complex_embeddings k ==> &0 < h s) /\
             (!s. s IN complex_embeddings k
                  ==> h(RESTRICTION (ring_carrier k) (cnj o s)) = h s)
             ==> ?u. ring_unit (ring_of_integers k) u /\
                     !s. s IN complex_embeddings k
                         ==> abs(log(product (complex_embeddings k) h) /
                                 &(CARD(complex_embeddings k)) -
                                 log(norm(s u) * h s)) <= r`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP NUMBER_FIELD_UNIT_LOG_APPROXIMATION
      (ASSUME `number_field(k:A ring)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (LABEL_TAC "unit")) THEN
    EXISTS_TAC `r:real` THEN X_GEN_TAC `h:(A->complex)->real` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(complex_embeddings (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN complex_embeddings (k:A ring)
          ==> (h:(A->complex)->real)
               (@g. g IN complex_embeddings k /\
                    (\x. norm(g x)) = (\x. norm((s:A->complex) x))) = h s`
    (LABEL_TAC "fib") THENL
     [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      ABBREV_TAC `g0 = @g. g IN complex_embeddings (k:A ring) /\
                    (\x. norm(g x)) = (\x. norm((s:A->complex) x))` THEN
      SUBGOAL_THEN `(g0:A->complex) IN complex_embeddings (k:A ring) /\
                    (\x. norm(g0 x)) = (\x. norm((s:A->complex) x))`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "g0" THEN CONV_TAC SELECT_CONV THEN
        EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `g0:A->complex`]
        COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "unit" (MP_TAC o SPEC
     `\v:A->real. &(CARD {g | g IN complex_embeddings (k:A ring) /\
                              (\x. norm(g x)) = v}) *
                  (log(product (complex_embeddings k) (h:(A->complex)->real)) /
                   &(CARD(complex_embeddings k)) -
                   log(h(@g. g IN complex_embeddings k /\
                             (\x. norm(g x)) = v)))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
        `\v:A->real.
           log(product (complex_embeddings (k:A ring))
                       (h:(A->complex)->real)) /
           &(CARD(complex_embeddings k)) -
           log(h(@g. g IN complex_embeddings k /\ (\x. norm(g x)) = v))`]
        INFINITE_PLACES_SUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      TRANS_TAC EQ_TRANS
       `sum (complex_embeddings (k:A ring))
            (\g. log(product (complex_embeddings k) (h:(A->complex)->real)) /
                 &(CARD(complex_embeddings k)) - log(h g))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
        REMOVE_THEN "fib" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(g:A->complex) IN complex_embeddings k`)]);
        ALL_TAC] THEN
      ASM_SIMP_TAC[SUM_SUB; SUM_CONST; GSYM LOG_PRODUCT] THEN
      MATCH_MP_TAC t3_arith0 THEN
      ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (ring_of_integers k) (u:A)` THEN
      REWRITE_TAC[ring_unit; RING_OF_INTEGERS] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      MP_TAC(MATCH_MP NUMBER_FIELD_IMP_FIELD
        (ASSUME `number_field(k:A ring)`)) THEN
      REWRITE_TAC[field; SUBSET] THEN MESON_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((s:A->complex) x)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "fib" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(s:A->complex) IN complex_embeddings k`)]) THEN
    SUBGOAL_THEN `&0 < norm((s:A->complex) u) /\ &0 < (h:(A->complex)->real) s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_POS; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL] THEN MATCH_MP_TAC t3_arith1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[]);;

(* ARCH_WINDOW_SQ_MAT2_X_COORD: the window square of a 2x2 complex matrix by *)
(* its x-coordinate.                                                         *)
let ARCH_WINDOW_SQ_MAT2_X_COORD =
  let t3_lagrange = prove
   (`!a b c d:complex.
          (norm a pow 2 + norm b pow 2) * (norm c pow 2 + norm d pow 2) =
          norm(a * cnj c + b * cnj d) pow 2 + norm(a * d - b * c) pow 2`,
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW; COMPLEX_NORM_POW_2;
                CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_CNJ] THEN
    CONV_TAC COMPLEX_RING) in
  let t3_arith2 = prove
   (`!(x1:real) (x2:real) (x3:real) (x4:real).
          &0 < x4 /\ x1 * x4 = x3 pow 2 + x2 pow 2
          ==> x1 / x4 - (x2 / x4) pow 2 = (x3 / x4) pow 2`,
    CONV_TAC REAL_FIELD) in
  let t3_den_pos = COMPLEX_NORM_SUMSQ_POS in
  prove
   (`!a b c d:complex.
          ~(c = Cx(&0) /\ d = Cx(&0))
          ==> arch_window_sq (ring_mat2 a b c d) =
              norm((a * cnj c + b * cnj d) /
                   Cx(norm c pow 2 + norm d pow 2)) pow 2`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP t3_den_pos) THEN
    REWRITE_TAC[arch_window_sq; arch_local_height; RING_MAT2_COMPONENT;
                COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_NORM_DIV;
                COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
    MATCH_MP_TAC t3_arith2 THEN ASM_REWRITE_TAC[t3_lagrange]);;

(* ARCH_LOCAL_HEIGHT_WINDOW_UPPER_MOVE: the local height and window square   *)
(* laws under an upper triangular move.                                      *)
let ARCH_LOCAL_HEIGHT_WINDOW_UPPER_MOVE =
  let t3_arith3 = prove
   (`!(x1:real) (x2:real) (x3:real) (x4:real).
          &0 < x1 /\ &0 < x4 ==> ((x1 * x2) * x3) / (x1 * x4) = x2 * (x3 / x4)`,
    CONV_TAC REAL_FIELD) in
  let t3_den_pos = COMPLEX_NORM_SUMSQ_POS in
  let t3_window = ARCH_WINDOW_SQ_MAT2_X_COORD in
  prove
   (`!a b c d e f z:complex.
       ~(z = Cx(&0)) /\ ~(c = Cx(&0) /\ d = Cx(&0))
       ==> arch_local_height
             (ring_mat2 (z * (e * a + f * c)) (z * (e * b + f * d))
                        (z * c) (z * d)) =
           norm e * arch_local_height (ring_mat2 a b c d) /\
           arch_window_sq
             (ring_mat2 (z * (e * a + f * c)) (z * (e * b + f * d))
                        (z * c) (z * d)) =
           norm(e * ((a * cnj c + b * cnj d) /
                     Cx(norm c pow 2 + norm d pow 2)) + f) pow 2 /\
           norm(ring_matrix_det complex_ring
                 (ring_mat2 (z * (e * a + f * c)) (z * (e * b + f * d))
                            (z * c) (z * d))) =
           norm z pow 2 * norm e *
           norm(ring_matrix_det complex_ring (ring_mat2 a b c d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP t3_den_pos) THEN
    SUBGOAL_THEN `&0 < norm(z:complex) pow 2` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_POW_2; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det complex_ring
       (ring_mat2 (z * (e * a + f * c)) (z * (e * b + f * d))
                  (z * c) (z * d)) =
      (z pow 2 * e) * ring_matrix_det complex_ring (ring_mat2 a b c d)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(z * (c:complex)) pow 2 + norm(z * (d:complex)) pow 2 =
      norm(z:complex) pow 2 * (norm c pow 2 + norm d pow 2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[arch_local_height] THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      MATCH_MP_TAC t3_arith3 THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(z * (c:complex) = Cx(&0) /\ z * (d:complex) = Cx(&0))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_ENTIRE]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP t3_window th]) THEN
      ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `~(c * cnj c + d * cnj (d:complex) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_NORM_POW_2; GSYM CX_POW; GSYM CX_ADD;
                    CX_INJ] THEN
        ASM_SIMP_TAC[REAL_LT_IMP_NZ];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(cnj z = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CNJ_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[CX_ADD; CX_MUL; CX_POW; COMPLEX_NORM_POW_2; CNJ_ADD;
                  CNJ_MUL] THEN
      CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      REWRITE_TAC[REAL_MUL_ASSOC]]);;

(* UPPER_UNIPOTENT_UNIT_ADELIC_LEVEL_ZERO: the upper triangular move q(e,b)  *)
(* of a unit e and an integer b of k is in GL2(k) with adelic image of level *)
(* zero.                                                                     *)
let UPPER_UNIPOTENT_UNIT_ADELIC_LEVEL_ZERO =
  let t3_forall22 = FORALL_1_2_2 in
  let t3_int = prove
   (`!(k:A ring) a.
       number_field k /\ a IN ring_carrier(ring_of_integers k)
       ==> SND(adele_map k a) IN integral_finite_adeles(ring_of_integers k)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[adele_map] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; IMAGE_I]) in
  prove
   (`!(k:A ring) e b.
       number_field k /\ ring_unit (ring_of_integers k) e /\
       b IN ring_carrier(ring_of_integers k)
       ==> ring_mat2 e b (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k) /\
           ring_matrix_map (adele_map k) (ring_mat2 e b (ring_0 k) (ring_1 k))
           IN adelic_level_zero k (ring_carrier(ring_of_integers k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!a:A. a IN ring_carrier(ring_of_integers k) ==> a IN ring_carrier k) /\
      (!u v:A. u IN ring_carrier(ring_of_integers k) /\
               v IN ring_carrier(ring_of_integers k)
               ==> ring_mul k u v IN ring_carrier(ring_of_integers k)) /\
      (!a:A. a IN ring_carrier(ring_of_integers k)
             ==> ring_neg k a IN ring_carrier(ring_of_integers k)) /\
      ring_0 k IN ring_carrier(ring_of_integers k) /\
      ring_1 k IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` RING_MUL) THEN
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` RING_NEG) THEN
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` RING_0) THEN
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` RING_1) THEN
      REWRITE_TAC[RING_OF_INTEGERS; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A) IN ring_carrier(ring_of_integers k) /\
      ring_inv k e IN ring_carrier(ring_of_integers k) /\
      ring_mul k e (ring_inv k e) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (ring_of_integers k) (e:A)` THEN
      REWRITE_TAC[ring_unit; RING_OF_INTEGERS] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `ring_inv k (e:A) = v` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 e b (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group(k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_RZERO;
                   RING_SUB_RZERO] THEN
      REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ADELIC_LEVEL_ZERO_CARRIER_ENTRIES; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(INST_TYPE [`:2`,`:N`]
       (MATCH_MP GROUP_MONOMORPHISM_ADELE_MATRIX_MAP
         (ASSUME `number_field(k:A ring)`))) THEN
      REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_inv (adele_ring k)
       (ring_matrix_map (adele_map k) (ring_mat2 e b (ring_0 k) (ring_1 k))) =
      ring_matrix_map (adele_map k)
       (ring_matrix_inv k (ring_mat2 (e:A) b (ring_0 k) (ring_1 k)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; t3_forall22; RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC t3_int THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If finitely many right translates of a centre-cut Siegel set cover        *)
(* GL2(A_k) modulo the centre, then every g with idele norm of det g in      *)
(* [a,b] lies, after a q in GL2(k) on the left, in the translate by z x of   *)
(* the set, with x in t and z in a finite set n of ideles (central scalars). *)
(* First the lemmas L1-L7 of its proof, with their helpers.                  *)
(* ------------------------------------------------------------------------- *)

(* The determinant of an adelic matrix at a complex place s is the complex   *)
(* determinant of its entries at s.                                          *)
let RING_MATRIX_DET_ADELE_EVAL = prove
 (`!(k:A ring)
    (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
     ring_matrix (adele_ring k) x /\ s IN complex_embeddings k
     ==> ring_matrix_det complex_ring
          ((lambda i j. FST(x$i$j) s):complex^2^2) =
         FST(ring_matrix_det (adele_ring k) x) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`; `complex_ring`;
    `\y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       FST y (s:A->complex)`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADELE_FST_EVAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_matrix_map]);;

(* The determinant of an element of finite_level_zero is a unit of the       *)
(* integral finite adeles.                                                   *)
let FINITE_LEVEL_ZERO_DET_INTEGRAL_UNIT = prove
 (`!(r:A ring) (n:A->bool) g.
     g IN finite_level_zero r n
     ==> ring_unit (subring_generated (finite_adele_ring r)
                     (integral_finite_adeles r))
                   (ring_matrix_det (finite_adele_ring r) g)`,
  REWRITE_TAC[finite_level_zero; IN_ELIM_THM; GENERAL_LINEAR_GROUP;
              finite_level_zero_matrix] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_DET_INV] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_DET_IN_SUBRING THEN
  ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; DIMINDEX_2]);;

(* A nonzero complex scalar w keeps the local height and the window square   *)
(* of a 2 x 2 matrix and multiplies the norm of its determinant by norm w    *)
(* pow 2.                                                                    *)
let ARCH_HEIGHTS_MAT2_COMPLEX_SCALAR =
  let t4_div_cancel = prove
   (`!(x:real) (y:real) (z:real). &0 < x ==> (x * y) / (x * z) = y / z`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `((a:real) * b) * (c * d) = (a * c) * (b * d)`] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID]) in
  prove
   (`!(w:complex) (a:complex) (b:complex) (c:complex) (d:complex).
       ~(w = Cx(&0))
       ==> arch_local_height (ring_mat2 (w * a) (w * b) (w * c) (w * d)) =
           arch_local_height (ring_mat2 a b c d) /\
           arch_window_sq (ring_mat2 (w * a) (w * b) (w * c) (w * d)) =
           arch_window_sq (ring_mat2 a b c d) /\
           norm(ring_matrix_det complex_ring
                 (ring_mat2 (w * a) (w * b) (w * c) (w * d))) =
           norm w pow 2 *
           norm(ring_matrix_det complex_ring (ring_mat2 a b c d))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < norm(w:complex) pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(w * a) * (w * d) - (w * b) * (w * c) =
      (w:complex) pow 2 * (a * d - b * c)`
    ASSUME_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ARCH_LOCAL_HEIGHT_MAT2] THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_MUL] THEN
      REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN ASM_SIMP_TAC[t4_div_cancel];
      DISCH_TAC THEN ASM_REWRITE_TAC[arch_window_sq; RING_MAT2_COMPONENT] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB] THEN
      ASM_SIMP_TAC[t4_div_cancel];
      ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_NORM_MUL;
                      COMPLEX_NORM_POW]]);;

(* The infinite part of a product of adeles at a complex place s is the      *)
(* product of the values at s.                                               *)
let ADELE_RING_FST_MUL_EVAL = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) y s.
     x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k) /\
     s IN complex_embeddings k
     ==> FST(ring_mul (adele_ring k) x y) s = FST x s * FST y s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
    RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The scalar matrix of a unit of the integral finite adeles lies in         *)
(* finite_level_zero r n.                                                    *)
let RING_MATRIX_SCALAR_IN_FINITE_LEVEL_ZERO =
  (* Twin of t3_scalar_mat2, a local of *)
  (* INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER above. *)
  let t4_scalar_mat2 = prove
   (`!r (c:A). (ring_matrix_scalar r c):A^2^2 =
               ring_mat2 c (ring_0 r) (ring_0 r) c`,
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ring_matrix_scalar;
             ring_mat2; ARITH]) in
  prove
   (`!(r:A ring) (n:A->bool)
      (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       ring_unit (subring_generated (finite_adele_ring r)
                   (integral_finite_adeles r)) u
       ==> ring_matrix_scalar (finite_adele_ring r) u IN finite_level_zero r n`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_0(finite_adele_ring r) IN finite_adele_ideal_ball (r:A ring) n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `n:A->bool`] FINITE_LEVEL_ZERO_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[finite_level_zero; IN_ELIM_THM; RING_MATRIX_1_MAT2;
                  ADELICGL2_LEVEL_MAT2] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `u IN ring_carrier(finite_adele_ring(r:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring r) u u IN
      ring_carrier(finite_adele_ring(r:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (finite_adele_ring r) (ring_mul (finite_adele_ring r) u u) IN
      ring_carrier(finite_adele_ring(r:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    REWRITE_TAC[finite_level_zero; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[t4_scalar_mat2] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_NEG_0] THEN
    REWRITE_TAC[ADELICGL2_LEVEL_MAT2] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_INV_MUL]);;

(* The scalar matrix of an idele whose finite part is an integral unit lies  *)
(* in adelic_level_zero k n.                                                 *)
let RING_MATRIX_SCALAR_IN_ADELIC_LEVEL_ZERO =
  (* Twin of t3_scalar_mat2, a local of *)
  (* INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER above. *)
  let t4_scalar_mat2 = prove
   (`!r (c:A). (ring_matrix_scalar r c):A^2^2 =
               ring_mat2 c (ring_0 r) (ring_0 r) c`,
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ring_matrix_scalar;
             ring_mat2; ARITH]) in
  prove
   (`!(k:A ring) (n:A->bool)
      (z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
       ring_unit (adele_ring k) z /\
       ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
                   (integral_finite_adeles (ring_of_integers k))) (SND z)
       ==> ring_matrix_scalar (adele_ring k) z IN adelic_level_zero k n`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_level_zero; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[t4_scalar_mat2; MATRIX_LAMBDA_SND_RING_MAT2] THEN
    SUBGOAL_THEN
     `SND(ring_0(adele_ring(k:A ring))) =
      ring_0(finite_adele_ring(ring_of_integers k))`
    SUBST1_TAC THENL [REWRITE_TAC[adele_ring; PROD_RING]; ALL_TAC] THEN
    REWRITE_TAC[GSYM t4_scalar_mat2] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_IN_FINITE_LEVEL_ZERO]);;

(* An adele made of a nonvanishing real function of the norms at the complex *)
(* places and a finite unit is a unit.                                       *)
let RING_UNIT_ADELE_NORM_FUNCTION = prove
 (`!(k:A ring) (y:(A->complex)->complex) (f:real->real)
    (v:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
     y IN ring_carrier(infinite_adele_ring k) /\
     (!s. s IN complex_embeddings k ==> ~(f(norm(y s)) = &0)) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) v
     ==> ring_unit (adele_ring k)
          (RESTRICTION (complex_embeddings k) (\s. Cx(f(norm(y s)))),v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_INFINITE_ADELE_RING;
              INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `sg:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX; COMPLEX_NORM_CNJ;
               CX_INJ]);;

(* The idele with a positive real t at every complex place and 1 at the      *)
(* finite places is a unit of idele norm t pow CARD(complex_embeddings k).   *)
let IDELE_NORM_INFINITE_SCALAR = prove
 (`!(k:A ring) (t:real).
     number_field k /\ &0 < t
     ==> ring_unit (adele_ring k)
          (RESTRICTION (complex_embeddings k) (\s. Cx t),
           ring_1 (finite_adele_ring (ring_of_integers k))) /\
         idele_norm k
          (RESTRICTION (complex_embeddings k) (\s. Cx t),
           ring_1 (finite_adele_ring (ring_of_integers k))) =
         t pow CARD(complex_embeddings k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `ring_1(infinite_adele_ring k):(A->complex)->complex`;
                   `\v:real. (t:real)`;
                   `ring_1(finite_adele_ring(ring_of_integers k)):
                    (A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       RING_UNIT_ADELE_NORM_FUNCTION) THEN
    ASM_SIMP_TAC[RING_1; RING_UNIT_1; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers (k:A ring))))
              (ring_1(finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `subring_generated (finite_adele_ring(ring_of_integers k))
                   (integral_finite_adeles(ring_of_integers (k:A ring)))`
      RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[idele_norm; infinite_idele_norm; REAL_MUL_RID;
               FINITE_IDELE_NORM_INTEGRAL_UNITS; DEDEKIND_RING_OF_INTEGERS] THEN
  TRANS_TAC EQ_TRANS `product (complex_embeddings (k:A ring)) (\g. t)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS]]);;

(* L7. An element of a centre-cut Siegel set has a determinant of positive   *)
(* norm at every complex place.                                              *)
let CENTRE_CUT_SIEGEL_SET_DET_NORM_POS = prove
 (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real) h s.
     number_field k /\ h IN centre_cut_siegel_set k c u d1 d2 /\
     s IN complex_embeddings k
     ==> &0 < norm(ring_matrix_det complex_ring
                    ((lambda i j. FST(h$i$j) s):complex^2^2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
      ADELIC_LEVEL_ZERO_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `(h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      centre_cut_siegel_set k c u d1 d2` THEN
    SIMP_TAC[centre_cut_siegel_set; IN_ELIM_THM];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `s:A->complex`] RING_MATRIX_DET_ADELE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_NZ] THEN
  MATCH_MP_TAC IDELE_FST_COMPONENT_NONZERO THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The principal level of n (the g of level one for n with w g w also of     *)
(* level one, w the swap matrix [0 1; 1 0]) is open in GL2(A_k) for n        *)
(* nonzero; the level one subgroup meets the finite adelic GL2 subgroup in a *)
(* compact set; the complex 2 x 2 row isometries of determinant 1 form a     *)
(* compact set.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The g in adelic_level_one k n with w g w in adelic_level_one k n, w the   *)
(* swap matrix [0 1; 1 0].                                                   *)

let adelic_principal_level = new_definition
 `adelic_principal_level (k:A ring) (n:A->bool) =
        {g | g IN adelic_level_one k n /\
             ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                ((lambda i j. if i = j then ring_0 (adele_ring k)
                              else ring_1 (adele_ring k)):
                 (((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) g)
              (lambda i j. if i = j then ring_0 (adele_ring k)
                           else ring_1 (adele_ring k))
             IN adelic_level_one k n}`;;

(* For a nonzero ideal n the principal level of n is open in GL2(A_k).       *)
let OPEN_IN_ADELIC_PRINCIPAL_LEVEL = prove
 (`!k:A ring n.
        number_field k /\ ring_ideal (ring_of_integers k) n /\
        ~(n = {ring_0 (ring_of_integers k)})
        ==> open_in (general_linear_topology (adele_ring k) (adele_topology k))
                    (adelic_principal_level k n)`,
  let lem_lvl = prove
   (`!(k:A ring) (n:A->bool)
      (m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       m IN adelic_level_one k n <=>
       m IN group_carrier(general_linear_group(adele_ring k)) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> m$i$j IN
                 ring_carrier(infinite_adele_ring k) CROSS
                 {y | y IN integral_finite_adeles(ring_of_integers k) /\
                      (i = 2 /\ j = 1
                       ==> y IN finite_adele_ideal_ball (ring_of_integers k) n)
                           /\
                      (i = 2 /\ j = 2
                       ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                            (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                           finite_adele_ideal_ball (ring_of_integers k) n)} /\
                 (ring_matrix_inv (adele_ring k) m)$i$j IN
                 ring_carrier(infinite_adele_ring k) CROSS
                 {y | y IN integral_finite_adeles(ring_of_integers k) /\
                      (i = 2 /\ j = 1
                       ==> y IN finite_adele_ideal_ball (ring_of_integers k) n)
                           /\
                      (i = 2 /\ j = 2
                       ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                            (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                           finite_adele_ideal_ball (ring_of_integers k) n)}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_level_one; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ring_matrix_map] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST((m:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j) IN
                ring_carrier(infinite_adele_ring(k:A ring)) /\
                FST((ring_matrix_inv (adele_ring k) m)$i$j) IN
                ring_carrier(infinite_adele_ring k)`
    MP_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP GROUP_INV th) THEN MP_TAC th) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]
          THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS_FST_SND] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_inv (finite_adele_ring(ring_of_integers(k:A ring)))
       (ring_matrix_map SND (m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
      ring_matrix_map SND (ring_matrix_inv (adele_ring k) m)`
    ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    ASM_SIMP_TAC[finite_level_one; IN_ELIM_THM; ADELICGL2_SND_GL;
                 finite_level_one_matrix; finite_level_zero_matrix] THEN
    ASM_SIMP_TAC[FORALL_1_2_2; DIMINDEX_2; RING_MATRIX_MAP_COMPONENT; ARITH;
                 IN_CROSS_FST_SND; IN_ELIM_THM] THEN
    CONV_TAC TAUT) in
  let lem_ball_open = prove
   (`!(r:A ring) n.
       dedekind_domain r /\ ring_ideal r n /\ ~(n = {ring_0 r})
       ==> open_in (finite_adele_topology r) (finite_adele_ideal_ball r n)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_TOPOLOGY] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `\P:A->bool. IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                        (ideal_generated (adic_completion_ring r P)
                          (IMAGE (adic_completion_ring_map r P) n))` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC OPEN_IN_ADIC_COMPLETION_FIELD_IDEAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
                       (n:A->bool) SUBSET P}` THEN
      ASM_SIMP_TAC[DEDEKIND_IDEAL_FACTORIZATION] THEN
      GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN ASM_CASES_TAC `(n:A->bool) SUBSET P` THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `n:A->bool`]
        DEDEKIND_ADIC_COMPLETION_COPRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `x IN finite_adele_ideal_ball (r:A ring) (n:A->bool)` THEN
      REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
      SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; finite_adele_ideal_ball; IN_ELIM_THM;
                  IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1)
          THEN
      ASM_REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]
          THEN
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `n:A->bool`; `q:A->bool`]
        ADELICGL2_BALL_COMPONENTS) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) in
  let lem_transl_open = prove
   (`!(r:A ring) (n:A->bool).
       dedekind_domain r /\ ring_ideal r n /\ ~(n = {ring_0 r})
       ==> open_in (finite_adele_topology r)
            {y | y IN integral_finite_adeles r /\
                 ring_sub (finite_adele_ring r) y (ring_1 (finite_adele_ring r))
                     IN
                 finite_adele_ideal_ball r n}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | y IN integral_finite_adeles (r:A ring) /\
           ring_sub (finite_adele_ring r) y (ring_1 (finite_adele_ring r)) IN
           finite_adele_ideal_ball r (n:A->bool)} =
      integral_finite_adeles r INTER
      {y | y IN topspace (finite_adele_topology r) /\
           ring_sub (finite_adele_ring r) y (ring_1 (finite_adele_ring r)) IN
           finite_adele_ideal_ball r n}`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `r:A ring` OPEN_IN_INTEGRAL_FINITE_ADELES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_INTER THEN
    ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
    ASM_SIMP_TAC[lem_ball_open] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
    MP_TAC(MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING
      (ASSUME `dedekind_domain (r:A ring)`)) THEN
    SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    SIMP_TAC[topological_ring; RING_1]) in
  let lem_V_open = prove
   (`!(r:A ring) (n:A->bool) (i:num) (j:num).
       dedekind_domain r /\ ring_ideal r n /\ ~(n = {ring_0 r})
       ==> open_in (finite_adele_topology r)
            {y | y IN integral_finite_adeles r /\
                 (i = 2 /\ j = 1 ==> y IN finite_adele_ideal_ball r n) /\
                 (i = 2 /\ j = 2
                  ==> ring_sub (finite_adele_ring r) y
                       (ring_1 (finite_adele_ring r)) IN
                      finite_adele_ideal_ball r n)}`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(i:num) = 2 /\ (j:num) = 1` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REWRITE_TAC[SET_RULE `!s t:B->bool. {y | y IN s /\ y IN t} = s INTER t`]
          THEN
      MATCH_MP_TAC OPEN_IN_INTER THEN
      ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES; lem_ball_open];
      ALL_TAC] THEN
    ASM_CASES_TAC `(i:num) = 2 /\ (j:num) = 2` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[lem_transl_open];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SET_RULE `!s:B->bool. {y | y IN s} = s`] THEN
    ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES]) in
  let lem_W_open = prove
   (`!(k:A ring) (n:A->bool) (i:num) (j:num).
       number_field k /\ ring_ideal (ring_of_integers k) n /\
       ~(n = {ring_0 (ring_of_integers k)})
       ==> open_in (adele_topology k)
            (ring_carrier (infinite_adele_ring k) CROSS
             {y | y IN integral_finite_adeles(ring_of_integers k) /\
                  (i = 2 /\ j = 1
                   ==> y IN finite_adele_ideal_ball (ring_of_integers k) n) /\
                  (i = 2 /\ j = 2
                   ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                        (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                       finite_adele_ideal_ball (ring_of_integers k) n)})`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[adele_topology; OPEN_IN_CROSS] THEN
    REPEAT DISJ2_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_carrier(infinite_adele_ring (k:A ring)) =
        topspace(infinite_adele_topology k)` SUBST1_TAC THENL
       [MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
        ASM_SIMP_TAC[topological_ring];
        REWRITE_TAC[OPEN_IN_TOPSPACE]];
      MATCH_MP_TAC lem_V_open THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]]) in
  let lem_lvl_open = prove
   (`!(k:A ring) (n:A->bool).
       number_field k /\ ring_ideal (ring_of_integers k) n /\
       ~(n = {ring_0 (ring_of_integers k)})
       ==> open_in (general_linear_topology (adele_ring k) (adele_topology k))
            (adelic_level_one k n)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC OPEN_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    EXISTS_TAC
     `\(i:num) (j:num).
        ring_carrier (infinite_adele_ring (k:A ring)) CROSS
        {y | y IN integral_finite_adeles(ring_of_integers k) /\
             (i = 2 /\ j = 1
              ==> y IN finite_adele_ideal_ball (ring_of_integers k) (n:A->bool))
                  /\
             (i = 2 /\ j = 2
              ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                   (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                  finite_adele_ideal_ball (ring_of_integers k) n)}` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC lem_W_open THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[lem_lvl]]) in
  let lem_w_gl = prove
   (`!r:A ring.
       ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) IN
       group_carrier(general_linear_group r)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
      ring_mat2 (ring_0 (r:A ring)) (ring_1 r) (ring_1 r) (ring_0 r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1] THEN
      SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_SUB_LZERO; RING_0; RING_1;
               RING_UNIT_NEG; RING_UNIT_1]]) in
  let lem_wgw_cont = prove
   (`!k:A ring.
       number_field k
       ==> continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             general_linear_topology (adele_ring k) (adele_topology k))
            (\g. ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                    ((lambda i j. if i = j then ring_0 (adele_ring k)
                                  else ring_1 (adele_ring k)):
                     (((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) g)
                  (lambda i j. if i = j then ring_0 (adele_ring k)
                               else ring_1 (adele_ring k)))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `topological_group
       (general_linear_group (adele_ring (k:A ring)):
        ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_topology (adele_ring k) (adele_topology k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
      MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
      ASM_REWRITE_TAC[topological_ring];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    REWRITE_TAC[lem_w_gl] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    REWRITE_TAC[lem_w_gl]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_principal_level] THEN
  MP_TAC(SPECL [`k:A ring`; `n:A->bool`] lem_lvl_open) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` lem_wgw_cont) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun op -> DISCH_THEN(fun ct ->
    MP_TAC(MATCH_MP OPEN_IN_CONTINUOUS_MAP_PREIMAGE (CONJ ct op)))) THEN
  BETA_TAC THEN
  FIRST_ASSUM(fun op -> DISCH_THEN(fun pre ->
    MP_TAC(MATCH_MP OPEN_IN_INTER (CONJ op pre)))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN SET_TAC[]);;

(* The level one subgroup of n meets the finite adelic GL2 subgroup          *)
(* (infinite component 1) in a compact set.                                  *)
let COMPACT_IN_ADELIC_LEVEL_ONE_FINITE_GL = prove
 (`!k:A ring n.
        number_field k /\ ring_ideal (ring_of_integers k) n
        ==> compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              (adelic_level_one k n INTER finite_adelic_gl_subgroup k)`,
  let lem_lvl = prove
   (`!(k:A ring) (n:A->bool)
      (m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       m IN adelic_level_one k n <=>
       m IN group_carrier(general_linear_group(adele_ring k)) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> m$i$j IN
                 ring_carrier(infinite_adele_ring k) CROSS
                 {y | y IN integral_finite_adeles(ring_of_integers k) /\
                      (i = 2 /\ j = 1
                       ==> y IN finite_adele_ideal_ball (ring_of_integers k) n)
                           /\
                      (i = 2 /\ j = 2
                       ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                            (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                           finite_adele_ideal_ball (ring_of_integers k) n)} /\
                 (ring_matrix_inv (adele_ring k) m)$i$j IN
                 ring_carrier(infinite_adele_ring k) CROSS
                 {y | y IN integral_finite_adeles(ring_of_integers k) /\
                      (i = 2 /\ j = 1
                       ==> y IN finite_adele_ideal_ball (ring_of_integers k) n)
                           /\
                      (i = 2 /\ j = 2
                       ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                            (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                           finite_adele_ideal_ball (ring_of_integers k) n)}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_level_one; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ring_matrix_map] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST((m:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j) IN
                ring_carrier(infinite_adele_ring(k:A ring)) /\
                FST((ring_matrix_inv (adele_ring k) m)$i$j) IN
                ring_carrier(infinite_adele_ring k)`
    MP_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP GROUP_INV th) THEN MP_TAC th) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]
          THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS_FST_SND] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_inv (finite_adele_ring(ring_of_integers(k:A ring)))
       (ring_matrix_map SND (m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
      ring_matrix_map SND (ring_matrix_inv (adele_ring k) m)`
    ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    ASM_SIMP_TAC[finite_level_one; IN_ELIM_THM; ADELICGL2_SND_GL;
                 finite_level_one_matrix; finite_level_zero_matrix] THEN
    ASM_SIMP_TAC[FORALL_1_2_2; DIMINDEX_2; RING_MATRIX_MAP_COMPONENT; ARITH;
                 IN_CROSS_FST_SND; IN_ELIM_THM] THEN
    CONV_TAC TAUT) in
  let lem_ball_closed = prove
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
  let lem_fstinv = prove
   (`!(k:A ring) (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2).
       m IN group_carrier(general_linear_group(adele_ring k)) /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> FST(m$i$j) = (if i = j
           then ring_1 (infinite_adele_ring k) else ring_0 (infinite_adele_ring
           k)))
       ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> FST((ring_matrix_inv (adele_ring k) m)$i$j) = (if i = j
                     then ring_1 (infinite_adele_ring k) else ring_0
                     (infinite_adele_ring k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map FST (m:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) = ring_matrix_1
         (infinite_adele_ring(k:A ring))`
    ASSUME_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; ring_matrix_1; DIMINDEX_2]
         THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map FST (ring_matrix_inv (adele_ring k)
         (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)) =
      ring_matrix_1 (infinite_adele_ring(k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_matrix_inv (infinite_adele_ring(k:A ring))
                   (ring_matrix_map FST (m:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
                       THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP_INV THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPEC `general_linear_group(infinite_adele_ring(k:A ring)):
                      (((A->complex)->complex)^2^2)group` GROUP_INV_ID) THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN
      MP_TAC(AP_TERM `\x:((A->complex)->complex)^2^2. x$(i:num)$(j:num)` th))
          THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; ring_matrix_1; LAMBDA_BETA;
        DIMINDEX_2]) in
  let lem_lvlf = prove
   (`!(k:A ring) (n:A->bool) (m:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       m IN adelic_level_one k n INTER finite_adelic_gl_subgroup k <=>
       m IN group_carrier(general_linear_group(adele_ring k)) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> m$i$j IN {(if i = j then ring_1 (infinite_adele_ring k) else
                 ring_0 (infinite_adele_ring k))} CROSS
                 {y | y IN integral_finite_adeles(ring_of_integers k) /\
                      (i = 2 /\ j = 1
                       ==> y IN finite_adele_ideal_ball (ring_of_integers k) n)
                           /\
                      (i = 2 /\ j = 2
                       ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                            (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                           finite_adele_ideal_ball (ring_of_integers k) n)} /\
                 (ring_matrix_inv (adele_ring k) m)$i$j IN {(if i = j then
                     ring_1 (infinite_adele_ring k) else ring_0
                     (infinite_adele_ring k))} CROSS
                 {y | y IN integral_finite_adeles(ring_of_integers k) /\
                      (i = 2 /\ j = 1
                       ==> y IN finite_adele_ideal_ball (ring_of_integers k) n)
                           /\
                      (i = 2 /\ j = 2
                       ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                            (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                           finite_adele_ideal_ball (ring_of_integers k) n)}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTER; lem_lvl] THEN
    REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; DIMINDEX_2] THEN
    ASM_CASES_TAC `(m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!(i:num) (j:num). (if i = j then ring_1 (infinite_adele_ring
        k) else ring_0 (infinite_adele_ring k)) IN
        ring_carrier(infinite_adele_ring(k:A ring))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[IN_CROSS_FST_SND; IN_SING; IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] lem_fstinv)
         THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[]]) in
  let lem_transl_closed = prove
   (`!(r:A ring) (n:A->bool).
       dedekind_domain r /\ ring_ideal r n
       ==> closed_in (finite_adele_topology r)
            {y | y IN integral_finite_adeles r /\
                 ring_sub (finite_adele_ring r) y (ring_1 (finite_adele_ring r))
                     IN
                 finite_adele_ideal_ball r n}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | y IN integral_finite_adeles (r:A ring) /\
           ring_sub (finite_adele_ring r) y (ring_1 (finite_adele_ring r)) IN
           finite_adele_ideal_ball r (n:A->bool)} =
      integral_finite_adeles r INTER
      {y | y IN topspace (finite_adele_topology r) /\
           ring_sub (finite_adele_ring r) y (ring_1 (finite_adele_ring r)) IN
           finite_adele_ideal_ball r n}`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `r:A ring` CLOSED_IN_INTEGRAL_FINITE_ADELES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP CLOSED_IN_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN
    ASM_SIMP_TAC[CLOSED_IN_INTEGRAL_FINITE_ADELES] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
    ASM_SIMP_TAC[lem_ball_closed] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
    MP_TAC(MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING
      (ASSUME `dedekind_domain (r:A ring)`)) THEN
    SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    SIMP_TAC[topological_ring; RING_1]) in
  let lem_V_closed = prove
   (`!(r:A ring) (n:A->bool) (i:num) (j:num).
       dedekind_domain r /\ ring_ideal r n
       ==> closed_in (finite_adele_topology r)
            {y | y IN integral_finite_adeles r /\
                 (i = 2 /\ j = 1 ==> y IN finite_adele_ideal_ball r n) /\
                 (i = 2 /\ j = 2
                  ==> ring_sub (finite_adele_ring r) y
                       (ring_1 (finite_adele_ring r)) IN
                      finite_adele_ideal_ball r n)}`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(i:num) = 2 /\ (j:num) = 1` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REWRITE_TAC[SET_RULE `!s t:B->bool. {y | y IN s /\ y IN t} = s INTER t`]
          THEN
      MATCH_MP_TAC CLOSED_IN_INTER THEN
      ASM_SIMP_TAC[CLOSED_IN_INTEGRAL_FINITE_ADELES; lem_ball_closed];
      ALL_TAC] THEN
    ASM_CASES_TAC `(i:num) = 2 /\ (j:num) = 2` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[lem_transl_closed];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SET_RULE `!s:B->bool. {y | y IN s} = s`] THEN
    ASM_SIMP_TAC[CLOSED_IN_INTEGRAL_FINITE_ADELES]) in
  let lem_W_closed = prove
   (`!(k:A ring) (n:A->bool) (i:num) (j:num).
       number_field k /\ ring_ideal (ring_of_integers k) n
       ==> closed_in (adele_topology k)
            ({(if i = j then ring_1 (infinite_adele_ring k)
               else ring_0 (infinite_adele_ring k))} CROSS
             {y | y IN integral_finite_adeles(ring_of_integers k) /\
                  (i = 2 /\ j = 1
                   ==> y IN finite_adele_ideal_ball (ring_of_integers k) n) /\
                  (i = 2 /\ j = 2
                   ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                        (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                       finite_adele_ideal_ball (ring_of_integers k) n)})`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[adele_topology; CLOSED_IN_CROSS] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN
      REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY] THEN
      SUBGOAL_THEN
       `topspace(infinite_adele_topology (k:A ring)) =
        ring_carrier(infinite_adele_ring k)` SUBST1_TAC THENL
       [MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
        ASM_SIMP_TAC[topological_ring];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]];
      MATCH_MP_TAC lem_V_closed THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]]) in
  let lem_c_closed = prove
   (`!(k:A ring) (n:A->bool).
       number_field k /\ ring_ideal (ring_of_integers k) n
       ==> closed_in (general_linear_topology (adele_ring k) (adele_topology k))
            (adelic_level_one k n INTER finite_adelic_gl_subgroup k)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CLOSED_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    EXISTS_TAC
     `\(i:num) (j:num).
        {(if i = j then ring_1 (infinite_adele_ring (k:A ring))
          else ring_0 (infinite_adele_ring k))} CROSS
        {y | y IN integral_finite_adeles(ring_of_integers k) /\
             (i = 2 /\ j = 1
              ==> y IN finite_adele_ideal_ball (ring_of_integers k) (n:A->bool))
                  /\
             (i = 2 /\ j = 2
              ==> ring_sub (finite_adele_ring(ring_of_integers k)) y
                   (ring_1 (finite_adele_ring(ring_of_integers k))) IN
                  finite_adele_ideal_ball (ring_of_integers k) n)}` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC lem_W_closed THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[lem_lvlf]]) in
  let lem_k0_compact = prove
   (`!k:A ring.
       number_field k
       ==> compact_in (general_linear_topology (adele_ring k) (adele_topology
           k))
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2 |
             g IN group_carrier(general_linear_group(adele_ring k)) /\
             !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
                   ==> g$i$j IN
                       {ring_0 (infinite_adele_ring k), ring_1
                           (infinite_adele_ring k)} CROSS
                       integral_finite_adeles(ring_of_integers k) /\
                       (ring_matrix_inv (adele_ring k) g)$i$j IN
                       {ring_0 (infinite_adele_ring k), ring_1
                           (infinite_adele_ring k)} CROSS
                       integral_finite_adeles(ring_of_integers k)}`,
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; HAUSDORFF_SPACE_ADELE_TOPOLOGY]
        THEN
    REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
    REPEAT DISJ2_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
      SUBGOAL_THEN
       `topspace(infinite_adele_topology (k:A ring)) =
        ring_carrier(infinite_adele_ring k)` SUBST1_TAC THENL
       [MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
        ASM_SIMP_TAC[topological_ring];
        REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2 |
     g IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
     !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
           ==> g$i$j IN
               {ring_0 (infinite_adele_ring k), ring_1 (infinite_adele_ring k)}
                   CROSS
               integral_finite_adeles(ring_of_integers k) /\
               (ring_matrix_inv (adele_ring k) g)$i$j IN
               {ring_0 (infinite_adele_ring k), ring_1 (infinite_adele_ring k)}
                   CROSS
               integral_finite_adeles(ring_of_integers k)}` THEN
  ASM_SIMP_TAC[lem_k0_compact; lem_c_closed] THEN
  REWRITE_TAC[SUBSET; lem_lvlf; IN_ELIM_THM] THEN
  X_GEN_TAC
   `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_CROSS_FST_SND; IN_SING; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]
      THEN
  COND_CASES_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The complex 2 x 2 row isometries of determinant 1 form a compact subset   *)
(* of GL2(C).                                                                *)
let COMPACT_IN_COMPLEX_ROW_ISOMETRY_DET_1 = prove
 (`compact_in
        (general_linear_topology complex_ring (euclidean:(complex)topology))
        {m:complex^2^2 |
           m IN group_carrier(general_linear_group complex_ring) /\
           ring_matrix_det complex_ring m = Cx(&1) /\
           complex_row_isometry m}`,
  let lem_sub = prove
   (`!m:complex^2^2.
       m IN group_carrier(general_linear_group complex_ring) /\
       ring_matrix_det complex_ring m = Cx(&1) /\ complex_row_isometry m
       ==> !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
                 ==> m$i$j IN cball(Cx(&0),&1) /\
                     (ring_matrix_inv complex_ring m)$i$j IN cball(Cx(&0),&1)`,
    REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS) THEN
    SUBGOAL_THEN
     `ring_matrix_inv complex_ring (ring_mat2 a b c d) =
      ring_mat2 d (--b) (--c) a` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `a:complex`; `b:complex`; `c:complex`;
                     `d:complex`] RING_MATRIX_INV_MAT2_DET_1) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM complex_sub] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT; IN_CBALL; dist;
                COMPLEX_SUB_LZERO; NORM_NEG] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let lem_det = prove
   (`!m:complex^2^2.
       ring_matrix_det complex_ring m = m$1$1 * m$2$2 - m$1$2 * m$2$1`,
    REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT]) in
  let lem_closed = prove
   (`closed_in (general_linear_topology complex_ring
       (euclidean:(complex)topology))
       {m:complex^2^2 | m IN group_carrier(general_linear_group complex_ring) /\
                        ring_matrix_det complex_ring m = Cx(&1) /\
                        complex_row_isometry m}`,
    ABBREV_TAC `tp = general_linear_topology complex_ring
                       (euclidean:(complex)topology):(complex^2^2)topology` THEN
    MAP_EVERY (fun (i,j) ->
      MP_TAC(ISPECL [`complex_ring`; `euclidean:(complex)topology`; i; j]
        (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; DIMINDEX_2] THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1))
     [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`] THEN
    MP_TAC(ISPECL [`tp:(complex^2^2)topology`; `{T}`;
      `\(i:bool) (m:complex^2^2). norm(m$1$1 * m$2$2 - m$1$2 * m$2$1)`;
      `\(i:bool) (m:complex^2^2). (&1:real)`;
      `\(i:bool) (u:complex) (v:complex) (m:complex^2^2).
         norm(u * m$1$1 + v * m$2$1) pow 2 + norm(u * m$1$2 + v * m$2$2) pow 2`;
      `\(i:bool) (u:complex) (v:complex) (m:complex^2^2).
         norm u pow 2 + norm v pow 2`] CLOSED_IN_REAL_EQUATION_FAMILY) THEN
    ANTS_TAC THENL [BETA_TAC THEN REPEAT STRIP_TAC THEN infinite_adele_cont_tac;
                    ALL_TAC] THEN
    MP_TAC(ISPECL [`\m:complex^2^2. m$1$1 * m$2$2 - m$1$2 * m$2$1`;
                   `tp:(complex^2^2)topology`; `euclidean:(complex)topology`;
                   `{Cx(&1)}`] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CLOSED_IN_EUCLIDEAN; CLOSED_SING] THEN
         infinite_adele_cont_tac;
      ALL_TAC] THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP CLOSED_IN_INTER) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "tp" THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING; FORALL_IN_INSERT;
                NOT_IN_EMPTY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; lem_det;
                complex_row_isometry] THEN
    GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]) in
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{g:complex^2^2 | g IN group_carrier(general_linear_group complex_ring) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> g$i$j IN cball(Cx(&0),&1) /\
                 (ring_matrix_inv complex_ring g)$i$j IN cball(Cx(&0),&1)}` THEN
  REWRITE_TAC[lem_closed] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; HAUSDORFF_SPACE_EUCLIDEAN;
                COMPACT_IN_EUCLIDEAN; COMPACT_CBALL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:complex^2^2` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lem_sub THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* CENTRE_CUT_SIEGEL_SET_CENTRAL_SLAB_COVER (continued): the further lemmas  *)
(* of its proof, from L3 on.                                                 *)
(* ------------------------------------------------------------------------- *)

(* L3. For h in adelic_level_zero the idele norm of det h is the product     *)
(* over the complex places s of the norms of the determinants of h at s.     *)
let IDELE_NORM_DET_ADELIC_LEVEL_ZERO = prove
 (`!(k:A ring) h.
     number_field k /\
     h IN adelic_level_zero k (ring_carrier(ring_of_integers k))
     ==> idele_norm k (ring_matrix_det (adele_ring k) h) =
         product (complex_embeddings k)
          (\s. norm(ring_matrix_det complex_ring
                     ((lambda i j. FST(h$i$j) s):complex^2^2)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_level_zero; IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN REWRITE_TAC[idele_norm; infinite_idele_norm] THEN
  SUBGOAL_THEN
   `finite_idele_norm (ring_of_integers k)
     (SND(ring_matrix_det (adele_ring k)
      (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    SUBGOAL_THEN
     `ring_homomorphism(adele_ring(k:A ring),
                        finite_adele_ring(ring_of_integers k)) SND`
    ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `finite_adele_ring(ring_of_integers(k:A ring))`;
      `SND:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_matrix_map] THEN
    MATCH_MP_TAC FINITE_LEVEL_ZERO_DET_INTEGRAL_UNIT THEN
    EXISTS_TAC `ring_carrier(ring_of_integers(k:A ring))` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_DET_ADELE_EVAL THEN ASM_REWRITE_TAC[]]);;

(* L3b. The determinant of the 2 x 2 scalar matrix of an idele z has idele   *)
(* norm (idele_norm k z) pow 2.                                              *)
let IDELE_NORM_RING_MATRIX_DET_SCALAR = prove
 (`!(k:A ring) z.
     number_field k /\ ring_unit (adele_ring k) z
     ==> idele_norm k (ring_matrix_det (adele_ring k)
          (ring_matrix_scalar (adele_ring k) z
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
         idele_norm k z pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2;
               IDELE_NORM_MUL; REAL_POW_2]);;

(* L1. A central idele z with integral finite part moves h in a centre-cut   *)
(* Siegel set into the one with the determinant window [e1,e2] when the      *)
(* norms of the scaled determinants at the complex places lie in [e1,e2].    *)
let CENTRE_CUT_SIEGEL_SET_MUL_SCALAR = prove
 (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real) (e1:real) (e2:real)
   h z.
     number_field k /\
     h IN centre_cut_siegel_set k c u d1 d2 /\
     ring_unit (adele_ring k) z /\
     ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
                 (integral_finite_adeles (ring_of_integers k))) (SND z) /\
     (!s. s IN complex_embeddings k
          ==> e1 <= norm(FST z s) pow 2 *
                    norm(ring_matrix_det complex_ring
                          ((lambda i j. FST(h$i$j) s):complex^2^2)) /\
              norm(FST z s) pow 2 *
              norm(ring_matrix_det complex_ring
                    ((lambda i j. FST(h$i$j) s):complex^2^2)) <= e2)
     ==> ring_matrix_mul (adele_ring k) h
          (ring_matrix_scalar (adele_ring k) z) IN
         centre_cut_siegel_set k c u e1 e2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
    z IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `(h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      adelic_level_zero k (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[adelic_level_zero; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1 IN
    ring_carrier(adele_ring k) /\
    h$1$2 IN ring_carrier(adele_ring k) /\
    h$2$1 IN ring_carrier(adele_ring k) /\
    h$2$2 IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
                  ADELIC_LEVEL_ZERO_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_IN_ADELIC_LEVEL_ZERO];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
  REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[ADELE_RING_FST_MUL_EVAL] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `s:A->complex`] IDELE_FST_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARCH_HEIGHTS_MAT2_COMPLEX_SCALAR] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* L2. A central idele z with finite part 1 keeps h in its centre-cut        *)
(* Siegel set and makes the norm of the determinant d2 at every complex      *)
(* place.                                                                    *)
let CENTRE_CUT_SIEGEL_SET_DET_NORMALISE =
  let t4_sqrt_norm = prove
   (`!(d:real) (n:real). &0 < d /\ &0 < n ==> abs(sqrt(d / n)) pow 2 * n = d`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW2_ABS] THEN
    SUBGOAL_THEN `&0 <= (d:real) / n` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_DIV_RMUL; REAL_LT_IMP_NZ]) in
  let t4_det_norm_scal = prove
   (`!(k:A ring)
      (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z s.
       ring_matrix (adele_ring k) h /\ ring_unit (adele_ring k) z /\
       s IN complex_embeddings k
       ==> norm(ring_matrix_det complex_ring
                 ((lambda i j. FST((ring_matrix_mul (adele_ring k) h
                     (ring_matrix_scalar (adele_ring k) z))$i$j) s)
                  :complex^2^2)) =
           norm(FST z s) pow 2 *
           norm(ring_matrix_det complex_ring
                 ((lambda i j. FST(h$i$j) s):complex^2^2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `z IN ring_carrier(adele_ring(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1 IN
      ring_carrier(adele_ring k) /\
      h$1$2 IN ring_carrier(adele_ring k) /\
      h$2$1 IN ring_carrier(adele_ring k) /\
      h$2$2 IN ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
      ASM_SIMP_TAC[ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `s:A->complex`] IDELE_FST_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
    REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[ADELE_RING_FST_MUL_EVAL] THEN
    ASM_SIMP_TAC[ARCH_HEIGHTS_MAT2_COMPLEX_SCALAR]) in
  prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real) h.
       number_field k /\ d1 < d2 /\ &0 < d2 /\
       h IN centre_cut_siegel_set k c u d1 d2
       ==> ?z. ring_unit (adele_ring k) z /\
               SND z = ring_1(finite_adele_ring(ring_of_integers k)) /\
               ring_matrix_mul (adele_ring k) h
                (ring_matrix_scalar (adele_ring k) z) IN
               centre_cut_siegel_set k c u d1 d2 /\
               !s. s IN complex_embeddings k
                   ==> norm(ring_matrix_det complex_ring
                        ((lambda i j. FST((ring_matrix_mul (adele_ring k) h
                            (ring_matrix_scalar (adele_ring k) z))$i$j) s)
                         :complex^2^2)) = d2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) h)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        centre_cut_siegel_set k c u d1 d2` THEN
      SIMP_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM;
               IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN complex_embeddings k
          ==> norm(FST(ring_matrix_det (adele_ring k)
                    (h:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                   s) =
              norm(ring_matrix_det complex_ring
                    ((lambda i j. FST(h$i$j) s):complex^2^2))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_MATRIX_DET_ADELE_EVAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN complex_embeddings k
          ==> &0 < norm(ring_matrix_det complex_ring
                    ((lambda i j.
                      FST((h:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                          $i$j) s):complex^2^2))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[CENTRE_CUT_SIEGEL_SET_DET_NORM_POS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k)
       (RESTRICTION (complex_embeddings k)
         (\s. Cx(sqrt(d2 / norm(FST(ring_matrix_det (adele_ring k)
                    (h:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                   s)))),
        ring_1(finite_adele_ring(ring_of_integers k)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `FST(ring_matrix_det (adele_ring k)
              (h:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`;
        `\t. sqrt(d2 / t)`;
        `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]
       RING_UNIT_ADELE_NORM_FUNCTION) THEN
      REWRITE_TAC[RING_UNIT_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[ADELE_RING_UNIT_FST; RING_UNIT_IN_CARRIER];
        X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
                   (integral_finite_adeles (ring_of_integers k)))
                (ring_1(finite_adele_ring(ring_of_integers(k:A ring))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers(k:A ring)`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      SIMP_TAC[RING_UNIT_SUBRING_GENERATED; RING_UNIT_1; RING_INV_1] THEN
      SIMP_TAC[subring_of];
      ALL_TAC] THEN
    EXISTS_TAC
     `(RESTRICTION (complex_embeddings k)
        (\s. Cx(sqrt(d2 / norm(FST(ring_matrix_det (adele_ring k)
                   (h:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                  s)))),
       ring_1(finite_adele_ring(ring_of_integers k)))` THEN
    ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_MUL_SCALAR THEN
      MAP_EVERY EXISTS_TAC [`d1:real`; `d2:real`] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; t4_sqrt_norm; REAL_LE_REFL;
                   REAL_LT_IMP_LE];
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[t4_det_norm_scal] THEN
      ASM_SIMP_TAC[FST; RESTRICTION; COMPLEX_NORM_CX; t4_sqrt_norm]]);;

(* L5. An explicit form of NORM_ONE_IDELE_COMPACT_COVER (FLT/ideles.ml):     *)
(* after a unit y of k, a norm one idele has norms in [c,R] at the complex   *)
(* places and finite valuations from a finite set of patterns.               *)
let NORM_ONE_IDELE_EXPLICIT_COVER = prove
 (`!k:A ring.
     number_field k
     ==> ?(c:real) (R:real) (pats:((A->bool)->int)->bool).
           &0 < c /\ FINITE pats /\
           (!e. e IN pats
                ==> ?f. ring_unit (finite_adele_ring (ring_of_integers k)) f /\
                        !P. prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k})
                            ==> finite_adele_valuation
                                 (ring_of_integers k) P f =
                                e P) /\
           !b. ring_unit (adele_ring k) b /\ idele_norm k b = &1
               ==> ?y e. ring_unit k y /\ e IN pats /\
                         (!s. s IN complex_embeddings k
                              ==> c <= norm(FST(ring_mul (adele_ring k)
                                                (adele_map k y) b) s) /\
                                  norm(FST(ring_mul (adele_ring k)
                                           (adele_map k y) b) s) <= R) /\
                         (!P. prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})
                              ==> finite_adele_valuation (ring_of_integers k) P
                                   (SND(ring_mul (adele_ring k)
                                         (adele_map k y) b)) = e P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC o
    MATCH_MP IDELE_MINKOWSKI) THEN
  ABBREV_TAC `c = min (c0:real) (&1)` THEN
  SUBGOAL_THEN `&0 < (c:real) /\ c <= &1 /\ c <= c0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `R = inv((c:real) pow CARD(complex_embeddings(k:A ring)))` THEN
  ABBREV_TAC
   `pats = {e | ?f. ring_unit (finite_adele_ring (ring_of_integers k)) f /\
                    (!P. prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})
                         ==> finite_adele_valuation (ring_of_integers k) P f
                             <= &0) /\
                    finite_idele_norm (ring_of_integers k) f <= R /\
                    e = \P. if prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 (k:A ring)})
                            then finite_adele_valuation
                                  (ring_of_integers k) P f
                            else &0}` THEN
  SUBGOAL_THEN `FINITE(pats:((A->bool)->int)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "pats" THEN ASM_SIMP_TAC[FINITE_NORM_ONE_IDELE_PATTERNS];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`c:real`; `R:real`; `pats:((A->bool)->int)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "pats" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `e:(A->bool)->int` THEN
    DISCH_THEN(X_CHOOSE_THEN
      `f0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    EXISTS_TAC `f0:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[GSYM adele_ring] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`z:(A->complex)->complex`;
    `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] o
   check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `idele_norm k ((z:(A->complex)->complex),
                    (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
      &1` THEN
    REWRITE_TAC[idele_norm; FST; SND];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k /\ ~(y = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (y:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
      (ring_mul (adele_ring k) (adele_map k (y:A))
         ((z:(A->complex)->complex),
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))) /\
    idele_norm k (ring_mul (adele_ring k) (adele_map k y) (z,f)) = &1`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (adele_ring (k:A ring))
        ((z:(A->complex)->complex),
         (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_ADELE_MAP; IDELE_NORM_MUL;
                 IDELE_NORM_ADELE_MAP; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (y:A))
      ((z:(A->complex)->complex),
       (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
    ring_mul (infinite_adele_ring k) (infinite_adele_map k y) z,
    ring_mul (finite_adele_ring (ring_of_integers k))
      (finite_adele_map (ring_of_integers k,k) I y) f`
  SUBST1_TAC THENL [REWRITE_TAC[adele_ring; adele_map; PROD_RING]; ALL_TAC] THEN
  ABBREV_TAC
   `z1 = ring_mul (infinite_adele_ring k) (infinite_adele_map k (y:A))
                  (z:(A->complex)->complex)` THEN
  ABBREV_TAC
   `f1 = ring_mul (finite_adele_ring (ring_of_integers k))
          (finite_adele_map (ring_of_integers k,k) I (y:A))
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[GSYM adele_ring; idele_norm; FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (z1:(A->complex)->complex) g = g(y:A) * z g`
  ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN
    SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; infinite_adele_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I (y:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        ==> finite_adele_valuation (ring_of_integers k) P
             (f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) <= &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `finite_adele_map (ring_of_integers k,k) I (y:A)`;
                   `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[ETA_AX; RING_UNIT_IN_CARRIER;
                 FINITE_IDELE_COMPONENT_NONZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `y:A`] FINITE_ADELE_VALUATION_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `z1:(A->complex)->complex`;
                 `f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    NORM_ONE_IDELE_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `c0:real` THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  EXISTS_TAC
   `\P. if prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        then finite_adele_valuation (ring_of_integers k) P
              (f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
        else &0` THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "pats" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `c0:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    UNDISCH_TAC
     `!g. g IN complex_embeddings k
          ==> c0 <= norm(g(y:A) * (z:(A->complex)->complex) g)` THEN
    MESON_TAC[];
    SIMP_TAC[]]);;

(* L6. For 0 < r < 1 and 0 < a1, every v in [a1,a2] has v * r pow j / a1 in  *)
(* [r,1] for some j <= J, with J independent of v.                           *)
let REAL_POW_GEOMETRIC_SCALING_BOUNDED =
  let t4_l6_lem = prove
   (`!(p:real) (v:real) (a1:real) (M:real).
       &0 < a1 /\ &0 < M /\ &0 <= p /\ v <= M /\ p < a1 / M
       ==> v / a1 * p <= &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:real) / a1 * p = (v * p) / a1` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    UNDISCH_TAC `(p:real) < a1 / M` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(M:real) * p` THEN ASM_SIMP_TAC[REAL_LE_RMUL] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]) in
  prove
   (`!(r:real) (a1:real) (a2:real).
       &0 < r /\ r < &1 /\ &0 < a1
       ==> ?J. !v. a1 <= v /\ v <= a2
                   ==> ?j. j <= J /\ r <= v * r pow j / a1 /\
                           v * r pow j / a1 <= &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!(v:real) j. v * r pow j / a1 = v / a1 * r pow j`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < abs(a2:real) + a1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`r:real`; `(a1:real) / (abs a2 + a1)`] REAL_ARCH_POW_INV) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN
    EXISTS_TAC `J:num` THEN X_GEN_TAC `v:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= (v:real) / a1 /\ v / a1 * r pow J <= &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
      MATCH_MP_TAC t4_l6_lem THEN EXISTS_TAC `abs(a2:real) + a1` THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `\j. (v:real) / a1 * r pow j <= &1` num_WOP) THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `J:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)
     (SPEC `j:num` num_CASES) THENL
     [REWRITE_TAC[real_pow; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      REWRITE_TAC[ARITH_RULE `i < SUC i`; REAL_NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:real) / a1 * r pow SUC i = r * (v / a1 * r pow i)`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_pow; REAL_MUL_AC]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r:real) * &1` THEN
      CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* L4. An idele z with idele norm in [l1,l2] is y w x with y a unit of k, x  *)
(* in a fixed finite set n and w an idele with integral finite part and      *)
(* norms in [r,1] at the complex places.                                     *)
let IDELE_NORM_BOUNDED_EXPLICIT_COVER =
  let t4_snd_mul = prove
   (`!(k:A ring)
      (x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) y.
       SND(ring_mul (adele_ring k) x y) =
       ring_mul (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in
  let t4_bnd = prove
   (`!(c:real) (R:real) (u1:real) (u:real) (u2:real) (v:real).
       &0 < c /\ &0 < u1 /\ u1 <= u /\ u <= u2 /\
       c <= v * inv u /\ v * inv u <= R
       ==> c * u1 <= v /\ v <= abs R * u2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (u:real)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(v:real) = (v * inv u) * u` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (u:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `abs R * (u:real)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]) in
  let t4_ndiv = prove
   (`!(m0:real) (v:real) (a:real) (q:real).
       ~(a = &0) /\ ~(q = &0) /\ v = m0 * a / q ==> m0 = v * q / a`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((a:real) = &0)` THEN UNDISCH_TAC `~((q:real) = &0)` THEN
    CONV_TAC REAL_FIELD) in
  let t4_l4_w = prove
   (`!(k:A ring) (r:real) (a1:real) (jsel:real->num)
      (q:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) x.
       number_field k /\ &0 < r /\ &0 < a1 /\
       ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) x /\ SND x = q /\
       (?u. ring_unit (subring_generated
                        (finite_adele_ring (ring_of_integers k))
                        (integral_finite_adeles (ring_of_integers k))) u /\
            SND z = ring_mul (finite_adele_ring (ring_of_integers k)) q u) /\
       (!s. s IN complex_embeddings k
            ==> FST x s = Cx(a1 / r pow jsel(norm(FST z s))) /\
                r <= norm(FST z s) * r pow jsel(norm(FST z s)) / a1 /\
                norm(FST z s) * r pow jsel(norm(FST z s)) / a1 <= &1)
       ==> ?w. ring_unit (adele_ring k) w /\
               ring_unit (subring_generated
                           (finite_adele_ring (ring_of_integers k))
                           (integral_finite_adeles (ring_of_integers k)))
                         (SND w) /\
               (!s. s IN complex_embeddings k
                    ==> r <= norm(FST w s) /\ norm(FST w s) <= &1) /\
               z = ring_mul (adele_ring k) w x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k)
        (ring_mul (adele_ring k) z (ring_inv (adele_ring k) x)) /\
      ring_mul (adele_ring k)
        (ring_mul (adele_ring k) z (ring_inv (adele_ring k) x)) x =
      (z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; GSYM RING_MUL_ASSOC;
                   RING_INV; RING_MUL_LINV; RING_MUL_RID; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SPEC_TAC(`ring_mul (adele_ring k) (z:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
               (ring_inv (adele_ring k) x)`,
             `w:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    X_GEN_TAC `w:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    STRIP_TAC THEN EXISTS_TAC `w:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `SND(w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) = u`
      ASSUME_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC RING_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`finite_adele_ring(ring_of_integers (k:A ring))`;
        `q:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      SUBGOAL_THEN
       `(u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        (q:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          IN ring_carrier(finite_adele_ring(ring_of_integers k))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; ADELE_RING_CARRIER_SND; SUBSET;
                      RING_CARRIER_SUBRING_GENERATED_SUBSET];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[ADELE_RING_CARRIER_SND; RING_UNIT_IN_CARRIER];
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[ADELE_RING_UNIT_SND; RING_UNIT_IMP_REGULAR];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `w:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] t4_snd_mul) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`; `s:A->complex`]
      ADELE_RING_FST_MUL_EVAL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `norm(FST(z:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) s) =
        norm(FST(w:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) s) *
        a1 / r pow jsel(norm(FST z s))`
      ASSUME_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN AP_TERM_TAC THEN
        REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT];
        ALL_TAC]) THEN
    SUBGOAL_THEN
     `norm(FST(w:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) s) =
      norm(FST(z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) s) *
      r pow jsel(norm(FST z s)) / a1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC t4_ndiv THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_NZ];
        ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_POW_LT];
        FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) (r:real) (l1:real) (l2:real).
       number_field k /\ &0 < r /\ r < &1 /\ &0 < l1
       ==> ?n. FINITE n /\ (!x. x IN n ==> ring_unit (adele_ring k) x) /\
               !z. ring_unit (adele_ring k) z /\
                   l1 <= idele_norm k z /\ idele_norm k z <= l2
                   ==> ?y w x.
                         ring_unit k y /\ x IN n /\
                         ring_unit (adele_ring k) w /\
                         ring_unit (subring_generated
                                     (finite_adele_ring (ring_of_integers k))
                                     (integral_finite_adeles
                                       (ring_of_integers k))) (SND w) /\
                         (!s. s IN complex_embeddings k
                              ==> r <= norm(FST w s) /\ norm(FST w s) <= &1) /\
                         z = ring_mul (adele_ring k) (adele_map k y)
                              (ring_mul (adele_ring k) w x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring)) /\
        ~((CARD(complex_embeddings(k:A ring))) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; CARD_EQ_0;
                   COMPLEX_EMBEDDINGS_NONEMPTY]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NORM_ONE_IDELE_EXPLICIT_COVER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `R:real`
     (X_CHOOSE_THEN `pats:((A->bool)->int)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "cov"))))))) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `(rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` (LABEL_TAC "rep")) THEN
    ABBREV_TAC `a1 = c * root (CARD(complex_embeddings(k:A ring))) l1` THEN
    SUBGOAL_THEN `&0 < (a1:real)` ASSUME_TAC THENL
     [EXPAND_TAC "a1" THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[ROOT_POS_LT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:real`; `a1:real`; `abs R * root
        (CARD(complex_embeddings(k:A ring))) l2`]
      REAL_POW_GEOMETRIC_SCALING_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `J:num` MP_TAC) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `jsel:real->num` (LABEL_TAC "jsel")) THEN
    EXISTS_TAC
     `{x | x IN IMAGE (\p:((A->complex)->num)#((A->bool)->int).
                        RESTRICTION (complex_embeddings k)
                          (\s. Cx(a1 / r pow (FST p) s)),
                              (rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
                              (num->A->bool)->bool) (SND p))
                      (cartesian_product (complex_embeddings (k:A ring))
                         (\s. 0..J) CROSS pats) /\
           ring_unit (adele_ring k) x}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_CROSS THEN
      ASM_REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN
      DISJ2_TAC THEN ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG];
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `z:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (idele_norm (k:A ring) z)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `l1:real` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `inv(root (CARD(complex_embeddings(k:A ring)))
        (idele_norm (k:A ring) z))`]
      IDELE_NORM_INFINITE_SCALAR) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ; ROOT_POS_LT; REAL_POW_INV; REAL_POW_ROOT;
                 REAL_LT_IMP_LE] THEN STRIP_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC `ring_mul (adele_ring k) z (RESTRICTION
        (complex_embeddings k) (\s. Cx(inv(root (CARD(complex_embeddings(k:A
        ring))) (idele_norm (k:A ring) z)))), ring_1 (finite_adele_ring
        (ring_of_integers k)))`) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_MUL_RINV;
                 REAL_LT_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A` (X_CHOOSE_THEN `e:(A->bool)->int`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "arch") (LABEL_TAC "fin")))))) THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (ring_mul (adele_ring k) (adele_map k
        (y0:A)) z)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (adele_map k y0) (ring_mul (adele_ring k) z
         (RESTRICTION (complex_embeddings k) (\s. Cx(inv(root
         (CARD(complex_embeddings(k:A ring))) (idele_norm (k:A ring) z)))),
         ring_1 (finite_adele_ring (ring_of_integers k)))) =
      ring_mul (adele_ring k) (ring_mul (adele_ring k) (adele_map k (y0:A)) z)
          (RESTRICTION (complex_embeddings k) (\s. Cx(inv(root
          (CARD(complex_embeddings(k:A ring))) (idele_norm (k:A ring) z)))),
          ring_1 (finite_adele_ring (ring_of_integers k)))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN `SND(ring_mul (adele_ring k) (ring_mul (adele_ring k)
        (adele_map k (y0:A)) z) (RESTRICTION (complex_embeddings k) (\s.
        Cx(inv(root (CARD(complex_embeddings(k:A ring))) (idele_norm (k:A ring)
        z)))), ring_1 (finite_adele_ring (ring_of_integers k)))) = SND (ring_mul
        (adele_ring k) (adele_map k (y0:A)) z)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [t4_snd_mul] THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC ADELE_RING_CARRIER_SND THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(inv(root (CARD(complex_embeddings(k:A ring))) (idele_norm
        (k:A ring) z))) = inv(root (CARD(complex_embeddings(k:A ring)))
        (idele_norm (k:A ring) z))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL; REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[ROOT_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN complex_embeddings k
          ==> a1 <= norm(FST (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s)
              /\ norm(FST (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s) <=
              abs R * root (CARD(complex_embeddings(k:A ring))) l2`
    (LABEL_TAC "bds") THENL
     [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      REMOVE_THEN "arch" (MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[]
          THEN
      MP_TAC(ISPECL [`k:A ring`; `(ring_mul (adele_ring k) (adele_map k (y0:A))
          z)`; `(RESTRICTION (complex_embeddings k) (\s. Cx(inv(root
          (CARD(complex_embeddings(k:A ring))) (idele_norm (k:A ring) z)))),
          ring_1 (finite_adele_ring (ring_of_integers k)))`; `s:A->complex`]
        ADELE_RING_FST_MUL_EVAL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC]
          THEN
      ASM_REWRITE_TAC[RESTRICTION; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      STRIP_TAC THEN EXPAND_TAC "a1" THEN MATCH_MP_TAC t4_bnd THEN
      EXISTS_TAC `root (CARD(complex_embeddings(k:A ring))) (idele_norm (k:A
          ring) z)` THEN ASM_SIMP_TAC[ROOT_POS_LT; ROOT_MONO_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?u. ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
         (integral_finite_adeles (ring_of_integers k))) u /\
          SND (ring_mul (adele_ring k) (adele_map k (y0:A)) z) = ring_mul
              (finite_adele_ring(ring_of_integers k)) (rep (e:(A->bool)->int))
                u`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_unit (finite_adele_ring(ring_of_integers k)) (SND (ring_mul
           (adele_ring k) (adele_map k (y0:A)) z)) /\
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> finite_adele_valuation (ring_of_integers k) P (SND (ring_mul
                (adele_ring k) (adele_map k (y0:A)) z)) =
                finite_adele_valuation (ring_of_integers k) P (rep
                    (e:(A->bool)->int))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[ADELE_RING_UNIT_SND] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
          `(rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
          (num->A->bool)->bool) e`]
        FINITE_IDELE_VALUATION_CLASS) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
      DISCH_THEN(MP_TAC o SPEC `SND (ring_mul (adele_ring k) (adele_map k
          (y0:A)) z)` o GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_ELIM_THM; left_coset; group_setmul; UNIT_GROUP; IN_SING]
          THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (RESTRICTION (complex_embeddings k)
        (\s. Cx(a1 / r pow jsel(norm(FST (ring_mul (adele_ring k) (adele_map k
        (y0:A)) z) s)))), (rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
        (num->A->bool)->bool) e)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `FST (ring_mul (adele_ring k) (adele_map k
         (y0:A)) z)`; `\v:real. (a1 / r pow jsel v):real`;
                     `(rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
                         (num->A->bool)->bool) e`]
                         RING_UNIT_ADELE_NORM_FUNCTION) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[ADELE_RING_UNIT_FST; RING_UNIT_IN_CARRIER];
          GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
          MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT];
          ASM_SMT_TAC[]];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN complex_embeddings k
          ==> jsel(norm(FST (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s))
              <= J /\
              r <= norm(FST (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s)
                  * r pow jsel(norm(FST (ring_mul (adele_ring k) (adele_map k
                  (y0:A)) z) s)) / a1 /\
              norm(FST (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s) * r
                  pow jsel(norm(FST (ring_mul (adele_ring k) (adele_map k
                  (y0:A)) z) s)) / a1 <= &1`
    (LABEL_TAC "js") THENL
     [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      USE_THEN "jsel" MATCH_MP_TAC THEN USE_THEN "bds" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:real`; `a1:real`; `jsel:real->num`;
                   `(rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
                       (num->A->bool)->bool) e`; `(ring_mul (adele_ring k)
                       (adele_map k (y0:A)) z)`; `(RESTRICTION
                       (complex_embeddings k) (\s. Cx(a1 / r pow jsel(norm(FST
                       (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s)))),
                       (rep:((A->bool)->int)->(A->bool)->(num->A->bool)#
                       (num->A->bool)->bool) e)`] t4_l4_w) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` STRIP_ASSUME_TAC)
          THEN
    MAP_EVERY EXISTS_TAC [`ring_inv k (y0:A)`; `w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)`; `(RESTRICTION
        (complex_embeddings k) (\s. Cx(a1 / r pow jsel(norm(FST (ring_mul
        (adele_ring k) (adele_map k (y0:A)) z) s)))),
        (rep:((A->bool)->int)->(A->bool)->(num->A->bool)# (num->A->bool)->bool)
        e)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_INV];
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ]
        THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
       [`RESTRICTION (complex_embeddings k)
          (\s. (jsel:real->num)(norm(FST (ring_mul (adele_ring k) (adele_map k
              (y0:A)) z) s)))`;
        `e:(A->bool)->int`] THEN
      ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
                   IN_NUMSEG; LE_0; RESTRICTION];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(ring_mul (adele_ring k) (adele_map k (y0:A)) z) = ring_mul
        (adele_ring k) w (RESTRICTION (complex_embeddings k) (\s. Cx(a1 / r pow
        jsel(norm(FST (ring_mul (adele_ring k) (adele_map k (y0:A)) z) s)))),
        (rep:((A->bool)->int)->(A->bool)->(num->A->bool)# (num->A->bool)->bool)
        e)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `adele_map k (ring_inv k y0) IN ring_carrier(adele_ring k) /\
      adele_map k (y0:A) IN ring_carrier(adele_ring k) /\
      ring_mul (adele_ring k) (adele_map k (ring_inv k y0)) (adele_map k y0) =
      ring_1 (adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_ADELE_MAP] THEN
      DISCH_TAC THEN DISCH_THEN(fun th ->
        ASM_SIMP_TAC[GSYM th; RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_LINV])
            THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP; RING_UNIT_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_MUL_LID]);;

let CENTRE_CUT_SIEGEL_SET_CENTRAL_SLAB_COVER =
  let t4_r_lem = prove
   (`!d1 d2. d1 < d2 /\ &0 < d2
             ==> &0 < (&1 + max (&0) (d1 / d2)) / &2 /\
                 (&1 + max (&0) (d1 / d2)) / &2 < &1 /\
                 d1 <= ((&1 + max (&0) (d1 / d2)) / &2) pow 2 * d2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `d1 / d2 < &1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
    ABBREV_TAC `x = max (&0) (d1 / d2)` THEN
    SUBGOAL_THEN `&0 <= (x:real) /\ x < &1 /\ d1 <= x * d2` STRIP_ASSUME_TAC
      THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(x:real) * d2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPEC `&1 - (x:real)` REAL_LE_POW_2) THEN REAL_ARITH_TAC) in
  let t4_lz_lem = prove
   (`!m1 M1 x:real. &0 < x /\ m1 <= x pow 2 /\ x pow 2 <= M1
                    ==> min (&1) m1 <= x /\ x <= max (&1) M1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `(x:real) <= &1` THENL
     [MP_TAC(ISPECL [`2`; `1`; `x:real`] REAL_POW_MONO_INV);
      MP_TAC(ISPECL [`1`; `2`; `x:real`] REAL_POW_MONO)] THEN
    REWRITE_TAC[REAL_POW_1; ARITH] THEN ASM_REAL_ARITH_TAC) in
  let t4_fin_bounds = prove
   (`!(t:B->bool) (f:B->real).
       FINITE t /\ (!x. x IN t ==> &0 < f x)
       ==> ?X0 X1. &0 < X0 /\ !x. x IN t ==> X0 <= f x /\ f x <= X1`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    SPEC_TAC(`t:B->bool`,`t:B->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [MESON_TAC[REAL_LT_01]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `s:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `X0:real` (X_CHOOSE_THEN `X1:real`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`min X0 ((f:B->real) y)`; `max X1 ((f:B->real) y)`]
      THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC) in
  let t4_cc_gl = prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real) h.
       h IN centre_cut_siegel_set k c u d1 d2
       ==> h IN group_carrier(general_linear_group(adele_ring k))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
      ADELIC_LEVEL_ZERO_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]) in
  let t4_gl_mul = prove
   (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
                ring_matrix_mul r`,
    REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
  (* Twin of RING_MATRIX_MAP_SCALAR, FLT/lattice_tree.ml (not in closure). *)
  let t4_map_scal = prove
   (`!r r' (f:A->B) c.
          ring_homomorphism(r,r') f
          ==> ring_matrix_map f (ring_matrix_scalar r c:A^N^N) =
              ring_matrix_scalar r' (f c)`,
    (* Library/matrix_groups.ml *)
    ACCEPT_TAC RING_MATRIX_MAP_SCALAR) in
  let t4_mr1 = prove
   (`!(r:R ring) (m1:R^N^N) (m2:R^N^N) (c:R).
       ring_matrix r m1 /\ ring_matrix r m2 /\ c IN ring_carrier r
       ==> ring_matrix_mul r (ring_matrix_mul r m1 (ring_matrix_scalar r c)) m2
         =
           ring_matrix_mul r (ring_matrix_mul r m1 m2) (ring_matrix_scalar r
             c)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL]) in
  let t4_mr2 = prove
   (`!(r:R ring) (m:R^N^N) (c:R) (d:R).
       ring_matrix r m /\ c IN ring_carrier r /\ d IN ring_carrier r
       ==> ring_matrix_mul r (ring_matrix_mul r m (ring_matrix_scalar r c))
            (ring_matrix_scalar r d) =
           ring_matrix_mul r m (ring_matrix_scalar r (ring_mul r c d))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_MATRIX_SCALAR_MUL]) in
  let t4_scal4 = RING_RULE
   `!(r:R ring) (Y:R) (Yi:R) (W:R) (X1:R).
       Y IN ring_carrier r /\ Yi IN ring_carrier r /\ W IN ring_carrier r /\
       X1 IN ring_carrier r /\ ring_mul r Yi Y = ring_1 r
       ==> ring_mul r (ring_mul r Y (ring_mul r W X1)) Yi = ring_mul r W X1` in
  let t4_mat3 = prove
   (`!(r:R ring) (P:R^N^N) (G:R^N^N) (H:R^N^N) (X:R^N^N) (z0:R) (s0:R).
       ring_matrix r P /\ ring_matrix r G /\ ring_matrix r H /\
       ring_matrix r X /\ ring_unit r z0 /\ ring_unit r s0 /\
       ring_matrix_mul r (ring_matrix_mul r P G) (ring_matrix_scalar r z0) =
       ring_matrix_mul r H X
       ==> ring_matrix_mul r P G =
           ring_matrix_mul r
            (ring_matrix_mul r (ring_matrix_mul r H (ring_matrix_scalar r s0))
              X)
            (ring_matrix_scalar r (ring_inv r (ring_mul r z0 s0)))`,
    INTRO_TAC "!r P G H X z0 s0; pm gm hm xm zu su eq" THEN
    SUBGOAL_THEN `(z0:R) IN ring_carrier r /\ (s0:R) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv r (ring_mul r z0 s0) IN ring_carrier (r:R ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r s0 (ring_inv r (ring_mul r z0 s0)) IN ring_carrier (r:R ring)
       /\
      ring_mul r z0 (ring_mul r s0 (ring_inv r (ring_mul r z0 s0))) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC] THEN
      MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[RING_UNIT_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `H:R^N^N`; `X:R^N^N`; `s0:R`] t4_mr1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[t4_mr2; RING_MATRIX_MUL] THEN
    REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[t4_mr2; RING_MATRIX_MUL] THEN
    ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_MUL]) in
  let t4_mat4 = prove
   (`!(r:R ring) (P:R^N^N) (G:R^N^N) (H1:R^N^N) (X:R^N^N) (Y:R) (Yi:R) (W:R)
      (X1:R).
       ring_matrix r P /\ ring_matrix r G /\ ring_matrix r H1 /\
       ring_matrix r X /\ Y IN ring_carrier r /\ Yi IN ring_carrier r /\
       W IN ring_carrier r /\ X1 IN ring_carrier r /\
       ring_mul r Yi Y = ring_1 r /\
       ring_matrix_mul r P G =
       ring_matrix_mul r (ring_matrix_mul r H1 X)
        (ring_matrix_scalar r (ring_mul r Y (ring_mul r W X1)))
       ==> ring_matrix_mul r (ring_matrix_mul r P (ring_matrix_scalar r Yi)) G =
           ring_matrix_mul r (ring_matrix_mul r H1 (ring_matrix_scalar r W))
            (ring_matrix_mul r (ring_matrix_scalar r X1) X)`,
    INTRO_TAC "!r P G H1 X Y Yi W X1; pm gm hm xm yc yic wc xc inv eq" THEN
    SUBGOAL_THEN `ring_mul r W X1 IN ring_carrier (r:R ring) /\
                  ring_mul r Y (ring_mul r W X1) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `P:R^N^N`; `G:R^N^N`; `Yi:R`] t4_mr1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "eq" SUBST1_TAC THEN
    ASM_SIMP_TAC[t4_mr2; RING_MATRIX_MUL; RING_MATRIX_SCALAR_CENTRAL] THEN
    MP_TAC(ISPECL [`r:R ring`;
      `ring_matrix_mul r H1 (ring_matrix_scalar r W):R^N^N`; `X:R^N^N`;
      `ring_matrix_scalar r X1:R^N^N`] RING_MATRIX_MUL_ASSOC) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_SCALAR];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `H1:R^N^N`; `X:R^N^N`; `W:R`] t4_mr1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[t4_mr2; RING_MATRIX_MUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC t4_scal4 THEN
    ASM_REWRITE_TAC[]) in
  let t4_yi = prove
   (`!(k:A ring) (y:A).
       number_field k /\ ring_unit k y
       ==> ring_mul (adele_ring k) (adele_map k (ring_inv k y)) (adele_map k y)
         =
           ring_1 (adele_ring k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv k (y:A)`; `y:A`]) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_LINV]) in
  let t4_w_lem = prove
   (`!(r:real) (v:real) (d1:real) (d2:real).
       &0 < r /\ r <= v /\ v <= &1 /\ &0 < d2 /\ d1 <= r pow 2 * d2
       ==> d1 <= v pow 2 * d2 /\ v pow 2 * d2 <= d2`,
    REPEAT STRIP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(r:real) pow 2 * d2` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
           ASM_REAL_ARITH_TAC]]) in
  let t4_slab = prove
   (`!(Q:real) (P:real) (a:real) (b:real) (X0:real) (X1:real) (z:real).
       &0 < a /\ a <= (P * Q) * z pow 2 /\ (P * Q) * z pow 2 <= b /\
       &0 < X0 /\ X0 <= Q /\ Q <= X1 /\ &0 < P /\ &0 < z
       ==> min (&1) (a / (P * X1)) <= z /\ z <= max (&1) (b / (P * X0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC t4_lz_lem THEN
        ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < (P:real) * X1 /\ &0 < P * X0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `((P:real) * Q) * z pow 2` THEN ASM_REWRITE_TAC[]
       THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `((P:real) * Q) * z pow 2` THEN ASM_REWRITE_TAC[]
        THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]) in
  let t4_norm3 = prove
   (`!(k:A ring) (P:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2) (G:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
       (H:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2) (X:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
       (Z:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)).
       number_field k /\
       ring_matrix (adele_ring k) P /\ ring_matrix (adele_ring k) G /\
       ring_matrix (adele_ring k) H /\ ring_matrix (adele_ring k) X /\
       ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) P) /\
       ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) G) /\
       ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) H) /\
       ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) X) /\
       ring_unit (adele_ring k) Z /\
       ring_matrix_mul (adele_ring k) P G =
       ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) H X)
        (ring_matrix_scalar (adele_ring k) Z)
       ==> idele_norm k (ring_matrix_det (adele_ring k) P) *
           idele_norm k (ring_matrix_det (adele_ring k) G) =
           (idele_norm k (ring_matrix_det (adele_ring k) H) *
            idele_norm k (ring_matrix_det (adele_ring k) X)) *
           idele_norm k Z pow 2`,
    INTRO_TAC "!k P G H X Z; nf pm gm hm xm pu gu hu xu zu eq" THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (ring_matrix_det (adele_ring k)
        (ring_matrix_scalar (adele_ring k) (Z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)):(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))` ASSUME_TAC
        THENL
     [SUBGOAL_THEN `(ring_matrix_scalar (adele_ring k)
         (Z:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)):(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
         group_carrier(general_linear_group(adele_ring (k:A ring)))` MP_TAC
           THENL
       [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
        SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    REMOVE_THEN "eq" (MP_TAC o AP_TERM `\m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. idele_norm k
        (ring_matrix_det (adele_ring k) m)`) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_SCALAR;
        RING_UNIT_IN_CARRIER; IDELE_NORM_MUL; RING_UNIT_MUL;
        IDELE_NORM_RING_MATRIX_DET_SCALAR]) in
  prove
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
          ==> ?n. FINITE n /\
                  (!z. z IN n ==> ring_unit (adele_ring k) z) /\
                  !g. g IN group_carrier(general_linear_group(adele_ring k)) /\
                      a <= idele_norm k (ring_matrix_det (adele_ring k) g) /\
                      idele_norm k (ring_matrix_det (adele_ring k) g) <= b
                      ==> ?(q:A^2^2) z x.
                            q IN group_carrier(general_linear_group k) /\
                            z IN n /\ x IN t /\
                            ring_matrix_mul (adele_ring k)
                             (ring_matrix_map (adele_map k) q) g IN
                            IMAGE (\h. ring_matrix_mul (adele_ring k) h
                                        (ring_matrix_mul (adele_ring k)
                                          (ring_matrix_scalar (adele_ring k) z)
                                          x))
                                  (centre_cut_siegel_set k c u d1 d2)`,
    INTRO_TAC "!k c u d1 d2 t a b; nf fin sub d12 cov a0" THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x0:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2 h0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. x0 IN t /\ h0 IN
        centre_cut_siegel_set k c u d1 d2` STRIP_ASSUME_TAC THENL
     [USE_THEN "cov" (MP_TAC o SPEC
         `group_id(general_linear_group(adele_ring(k:A
         ring))):(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2` o REWRITE_RULE[covers_mod_centre]) THEN
      REWRITE_TAC[GROUP_ID; IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
          MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (d2:real)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
      ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `s:A->complex`) THEN
      MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
          `h0:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2`; `s:A->complex`]
          CENTRE_CUT_SIEGEL_SET_DET_NORM_POS) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(h0:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2) IN centre_cut_siegel_set k c u d1 d2` THEN
      REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `s:A->complex` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2->bool`; `\x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. idele_norm k
        (ring_matrix_det (adele_ring k) x)`] t4_fin_bounds) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC
         THEN
      MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" (MP_TAC o REWRITE_RULE[SUBSET; IN_GENERAL_LINEAR_GROUP])
          THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `X0:real` (X_CHOOSE_THEN `X1:real`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tb"))))] THEN
    MP_TAC(SPECL [`d1:real`; `d2:real`] t4_r_lem) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `r = (&1 + max (&0) ((d1:real) / d2)) / &2` THEN STRIP_TAC THEN
    ABBREV_TAC `l1 = min (&1) (a / (d2 pow CARD(complex_embeddings(k:A ring)) *
        X1))` THEN
    ABBREV_TAC `l2 = max (&1) (b / (d2 pow CARD(complex_embeddings(k:A ring)) *
        X0))` THEN
    SUBGOAL_THEN `&0 < (X1:real)` ASSUME_TAC THENL
     [SUBGOAL_THEN `X0 <= idele_norm k (ring_matrix_det (adele_ring k)
         (x0:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)) /\ idele_norm k (ring_matrix_det
         (adele_ring k) (x0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) <= X1` MP_TAC
         THENL
       [USE_THEN "tb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `&0 < (X0:real)` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:real`; `l1:real`; `l2:real`]
        IDELE_NORM_BOUNDED_EXPLICIT_COVER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "l1" THEN
      REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nu")
        (LABEL_TAC "l4"))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "nu" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `g:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2` THEN INTRO_TAC "gin ga gb" THEN
    USE_THEN "cov" (MP_TAC o SPEC `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o
        REWRITE_RULE[covers_mod_centre]) THEN
    USE_THEN "gin" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:A^2^2` (X_CHOOSE_THEN
        `z0:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        ASSUME_TAC (X_CHOOSE_THEN `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` (CONJUNCTS_THEN2
        ASSUME_TAC (X_CHOOSE_THEN `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` (CONJUNCTS_THEN2
        (LABEL_TAC "ceq") ASSUME_TAC)))))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
        `h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2`] CENTRE_CUT_SIEGEL_SET_DET_NORMALISE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC
        "h1cc") (LABEL_TAC "nd2"))))) THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (ring_inv (adele_ring (k:A ring))
        (ring_mul (adele_ring k) z0 s0))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_INV; RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (adele_map k) (q0:A^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (ring_matrix_mul (adele_ring (k:A ring)) (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (ring_matrix_scalar (adele_ring k) s0)) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))`
        STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC t4_cc_gl THEN
        MAP_EVERY EXISTS_TAC [`c:real`; `u:real`; `d1:real`; `d2:real`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC t4_cc_gl THEN
        MAP_EVERY EXISTS_TAC [`c:real`; `u:real`; `d1:real`; `d2:real`] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (adele_map k) (q0:A^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (ring_matrix_mul (adele_ring (k:A ring)) (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (ring_matrix_scalar (adele_ring k) s0)) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        (g:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))`
        (STRIP_ASSUME_TAC o REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_map
        (adele_map k) (q0:A^2^2)) (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) =
        ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring (k:A ring)) (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (ring_matrix_scalar (adele_ring k) s0)) (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
        (ring_matrix_scalar (adele_ring k) (ring_inv (adele_ring (k:A ring))
        (ring_mul (adele_ring k) z0 s0)))` (LABEL_TAC "m3") THENL
     [MATCH_MP_TAC t4_mat3 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_mul
        (adele_ring (k:A ring)) (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (ring_matrix_scalar (adele_ring k) s0))) = d2 pow
        CARD(complex_embeddings(k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_mul (adele_ring (k:A ring))
         (h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k) s0))`]
         IDELE_NORM_DET_ADELIC_LEVEL_ZERO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "h1cc" (MP_TAC o REWRITE_RULE[centre_cut_siegel_set;
            IN_ELIM_THM]) THEN
        SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GSYM PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS] THEN
      MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[] THEN
      USE_THEN "nd2" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `idele_norm k (ring_matrix_det (adele_ring k)
        (g:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)) = (d2 pow CARD(complex_embeddings(k:A
        ring)) * idele_norm k (ring_matrix_det (adele_ring k)
        (x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2))) * idele_norm k (ring_inv (adele_ring (k:A
        ring)) (ring_mul (adele_ring k) z0 s0)) pow 2` (LABEL_TAC "nrm") THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_matrix_map (adele_map k) (q0:A^2^2)`;
         `g:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2`; `(ring_matrix_mul (adele_ring (k:A ring))
         (h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k) s0))`;
         `x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2`; `(ring_inv (adele_ring (k:A ring))
         (ring_mul (adele_ring k) z0 s0))`] t4_norm3) THEN
      ASM_SIMP_TAC[IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `l1 <= idele_norm k (ring_inv (adele_ring (k:A ring)) (ring_mul
        (adele_ring k) z0 s0)) /\ idele_norm k (ring_inv (adele_ring (k:A ring))
        (ring_mul (adele_ring k) z0 s0)) <= l2` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "l1" THEN EXPAND_TAC "l2" THEN MATCH_MP_TAC t4_slab THEN
      EXISTS_TAC `idele_norm k (ring_matrix_det (adele_ring k)
          (x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2))` THEN
      REMOVE_THEN "nrm" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[IDELE_NORM_POS; REAL_POW_LT] THEN
      USE_THEN "tb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "l4" (MP_TAC o SPEC `(ring_inv (adele_ring (k:A ring)) (ring_mul
        (adele_ring k) z0 s0))`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` (X_CHOOSE_THEN
        `x1:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "wn") (LABEL_TAC "zeq"))))))))) THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
        (k:A ring)) (h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k) s0))
        (ring_matrix_scalar (adele_ring k) w) IN centre_cut_siegel_set k c u d1
        d2` ASSUME_TAC THENL
     [MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_MUL_SCALAR THEN
      MAP_EVERY EXISTS_TAC [`d1:real`; `d2:real`] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      REMOVE_THEN "nd2" (MP_TAC o SPEC `s:A->complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC t4_w_lem THEN EXISTS_TAC `r:real` THEN
      REMOVE_THEN "wn" (MP_TAC o SPEC `s:A->complex`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (x1:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))` ASSUME_TAC THENL
     [USE_THEN "nu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix k (q0:A^2^2) /\ ring_inv k (y:A) IN ring_carrier
        k` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(q0:A^2^2) IN group_carrier(general_linear_group k)` THEN
        SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
        ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]];
      ALL_TAC] THEN
    SUBGOAL_THEN `adele_map k (y:A) IN ring_carrier(adele_ring k) /\ adele_map k
        (ring_inv k (y:A)) IN ring_carrier(adele_ring k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_mul k q0 (ring_matrix_scalar k (ring_inv k
        y)):A^2^2` THEN
    EXISTS_TAC `x1:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN EXISTS_TAC `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group(k:A ring):(A^2^2)group`; `q0:A^2^2`;
         `ring_matrix_scalar k (ring_inv k (y:A)):A^2^2`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[t4_gl_mul; IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring (k:A
        ring)) (h:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k) s0))
        (ring_matrix_scalar (adele_ring k) w)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`;
        `q0:A^2^2`; `ring_matrix_scalar k (ring_inv k (y:A)):A^2^2`]
        RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; DISCH_THEN SUBST1_TAC]
      THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP t4_map_scal th]) THEN
    MATCH_MP_TAC t4_mat4 THEN EXISTS_TAC `adele_map k (y:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; t4_yi]);;

(* ------------------------------------------------------------------------- *)
(* The Siegel property and its central-scalar form. First the height lemmas  *)
(* of their proof, with their archimedean and finite local parts, then the   *)
(* compactness bounds, then the two theorems.                                *)
(* ------------------------------------------------------------------------- *)

(* The archimedean local height of a triple product of 2 x 2 complex         *)
(* matrices: the inequality behind the height lemmas, first for explicit     *)
(* matrices.                                                                 *)
let ARCH_LOCAL_HEIGHT_MAT2_MUL_MUL_LE =
  let siegel_prop_div_step = prove
   (`!e f r1 r2 c0:real.
          &0 <= e /\ &0 <= r1 /\ &0 <= r2 /\ &0 < c0 /\
          c0 * f pow 2 <= r1 * r2
          ==> (e * f) / r1 * (f / r2) <= e / c0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((e:real) * f) / r1 * (f / r2) = e * (f pow 2 * inv(r1 * r2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL] THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(r1:real) * r2 = &0` THENL
     [ASM_REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO; REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (r1:real) * r2` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LE_MUL; REAL_LT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC) in
  prove
   (`!a b c d a' b' c' d':complex.
          ~(c = Cx(&0))
          ==> arch_local_height
               (ring_matrix_mul complex_ring (ring_mat2 a b c d)
                                             (ring_mat2 a' b' c' d')) *
              arch_local_height (ring_mat2 a' b' c' d')
              <= norm(a * d - b * c) / norm c pow 2`,
    REPEAT STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ARCH_LOCAL_HEIGHT_MAT2] THEN
    SUBGOAL_THEN
     `((a:complex) * (a':complex) + (b:complex) * (c':complex)) *
      ((c:complex) * (b':complex) + (d:complex) * (d':complex)) -
      (a * b' + b * d') * (c * a' + d * c') =
      (a * d - b * c) * (a' * d' - b' * c')`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC siegel_prop_div_step THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NORM_POS_LE];
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
      ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(c:complex) * (a':complex) + (d:complex) * (c':complex)`;
                   `(c:complex) * (b':complex) + (d:complex) * (d':complex)`;
                   `c':complex`; `d':complex`] COMPLEX_NORM_POW_2_CROSS_LE) THEN
    SUBGOAL_THEN
     `((c:complex) * (a':complex) + (d:complex) * (c':complex)) *
      (d':complex) - (c * (b':complex) + d * d') * c' =
      c * (a' * d' - b' * c')`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL]);;

(* The same inequality for 2 x 2 complex matrices.                           *)
let ARCH_LOCAL_HEIGHT_MUL_MUL_LE = prove
 (`!m n:complex^2^2.
        ~(m$2$1 = Cx(&0))
        ==> arch_local_height(ring_matrix_mul complex_ring m n) *
            arch_local_height n
            <= norm(ring_matrix_det complex_ring m) / norm(m$2$1) pow 2`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring (m:complex^2^2) =
    m$1$1 * m$2$2 - m$1$2 * m$2$1`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             ring_sub; complex_sub];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(m:complex^2^2)$1$1`; `(m:complex^2^2)$1$2`;
                 `(m:complex^2^2)$2$1`; `(m:complex^2^2)$2$2`;
                 `(n:complex^2^2)$1$1`; `(n:complex^2^2)$1$2`;
                 `(n:complex^2^2)$2$1`; `(n:complex^2^2)$2$2`]
         ARCH_LOCAL_HEIGHT_MAT2_MUL_MUL_LE) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND]);;

(* The same inequality after a map of matrices into the complex numbers.     *)
let ARCH_LOCAL_HEIGHT_MAP_MUL_MUL_LE = prove
 (`!r (f:A->complex) (m:A^2^2) (n:A^2^2).
        ring_homomorphism(r,complex_ring) f /\
        ring_matrix r m /\ ring_matrix r n /\ ~(f(m$2$1) = Cx(&0))
        ==> arch_local_height(ring_matrix_map f (ring_matrix_mul r m n)) *
            arch_local_height(ring_matrix_map f n)
            <= norm(f(ring_matrix_det r m)) / norm(f(m$2$1)) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `complex_ring`; `f:A->complex`;
                 `m:A^2^2`; `n:A^2^2`] RING_MATRIX_MAP_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `complex_ring`; `f:A->complex`; `m:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(f:A->complex)((m:A^2^2)$2$1) = (ring_matrix_map f m:complex^2^2)$2$1`
  SUBST1_TAC THENL
   [SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC ARCH_LOCAL_HEIGHT_MUL_MUL_LE THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[]);;

(* The product of the archimedean inequalities over the complex embeddings.  *)
let PRODUCT_ARCH_LOCAL_HEIGHT_MUL_MUL_LE = prove
 (`!(k:A ring)
     (Q:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        ring_matrix (adele_ring k) Q /\ ring_matrix (adele_ring k) h /\
        (!s. s IN complex_embeddings k ==> ~(FST(Q$2$1) s = Cx(&0)))
        ==> product (complex_embeddings k)
             (\s. arch_local_height
                   (lambda i j.
                      FST((ring_matrix_mul (adele_ring k) Q h)$i$j) s)) *
            product (complex_embeddings k)
             (\s. arch_local_height (lambda i j. FST(h$i$j) s))
            <= product (complex_embeddings k)
                (\s. norm(FST(ring_matrix_det (adele_ring k) Q) s) /
                     norm(FST(Q$2$1) s) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[arch_local_height] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_LE_ADD; REAL_LE_POW_2; NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`;
    `\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       FST x (s:A->complex)`;
    `Q:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ARCH_LOCAL_HEIGHT_MAP_MUL_MUL_LE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADELE_FST_EVAL; ring_matrix_map]);;

(* The finite local form of the inequality, at a nonzero prime of a Dedekind *)
(* domain.                                                                   *)
let ADIC_LOCAL_HEIGHT_MUL_MUL_LE =
  let siegel_prop_div_step = prove
   (`!e f r1 r2 c0:real.
          &0 <= e /\ &0 <= r1 /\ &0 <= r2 /\ &0 < c0 /\
          c0 * f pow 2 <= r1 * r2
          ==> (e * f) / r1 * (f / r2) <= e / c0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((e:real) * f) / r1 * (f / r2) = e * (f pow 2 * inv(r1 * r2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL] THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(r1:real) * r2 = &0` THENL
     [ASM_REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO; REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (r1:real) * r2` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LE_MUL; REAL_LT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC) in
  let siegel_prop_max_step = prove
   (`!p q u w:real.
          &0 <= p /\ &0 <= q /\ &0 <= u /\ &0 <= w
          ==> max (p * w) (q * u) <= max p q * max u w`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MAX_LE] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC) in
  let siegel_prop_ultra_step = prove
   (`!R (v:B->real) (m:B^2^2) (n:B^2^2).
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> v(ring_mul R x y) = v x * v y) /\
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> v(ring_sub R x y) <= max (v x) (v y)) /\
          (!x. &0 <= v x) /\
          ring_matrix R m /\ ring_matrix R n /\ &0 < v(m$2$1)
          ==> v(ring_matrix_det R (ring_matrix_mul R m n)) /
              (max (v((ring_matrix_mul R m n)$2$1))
                   (v((ring_matrix_mul R m n)$2$2))) pow 2 *
              (v(ring_matrix_det R n) / (max (v(n$2$1)) (v(n$2$2))) pow 2)
              <= v(ring_matrix_det R m) / v(m$2$1) pow 2`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:B`; `d:B`;
                         `a':B`; `b':B`; `c':B`; `d':B`] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_DET] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_MAT2]) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC siegel_prop_div_step THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LT] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL] THEN
    SUBGOAL_THEN
     `ring_add R (ring_mul R c a') (ring_mul R d c') IN ring_carrier R /\
      ring_add R (ring_mul R c b') (ring_mul R d d') IN ring_carrier (R:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(v:B->real) c * v(ring_matrix_det R (ring_mat2 a' b' c' d')) =
      v(ring_mul R c (ring_matrix_det R (ring_mat2 a' b' c' d')))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul R c (ring_matrix_det R (ring_mat2 a' b' c' d')) =
      ring_sub (R:B ring)
       (ring_mul R (ring_add R (ring_mul R c a') (ring_mul R d c')) d')
       (ring_mul R (ring_add R (ring_mul R c b') (ring_mul R d d')) c')`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_sub (R:B ring)
         (ring_mul R (ring_add R (ring_mul R c a') (ring_mul R d c')) d')
         (ring_mul R (ring_add R (ring_mul R c b') (ring_mul R d d')) c') =
        ring_mul R c (ring_sub R (ring_mul R a' d') (ring_mul R b' c'))`];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `max ((v:B->real)
            (ring_mul R (ring_add R (ring_mul R c a') (ring_mul R d c')) d'))
          (v(ring_mul R (ring_add R (ring_mul R c b') (ring_mul R d d'))
                        c'))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC siegel_prop_max_step THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(r:A ring) P (m:((num->A->bool)#(num->A->bool)->bool)^2^2)
       (n:((num->A->bool)#(num->A->bool)->bool)^2^2).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          ring_matrix (fraction_ring(adic_completion_ring r P)) m /\
          ring_matrix (fraction_ring(adic_completion_ring r P)) n /\
          ~(m$2$1 = ring_0(fraction_ring(adic_completion_ring r P)))
          ==> adic_local_height r P
               (ring_matrix_mul (fraction_ring(adic_completion_ring r P)) m n) *
              adic_local_height r P n
              <= adic_completion_abs r P
                  (ring_matrix_det (fraction_ring(adic_completion_ring r P)) m)
                    /
                 adic_completion_abs r P (m$2$1) pow 2`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[adic_local_height] THEN
    MATCH_MP_TAC siegel_prop_ultra_step THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; ADIC_COMPLETION_ABS_POS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_sub] THEN REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ADIC_COMPLETION_ABS_ADD_LE o
        lhand o snd) THEN
      ASM_SIMP_TAC[RING_NEG; ADIC_COMPLETION_ABS_NEG];
      ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO] THEN
      MATCH_MP_TAC REAL_ZPOW_LT THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]]);;

(* A unit of the finite adele ring has norm factor 1 at all but finitely     *)
(* many nonzero primes.                                                      *)
let FINITE_IDELE_VALUATION_FINITE = prove
 (`!(r:A ring) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> ~(ideal_norm r P = 0)) /\
        ring_unit (finite_adele_ring r) a
        ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(&(ideal_norm r P) zpow
                          --(finite_adele_valuation r P a) = &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `ring_0(finite_adele_ring(r:A ring))`;
    `ring_0(finite_adele_ring(r:A ring))`;
    `ring_1(finite_adele_ring(r:A ring))`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   FINITE_ADELE_LOCAL_HEIGHT_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_1; RING_UNIT_IN_CARRIER] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
      ring_carrier(fraction_ring(adic_completion_ring r P))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_0];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_DIAG_ONE_LOCAL]]);;

(* The finite local inequality after a ring homomorphism into the            *)
(* completion.                                                               *)
let ADIC_LOCAL_HEIGHT_MAP_MUL_MUL_LE = prove
 (`!(r:A ring) P R (f:B->(num->A->bool)#(num->A->bool)->bool)
     (m:B^2^2) (n:B^2^2).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ~(ideal_norm r P = 0) /\
        ring_homomorphism(R,fraction_ring(adic_completion_ring r P)) f /\
        ring_matrix R m /\ ring_matrix R n /\
        ~(f(m$2$1) = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> adic_local_height r P
             (ring_matrix_map f (ring_matrix_mul R m n)) *
            adic_local_height r P (ring_matrix_map f n)
            <= adic_completion_abs r P (f(ring_matrix_det R m)) /
               adic_completion_abs r P (f(m$2$1)) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `fraction_ring(adic_completion_ring (r:A ring) P)`;
                 `f:B->(num->A->bool)#(num->A->bool)->bool`;
                 `m:B^2^2`; `n:B^2^2`] RING_MATRIX_MAP_MUL) THEN
  MP_TAC(ISPECL [`R:B ring`; `fraction_ring(adic_completion_ring (r:A ring) P)`;
                 `f:B->(num->A->bool)#(num->A->bool)->bool`; `m:B^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(f:B->(num->A->bool)#(num->A->bool)->bool)((m:B^2^2)$2$1) =
    (ring_matrix_map f m)$2$1`
  SUBST1_TAC THENL
   [SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MUL_MUL_LE THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
  EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]);;

(* The product of the finite local inequalities over the nonzero primes.     *)
let PRODUCT_ADIC_LOCAL_HEIGHT_MUL_MUL_LE =
  let siegel_prop_product_step = prove
   (`!(s:X->bool) (a:X->real) (b:X->real) (d:X->real) (c:X->real).
          FINITE {x | x IN s /\ ~(a x = &1)} /\
          FINITE {x | x IN s /\ ~(b x = &1)} /\
          FINITE {x | x IN s /\ ~(d x = &1)} /\
          FINITE {x | x IN s /\ ~(c x = &1)} /\
          (!x. x IN s ==> &0 <= a x * b x /\ a x * b x <= d x / c x pow 2)
          ==> product s a * product s b <= product s d / product s c pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?u. FINITE u /\ u SUBSET s /\
          !x:X. x IN s /\ ~(x IN u)
                ==> (a:X->real) x = &1 /\ (b:X->real) x = &1 /\ (d:X->real) x =
                  &1 /\ (c:X->real) x = &1`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC
       `{x | x IN s /\ ~((a:X->real) x = &1)} UNION
        {x | x IN s /\ ~((b:X->real) x = &1)} UNION
        {x | x IN s /\ ~((d:X->real) x = &1)} UNION
        {x | x IN s /\ ~((c:X->real) x = &1)}` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `product s (a:X->real) = product u a /\
      product s (b:X->real) = product u b /\
      product s (d:X->real) = product u d /\
      product s (c:X->real) = product u c`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `product u (c:X->real) pow 2 = product u (\x. c x pow 2)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[REAL_POW_2; PRODUCT_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL; GSYM PRODUCT_DIV] THEN
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    ASM_SMT_TAC[SUBSET]) in
  prove
   (`!(k:A ring)
       (Q:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\
          Q IN group_carrier(general_linear_group(adele_ring k)) /\
          h IN group_carrier(general_linear_group(adele_ring k)) /\
          ring_unit (adele_ring k) (Q$2$1)
          ==> product {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0(ring_of_integers k)})}
               (\P. adic_local_height (ring_of_integers k) P
                     (lambda i j.
                        SND((ring_matrix_mul (adele_ring k) Q h)$i$j) P)) *
              product {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0(ring_of_integers k)})}
               (\P. adic_local_height (ring_of_integers k) P
                     (lambda i j. SND(h$i$j) P))
              <= finite_idele_norm (ring_of_integers k)
                  (SND(ring_matrix_det (adele_ring k) Q)) /
                 finite_idele_norm (ring_of_integers k) (SND(Q$2$1)) pow 2`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k)})
          ==> ~(ideal_norm (ring_of_integers (k:A ring)) P = 0)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[NUMBER_FIELD_PRIME_IDEAL_NORM_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (Q:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) Q) /\
      ring_matrix (adele_ring k)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (Q:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring)):
         ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `Q:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM FINITE_IDELE_NORM_ALL_PRIMES] THEN
    MATCH_MP_TAC siegel_prop_product_step THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_HEIGHT_ADIC_LOCAL_FINITE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ADELIC_HEIGHT_ADIC_LOCAL_FINITE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IDELE_VALUATION_FINITE THEN
      ASM_SIMP_TAC[ADELE_RING_UNIT_SND];
      MATCH_MP_TAC FINITE_IDELE_VALUATION_FINITE THEN
      ASM_SIMP_TAC[ADELE_RING_UNIT_SND];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[adic_local_height] THEN
      SIMP_TAC[REAL_LE_DIV; ADIC_COMPLETION_ABS_POS; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(adele_ring k,
                        fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
       (\x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x P)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x P) =
        (\a. a P) o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `finite_adele_ring(ring_of_integers(k:A ring))` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT] THEN
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `P:A->bool`; `adele_ring(k:A ring)`;
      `\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x (P:A->bool)`;
      `Q:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     ADIC_LOCAL_HEIGHT_MAP_MUL_MUL_LE) THEN
    ASM_SIMP_TAC[ring_matrix_map; IDELE_SND_COMPONENT_NONZERO;
                 ADIC_COMPLETION_ABS_FINITE_ADELE] THEN
    REWRITE_TAC[ETA_AX]);;

(* The inequality for the adelic height of a triple product of adelic        *)
(* matrices.                                                                 *)
let ADELIC_HEIGHT_MUL_MUL_LE =
  let siegel_prop_height_step = prove
   (`!x1 x2 y1 y2 s1 s2 t1 t2:real.
          &0 <= x1 * y1 /\ x1 * y1 <= s1 / t1 pow 2 /\
          &0 <= x2 * y2 /\ x2 * y2 <= s2 / t2 pow 2
          ==> (x1 * x2) * (y1 * y2) <= (s1 * s2) / (t1 * t2) pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((x1:real) * (x2:real)) * ((y1:real) * (y2:real)) =
      (x1 * y1) * (x2 * y2)`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
    SUBGOAL_THEN
     `((s1:real) * (s2:real)) / ((t1:real) * (t2:real)) pow 2 =
      (s1 / t1 pow 2) * (s2 / t2 pow 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_POW_MUL; REAL_INV_MUL] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]) in
  let siegel_prop_product_pos = prove
   (`!(s:X->bool) (f:X->real).
          FINITE {x | x IN s /\ ~(f x = &1)} /\ (!x. x IN s ==> &0 <= f x)
          ==> &0 <= product s f`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM PRODUCT_SUPPORT] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_REWRITE_TAC[support; NEUTRAL_REAL_MUL; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]) in
  prove
   (`!(k:A ring)
       (Q:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\
          Q IN group_carrier(general_linear_group(adele_ring k)) /\
          h IN group_carrier(general_linear_group(adele_ring k)) /\
          ring_unit (adele_ring k) (Q$2$1)
          ==> adelic_height k (ring_matrix_mul (adele_ring k) Q h) *
              adelic_height k h
              <= idele_norm k (ring_matrix_det (adele_ring k) Q) /
                 idele_norm k (Q$2$1) pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (Q:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_matrix (adele_ring k)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (Q:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring)):
         ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `Q:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[adelic_height; idele_norm] THEN
    MATCH_MP_TAC siegel_prop_height_step THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; arch_local_height; REAL_LE_DIV;
                   REAL_LE_ADD; REAL_LE_POW_2; NORM_POS_LE];
      MP_TAC(ISPECL
       [`k:A ring`;
        `Q:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       PRODUCT_ARCH_LOCAL_HEIGHT_MUL_MUL_LE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[IDELE_FST_COMPONENT_NONZERO]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `!x y z:real. y = z ==> x <= y ==> x <= z`) THEN
      REWRITE_TAC[infinite_idele_norm] THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; PRODUCT_DIV; REAL_POW_2;
                   PRODUCT_MUL];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
      (MATCH_MP_TAC siegel_prop_product_pos THEN
       REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN BETA_TAC THEN
       CONJ_TAC THENL
        [MATCH_MP_TAC ADELIC_HEIGHT_ADIC_LOCAL_FINITE THEN ASM_REWRITE_TAC[];
         REWRITE_TAC[adic_local_height] THEN
         SIMP_TAC[REAL_LE_DIV; ADIC_COMPLETION_ABS_POS; REAL_LE_POW_2]]);
      MATCH_MP_TAC PRODUCT_ADIC_LOCAL_HEIGHT_MUL_MUL_LE THEN
      ASM_REWRITE_TAC[]]);;

let ADELIC_HEIGHT_GLOBAL_POINTS_MUL_MUL_LE_1 = prove
 (`!(k:A ring) (q:A^2^2)
     (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        q IN group_carrier(general_linear_group k) /\ ~(q$2$1 = ring_0 k) /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> adelic_height k
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k) q) h) *
            adelic_height k h <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix k (q:A^2^2) /\ ring_unit k (ring_matrix_det k q)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A^2^2)$2$1 IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix k (q:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det k (q:A^2^2) = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_map (adele_map k) (q:A^2^2)`;
    `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ADELIC_HEIGHT_MUL_MUL_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o ISPEC `q:A^2^2` o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
        MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_MESON_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!x y:real. y = &1 ==> x <= y ==> x <= &1`) THEN
  MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`;
                 `q:A^2^2`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[IDELE_NORM_ADELE_MAP; RING_MATRIX_DET] THEN
  REWRITE_TAC[REAL_POW_ONE; REAL_DIV_1]);;

(* An inequality for the archimedean local height under a right              *)
(* multiplication.                                                           *)
let ARCH_LOCAL_HEIGHT_LE_RMUL =
  let cs_add = prove
   (`!u1 u2 v1 v2:complex.
        norm(u1 * v1 + u2 * v2) pow 2 <=
        (norm u1 pow 2 + norm u2 pow 2) * (norm v1 pow 2 + norm v2 pow 2)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `(u1:complex) * (v1:complex) + (u2:complex) * (v2:complex) =
      u1 * v1 - u2 * --v2`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(SPECL [`u1:complex`; `u2:complex`; `--(v2:complex)`; `v1:complex`]
      COMPLEX_NORM_POW_2_CROSS_LE) THEN
    REWRITE_TAC[NORM_NEG] THEN REAL_ARITH_TAC) in
  let arith = prove
   (`!a d r r1 s:real.
        &0 <= a /\ &0 < d /\ &0 <= r /\ &0 <= r1 /\ &0 <= s /\
        r1 <= r * s /\ (&0 < a /\ &0 < r ==> &0 < r1)
        ==> a / r <= s / d * ((a * d) / r1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (s:real) / (d:real) * (((a:real) * d) / (r1:real))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 < (a:real) /\ &0 < (r:real)` THENL
     [ALL_TAC;
      SUBGOAL_THEN `(a:real) / (r:real) = &0`
        (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `(a:real) = &0` THEN
      ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN
      SUBGOAL_THEN `(r:real) = &0` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO]]] THEN
    SUBGOAL_THEN `&0 < (r1:real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:real) / (d:real) * (((a:real) * d) / (r1:real)) = (s * a) / r1`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `~((d:real) = &0) /\ ~((r1:real) = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_LEMMA4] THEN
    TRANS_TAC REAL_LE_TRANS `(a:real) * (r:real) * (s:real)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]) in
  let mat2 = prove
   (`!a b c d a' b' c' d':complex.
        ~(a' * d' - b' * c' = Cx(&0))
        ==> arch_local_height (ring_mat2 a b c d) <=
            (norm a' pow 2 + norm b' pow 2 + norm c' pow 2 + norm d' pow 2) /
            norm(a' * d' - b' * c') *
            arch_local_height
             (ring_matrix_mul complex_ring (ring_mat2 a b c d)
                                           (ring_mat2 a' b' c' d'))`,
    REPEAT STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ARCH_LOCAL_HEIGHT_MAT2] THEN
    SUBGOAL_THEN
     `~((a:complex) * (d:complex) - (b:complex) * (c:complex) = Cx(&0))
      ==> ~(c * (a':complex) + d * (c':complex) = Cx(&0) /\
            c * (b':complex) + d * (d':complex) = Cx(&0))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~((a':complex) * (d':complex) - (b':complex) * (c':complex) =
          Cx(&0))` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((a:complex) * (a':complex) + (b:complex) * (c':complex)) *
      ((c:complex) * (b':complex) + (d:complex) * (d':complex)) -
      (a * b' + b * d') * (c * a' + d * c') =
      (a * d - b * c) * (a' * d' - b' * c')`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC arith THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NORM_POS_LE];
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (x:real) /\ &0 <= (y:real) /\ &0 <= (z:real) /\ &0 <= (w:real)
         ==> &0 <= x + y + z + w`) THEN
      REWRITE_TAC[REAL_LE_POW_2];
      MP_TAC(ISPECL [`c:complex`; `d:complex`; `a':complex`; `c':complex`]
        cs_add) THEN
      MP_TAC(ISPECL [`c:complex`; `d:complex`; `b':complex`; `d':complex`]
        cs_add) THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_NORM_NZ] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (x:real) /\ &0 <= (y:real) /\ ~(x + y = &0) ==> &0 < x + y`) THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_SOS_EQ_0; COMPLEX_NORM_ZERO] THEN
      ASM_MESON_TAC[]]) in
  prove
   (`!m n:complex^2^2.
        ~(ring_matrix_det complex_ring n = Cx(&0))
        ==> arch_local_height m <=
            (norm(n$1$1) pow 2 + norm(n$1$2) pow 2 +
             norm(n$2$1) pow 2 + norm(n$2$2) pow 2) /
            norm(ring_matrix_det complex_ring n) *
            arch_local_height(ring_matrix_mul complex_ring m n)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_det complex_ring (n:complex^2^2) =
      n$1$1 * n$2$2 - n$1$2 * n$2$1`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
               ring_sub; complex_sub];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(m:complex^2^2)$1$1`; `(m:complex^2^2)$1$2`;
                   `(m:complex^2^2)$2$1`; `(m:complex^2^2)$2$2`;
                   `(n:complex^2^2)$1$1`; `(n:complex^2^2)$1$2`;
                   `(n:complex^2^2)$2$1`; `(n:complex^2^2)$2$2`] mat2) THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND]);;

(* The same bound after a map of matrices into the complex numbers.          *)
let ARCH_LOCAL_HEIGHT_MAP_LE_RMUL = prove
 (`!r (f:A->complex) (m:A^2^2) (n:A^2^2).
        ring_homomorphism(r,complex_ring) f /\
        ring_matrix r m /\ ring_matrix r n /\
        ~(f(ring_matrix_det r n) = Cx(&0))
        ==> arch_local_height(ring_matrix_map f m) <=
            (norm(f(n$1$1)) pow 2 + norm(f(n$1$2)) pow 2 +
             norm(f(n$2$1)) pow 2 + norm(f(n$2$2)) pow 2) /
            norm(f(ring_matrix_det r n)) *
            arch_local_height(ring_matrix_map f (ring_matrix_mul r m n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `complex_ring`; `f:A->complex`;
                 `m:A^2^2`; `n:A^2^2`] RING_MATRIX_MAP_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `complex_ring`; `f:A->complex`; `n:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) THEN
                       REWRITE_TAC[SYM th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ring_matrix_map (f:A->complex) (m:A^2^2):complex^2^2`;
                 `ring_matrix_map (f:A->complex) (n:A^2^2):complex^2^2`]
    ARCH_LOCAL_HEIGHT_LE_RMUL) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[]);;

(* The product of these bounds over the complex embeddings.                  *)
let PRODUCT_ARCH_LOCAL_HEIGHT_LE_RMUL = prove
 (`!(k:A ring)
     (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\ ring_matrix (adele_ring k) x /\
        c IN group_carrier(general_linear_group(adele_ring k))
        ==> product (complex_embeddings k)
             (\s. arch_local_height (lambda i j. FST(x$i$j) s)) <=
            product (complex_embeddings k)
             (\s. (norm(FST(c$1$1) s) pow 2 + norm(FST(c$1$2) s) pow 2 +
                   norm(FST(c$2$1) s) pow 2 + norm(FST(c$2$2) s) pow 2) /
                  norm(FST(ring_matrix_det (adele_ring k) c) s)) *
            product (complex_embeddings k)
             (\s. arch_local_height
                   (lambda i j.
                      FST((ring_matrix_mul (adele_ring k) x c)$i$j) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[arch_local_height] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_LE_ADD; REAL_LE_POW_2; NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_det (adele_ring(k:A ring))
      (c:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `s:A->complex`] IDELE_FST_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`;
    `\y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       FST y (s:A->complex)`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `c:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ARCH_LOCAL_HEIGHT_MAP_LE_RMUL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADELE_FST_EVAL; ring_matrix_map]);;

(* On a compact set of GL2(A_k) the archimedean translation factor is        *)
(* bounded.                                                                  *)
let ARCH_TRANS_FACTOR_COMPACT_BOUND =
  let fst_cont = prove
   (`!(k:A ring) (s:A->complex) (tp:C topology)
      (f:C->((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
       s IN complex_embeddings k /\ continuous_map (tp,adele_topology k) f
       ==> continuous_map (tp,euclidean) (\m. FST(f m) s)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\m. FST((f:C->((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) m)
                (s:A->complex)) =
      (\y:(A->complex)->complex. y s) o FST o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `infinite_adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL [`(\g:A->complex. (euclidean:complex topology))`;
                     `complex_embeddings(k:A ring)`;
                     `s:A->complex`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN MATCH_ACCEPT_TAC]) in
  let bnd = prove
   (`!(top:B topology) (f:B->real) w.
        compact_in top w /\ continuous_map (top,euclideanreal) f
        ==> ?b. &1 <= b /\ !x. x IN w ==> f x <= b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`top:B topology`; `euclideanreal`; `f:B->real`;
                   `w:B->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL;
                    MBOUNDED_REAL_EUCLIDEAN_METRIC] THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real` o CONJUNCT1) THEN
    EXISTS_TAC `max (&1) (b:real)` THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC]) in
  prove
   (`!(k:A ring)
      (w:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool).
        number_field k /\
        compact_in
         (general_linear_topology (adele_ring k) (adele_topology k)) w
        ==> ?B. &1 <= B /\
                !c. c IN w
                    ==> product (complex_embeddings k)
                         (\s. (norm(FST(c$1$1) s) pow 2 +
                               norm(FST(c$1$2) s) pow 2 +
                               norm(FST(c$2$1) s) pow 2 +
                               norm(FST(c$2$2) s) pow 2) /
                              norm(FST(ring_matrix_det (adele_ring k) c) s))
                        <= B`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC bnd THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring(k:A ring)) (adele_topology k)
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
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
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC fst_cont THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_ADELE_TOPOLOGY;
                   DIMINDEX_2];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\m:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        (norm(FST(m$1$1) s) pow 2 + norm(FST(m$1$2) s) pow 2 +
         norm(FST(m$2$1) s) pow 2 + norm(FST(m$2$2) s) pow 2) /
        norm(FST(m$1$1) (s:A->complex) * FST(m$2$2) s -
             FST(m$1$2) s * FST(m$2$1) s)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `m:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      STRIP_TAC THEN BETA_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                    `s:A->complex`]
        RING_MATRIX_DET_ADELE_EVAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
               ring_sub; complex_sub];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
      ASM_SIMP_TAC[ARITH];
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; FORALL_RING_MAT2] THEN
      MAP_EVERY X_GEN_TAC [`a:((A->complex)->complex)#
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
      REWRITE_TAC[COMPLEX_NORM_ZERO]]);;

(* A finite local lower bound for a left multiplication by an integral       *)
(* matrix with unit determinant.                                             *)
let ADIC_LOCAL_HEIGHT_MAP_INTEGRAL_LMUL_LE =
  let siegel_prop_lower_real = prove
   (`!z a1 a2 e1 e2 m:real.
          z <= max (a1 * e2) (a2 * e1)
          ==> &0 < z /\ &0 <= a1 /\ a1 <= m /\ &0 <= a2 /\ a2 <= m /\
              &0 <= e1 /\ e1 <= m /\ &0 <= e2 /\ e2 <= m
              ==> z / m pow 2 <= z / (max e1 e2) pow 2`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a1:real`; `m:real`; `e2:real`; `max (e1:real) e2`]
      REAL_LE_MUL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`a2:real`; `m:real`; `e1:real`; `max (e1:real) e2`]
      REAL_LE_MUL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 < max (e1:real) e2` ASSUME_TAC THENL
     [ASM_CASES_TAC `max (e1:real) e2 = &0` THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      UNDISCH_TAC `(a2:real) * e1 <= m * max (e1:real) e2` THEN
      UNDISCH_TAC `(a1:real) * e2 <= m * max (e1:real) e2` THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC) in
  let siegel_prop_lower_step = prove
   (`!R (v:B->real) (x:B^2^2) (y:B^2^2).
          (!a b. a IN ring_carrier R /\ b IN ring_carrier R
                 ==> v(ring_mul R a b) = v a * v b) /\
          (!a b. a IN ring_carrier R /\ b IN ring_carrier R
                 ==> v(ring_add R a b) <= max (v a) (v b)) /\
          (!a b. a IN ring_carrier R /\ b IN ring_carrier R
                 ==> v(ring_sub R a b) <= max (v a) (v b)) /\
          (!a. &0 <= v a) /\
          ring_matrix R x /\ ring_matrix R y /\
          v(x$1$1) <= &1 /\ v(x$1$2) <= &1 /\
          v(x$2$1) <= &1 /\ v(x$2$2) <= &1 /\
          v(ring_matrix_det R x) = &1 /\ &0 < v(ring_matrix_det R y)
          ==> v(ring_matrix_det R y) /
              (max (max (v(y$1$1)) (v(y$1$2)))
                   (max (v(y$2$1)) (v(y$2$2)))) pow 2 <=
              v(ring_matrix_det R (ring_matrix_mul R x y)) /
              (max (v((ring_matrix_mul R x y)$2$1))
                   (v((ring_matrix_mul R x y)$2$2))) pow 2`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:B`; `d:B`;
                         `a':B`; `b':B`; `c':B`; `d':B`] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_MAT2]) THEN
    SUBGOAL_THEN
     `ring_add R (ring_mul R a a') (ring_mul R b c') IN ring_carrier R /\
      ring_add R (ring_mul R a b') (ring_mul R b d') IN ring_carrier R /\
      ring_add R (ring_mul R c a') (ring_mul R d c') IN ring_carrier R /\
      ring_add R (ring_mul R c b') (ring_mul R d d') IN ring_carrier (R:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(v:B->real)(ring_matrix_det R
        (ring_matrix_mul R (ring_mat2 a b c d) (ring_mat2 a' b' c' d'))) <=
      max (v((ring_matrix_mul R (ring_mat2 a b c d)
               (ring_mat2 a' b' c' d'))$1$1) *
           v((ring_matrix_mul R (ring_mat2 a b c d)
               (ring_mat2 a' b' c' d'))$2$2))
          (v((ring_matrix_mul R (ring_mat2 a b c d)
               (ring_mat2 a' b' c' d'))$1$2) *
           v((ring_matrix_mul R (ring_mat2 a b c d)
               (ring_mat2 a' b' c' d'))$2$1))`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT;
                   RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL] THEN
      FIRST_ASSUM(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `(y:real) = z ==> (x:real) <= y ==> x <= z`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(v:B->real)(ring_matrix_det R
        (ring_matrix_mul R (ring_mat2 a b c d) (ring_mat2 a' b' c' d'))) =
      v(ring_matrix_det R (ring_mat2 a' b' c' d'))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MAT2; RING_MATRIX_DET;
                   REAL_MUL_LID];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP siegel_prop_lower_real) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `!s t z1 z2:B.
        s IN ring_carrier R /\ t IN ring_carrier R /\
        z1 IN ring_carrier R /\ z2 IN ring_carrier R /\
        (v:B->real) s <= &1 /\ v t <= &1
        ==> v(ring_add R (ring_mul R s z1) (ring_mul R t z2)) <=
            max (v z1) (v z2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `max ((v:B->real)(ring_mul R s z1)) (v(ring_mul R t z2))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `(y1:real) <= x1 /\ (y2:real) <= x2 ==> max y1 y2 <= max x1 x2`) THEN
      CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC(REAL_ARITH
       `(e:real) <= max p r ==> e <= max (max p q) (max r s)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `(e:real) <= max q s ==> e <= max (max p q) (max r s)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(r:A ring) P R (f:B->(num->A->bool)#(num->A->bool)->bool)
       (x:B^2^2) (y:B^2^2).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          ring_homomorphism(R,fraction_ring(adic_completion_ring r P)) f /\
          ring_matrix R x /\ ring_matrix R y /\
          adic_completion_abs r P (f(x$1$1)) <= &1 /\
          adic_completion_abs r P (f(x$1$2)) <= &1 /\
          adic_completion_abs r P (f(x$2$1)) <= &1 /\
          adic_completion_abs r P (f(x$2$2)) <= &1 /\
          adic_completion_abs r P (f(ring_matrix_det R x)) = &1 /\
          ~(f(ring_matrix_det R y) =
            ring_0(fraction_ring(adic_completion_ring r P)))
          ==> adic_completion_abs r P (f(ring_matrix_det R y)) /
              (max (max (adic_completion_abs r P (f(y$1$1)))
                        (adic_completion_abs r P (f(y$1$2))))
                   (max (adic_completion_abs r P (f(y$2$1)))
                        (adic_completion_abs r P (f(y$2$2))))) pow 2
              <= adic_local_height r P
                  (ring_matrix_map f (ring_matrix_mul R x y))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`;
                   `fraction_ring(adic_completion_ring (r:A ring) P)`;
                   `f:B->(num->A->bool)#(num->A->bool)->bool`;
                   `x:B^2^2`; `y:B^2^2`] RING_MATRIX_MAP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[adic_local_height] THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (r:A ring) P)`;
      `adic_completion_abs (r:A ring) P`;
      `ring_matrix_map (f:B->(num->A->bool)#(num->A->bool)->bool)
        (x:B^2^2)`;
      `ring_matrix_map (f:B->(num->A->bool)#(num->A->bool)->bool)
        (y:B^2^2)`]
     siegel_prop_lower_step) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
                 ISPECL [`R:B ring`;
                         `fraction_ring(adic_completion_ring (r:A ring) P)`]
                  RING_MATRIX_DET_MAP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; ADIC_COMPLETION_ABS_POS;
                 ADIC_COMPLETION_ABS_ADD_LE] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO] THEN
      MATCH_MP_TAC REAL_ZPOW_LT THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN NO_TAC;
      REWRITE_TAC[ring_sub] THEN REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ADIC_COMPLETION_ABS_ADD_LE o
        lhand o snd) THEN
      ASM_SIMP_TAC[RING_NEG; ADIC_COMPLETION_ABS_NEG]]);;

(* A matrix in the adelic level zero has integral entries and a unit         *)
(* determinant at each nonzero prime.                                        *)
let ADELIC_LEVEL_ZERO_ADIC_ABS_BOUNDS = prove
 (`!(k:A ring)
    (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) P.
        number_field k /\
        x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
        prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> adic_completion_abs (ring_of_integers k) P (SND(x$1$1) P) <= &1 /\
            adic_completion_abs (ring_of_integers k) P (SND(x$1$2) P) <= &1 /\
            adic_completion_abs (ring_of_integers k) P (SND(x$2$1) P) <= &1 /\
            adic_completion_abs (ring_of_integers k) P (SND(x$2$2) P) <= &1 /\
            adic_completion_abs (ring_of_integers k) P
             (SND(ring_matrix_det (adele_ring k) x) P) = &1`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`x11:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `x12:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `x21:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `x22:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `P:A->bool`] THEN
  REWRITE_TAC[adelic_level_zero; finite_level_zero; IN_ELIM_THM;
              MATRIX_LAMBDA_SND_RING_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `ring_carrier(ring_of_integers(k:A ring))`;
    `P:A->bool`;
    `ring_mat2 (SND(x11:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
               (SND(x12:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
               (SND(x21:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
               (SND(x22:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`]
   FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS) THEN
  ASM_SIMP_TAC[RING_MAT2_COMPONENT; DEDEKIND_RING_OF_INTEGERS;
               NUMBER_FIELD_PRIME_IDEAL_NORM_NZ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; ADELE_RING_SND_COMPONENTS]);;

(* On a compact set w of GL2(A_k) there is B2 >= 1 such that 1 <= B2 times   *)
(* the finite part of the adelic height of x c, for x in the level zero and  *)
(* c in w.                                                                   *)
let ADELIC_HEIGHT_FINITE_PART_COMPACT_BOUND =
  let siegel_prop_det_ultra = prove
   (`!(r:A ring) P a b c d.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          d IN ring_carrier(fraction_ring(adic_completion_ring r P))
          ==> adic_completion_abs r P
               (ring_sub (fraction_ring(adic_completion_ring r P))
                 (ring_mul (fraction_ring(adic_completion_ring r P)) a d)
                 (ring_mul (fraction_ring(adic_completion_ring r P)) b c)) <=
              max (adic_completion_abs r P a * adic_completion_abs r P d)
                  (adic_completion_abs r P b * adic_completion_abs r P c)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ADIC_COMPLETION_ABS_ADD_LE o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(y:real) = z ==> (x:real) <= y ==> x <= z`) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; ADIC_COMPLETION_ABS_NEG; RING_MUL]) in
  let siegel_prop_unit_real = prove
   (`!a b c d:real.
          &0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\
          &0 <= c /\ c <= &1 /\ &0 <= d /\ d <= &1 /\
          &1 <= max (a * d) (b * c)
          ==> &1 / (max (max a b) (max c d)) pow 2 = &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `max (max (a:real) b) (max c d) = &1` SUBST1_TAC THENL
     [MP_TAC(SPECL [`a:real`; `d:real`; `&1:real`] REAL_LE_LMUL) THEN
      MP_TAC(SPECL [`b:real`; `c:real`; `&1:real`] REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_ONE; REAL_DIV_1]]) in
  let siegel_prop_lower_pos = prove
   (`!D a b c d:real.
          &0 < D /\ D <= max (a * d) (b * c) /\
          &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d
          ==> &0 < D / (max (max a b) (max c d)) pow 2`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (m:real) /\ ~(m = &0) ==> &0 < m`) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_LT_SQUARE] THEN
    MP_TAC(ISPECL [`a:real`; `max (max (a:real) b) (max c d)`; `d:real`;
                   `max (max (a:real) b) (max c d)`] REAL_LE_MUL2) THEN
    MP_TAC(ISPECL [`b:real`; `max (max (a:real) b) (max c d)`; `c:real`;
                   `max (max (a:real) b) (max c d)`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC) in
  let siegel_prop_lower_finite = prove
   (`!(r:A ring) a b c d u.
          dedekind_domain r /\
          (!P. prime_ideal r P /\ ~(P = {ring_0 r})
               ==> ~(ideal_norm r P = 0)) /\
          a IN ring_carrier(finite_adele_ring r) /\
          b IN ring_carrier(finite_adele_ring r) /\
          c IN ring_carrier(finite_adele_ring r) /\
          d IN ring_carrier(finite_adele_ring r) /\
          ring_unit (finite_adele_ring r) u /\
          (!P. prime_ideal r P /\ ~(P = {ring_0 r})
               ==> ring_sub (fraction_ring(adic_completion_ring r P))
                    (ring_mul (fraction_ring(adic_completion_ring r P))
                      (a P) (d P))
                    (ring_mul (fraction_ring(adic_completion_ring r P))
                      (b P) (c P)) =
                   u P)
          ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                          ~(adic_completion_abs r P (u P) /
                            (max (max (adic_completion_abs r P (a P))
                                      (adic_completion_abs r P (b P)))
                                 (max (adic_completion_abs r P (c P))
                                      (adic_completion_abs r P (d P)))) pow 2 =
                            &1)}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> MP_TAC(CONJUNCT2(REWRITE_RULE
        [FINITE_ADELE_RING; IN_ELIM_THM] (ASSUME t))))
     [`(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`;
      `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`;
      `(c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`;
      `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`] THEN
    REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; GSYM DISJ_ASSOC] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (r:A ring) P` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P = {ring_0(r:A ring)}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `(p1 /\ p2 /\ p3 /\ p4 /\ p5 ==> q)
      ==> ~q ==> ~p1 \/ ~p2 \/ ~p3 \/ ~p4 \/ ~p5`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(ideal_norm (r:A ring) P = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `adic_completion_abs r P
       ((u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) = &1`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ADIC_COMPLETION_ABS_FINITE_ADELE;
                   FINITE_IDELE_COMPONENT_NONZERO; INT_NEG_0; REAL_ZPOW_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC siegel_prop_unit_real THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_POS;
                 ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
      `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
      `(c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
      `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
     siegel_prop_det_ultra) THEN
    ASM_SIMP_TAC[FINITE_ADELE_COMPONENT_IN_CARRIER]) in
  let siegel_prop_lower_finite_gl2 = prove
   (`!(k:A ring)
      (c:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\
          c IN group_carrier(general_linear_group(adele_ring k))
          ==> FINITE
               {P | prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0(ring_of_integers k)}) /\
                    ~(adic_completion_abs (ring_of_integers k) P
                       (SND(ring_matrix_det (adele_ring k) c) P) /
                      (max (max (adic_completion_abs (ring_of_integers k) P
                                  (SND(c$1$1) P))
                                (adic_completion_abs (ring_of_integers k) P
                                  (SND(c$1$2) P)))
                           (max (adic_completion_abs (ring_of_integers k) P
                                  (SND(c$2$1) P))
                                (adic_completion_abs (ring_of_integers k) P
                                  (SND(c$2$2) P)))) pow 2 = &1)}`,
    GEN_TAC THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`q11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
    MATCH_MP_TAC siegel_prop_lower_finite THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_PRIME_IDEAL_NORM_NZ;
                 ADELE_RING_CARRIER_SND;
                 ADELE_RING_UNIT_SND; ADELE_RING_SND_COMPONENTS; ETA_AX]) in
  let siegel_prop_product_le = prove
   (`!(s:B->bool) (f:B->real) (g:B->real).
          FINITE {x | x IN s /\ ~(g x = &1)} /\
          FINITE {x | x IN s /\ ~(f x = &1)} /\
          (!x. x IN s ==> &0 < g x /\ g x <= f x)
          ==> &0 < product s g /\ product s g <= product s f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?t:B->bool. FINITE t /\ t SUBSET s /\
                  (!x. x IN s /\ ~(x IN t) ==> (g:B->real) x = &1 /\
                    (f:B->real) x = &1)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC
       `{x | x IN s /\ ~((g:B->real) x = &1)} UNION
        {x | x IN s /\ ~((f:B->real) x = &1)}` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `product s (g:B->real) = product t g /\
      product s (f:B->real) = product t f`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN s` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN s` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[REAL_LT_IMP_LE]]]) in
  let siegel_prop_lower_pos_gl2 = prove
   (`!(k:A ring) (c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) P.
          number_field k /\
          c IN group_carrier(general_linear_group(adele_ring k)) /\
          prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k)})
          ==> &0 < adic_completion_abs (ring_of_integers k) P
               (SND(ring_matrix_det (adele_ring k) c) P) /
              (max (max (adic_completion_abs (ring_of_integers k) P
                          (SND(c$1$1) P))
                        (adic_completion_abs (ring_of_integers k) P
                          (SND(c$1$2) P)))
                   (max (adic_completion_abs (ring_of_integers k) P
                          (SND(c$2$1) P))
                        (adic_completion_abs (ring_of_integers k) P
                          (SND(c$2$2) P))))
              pow 2`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`q11:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q12:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q21:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q22:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `P:A->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k)
       (ring_matrix_det (adele_ring (k:A ring)) (ring_mat2 q11 q12 q21 q22))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_mat2 q11 q12 q21 q22 IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC siegel_prop_lower_pos THEN
    REWRITE_TAC[ADIC_COMPLETION_ABS_POS] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO; IDELE_SND_COMPONENT_NONZERO]
       THEN
      MATCH_MP_TAC REAL_ZPOW_LT THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; NUMBER_FIELD_PRIME_IDEAL_NORM_NZ];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; ADELE_RING_SND_COMPONENTS] THEN
      MATCH_MP_TAC siegel_prop_det_ultra THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   NUMBER_FIELD_PRIME_IDEAL_NORM_NZ] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC FINITE_ADELE_COMPONENT_IN_CARRIER THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ADELE_RING_CARRIER_SND]]) in
  let siegel_prop_finite_lower = prove
   (`!(k:A ring) (c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\
          c IN group_carrier(general_linear_group(adele_ring k))
          ==> ?e. &0 < e /\
                  !x. x IN adelic_level_zero k (ring_carrier(ring_of_integers
                    k))
                      ==> e <= product {P | prime_ideal (ring_of_integers k) P
                        /\
                                            ~(P = {ring_0(ring_of_integers k)})}
                               (\P. adic_local_height (ring_of_integers k) P
                                     (lambda i j.
                                        SND((ring_matrix_mul (adele_ring k)
                                              x c)$i$j) P))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      siegel_prop_lower_finite_gl2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC
     `product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                    ~(P = {ring_0(ring_of_integers k)})}
       (\P. adic_completion_abs (ring_of_integers k) P
         (SND(ring_matrix_det (adele_ring k) (c:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) P) /
        (max (max (adic_completion_abs (ring_of_integers k) P (SND(c$1$1) P))
                  (adic_completion_abs (ring_of_integers k) P (SND(c$1$2) P)))
             (max (adic_completion_abs (ring_of_integers k) P (SND(c$2$1) P))
                  (adic_completion_abs (ring_of_integers k) P
                    (SND(c$2$2) P))))
        pow 2)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\
               ~(P = {ring_0(ring_of_integers k)})}`;
        `\P. adic_completion_abs (ring_of_integers k) P
         (SND(ring_matrix_det (adele_ring k) (c:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) P) /
        (max (max (adic_completion_abs (ring_of_integers k) P (SND(c$1$1) P))
                  (adic_completion_abs (ring_of_integers k) P (SND(c$1$2) P)))
             (max (adic_completion_abs (ring_of_integers k) P (SND(c$2$1) P))
                  (adic_completion_abs (ring_of_integers k) P
                    (SND(c$2$2) P))))
        pow 2`;
        `\P. adic_completion_abs (ring_of_integers k) P
         (SND(ring_matrix_det (adele_ring k) (c:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) P) /
        (max (max (adic_completion_abs (ring_of_integers k) P (SND(c$1$1) P))
                  (adic_completion_abs (ring_of_integers k) P (SND(c$1$2) P)))
             (max (adic_completion_abs (ring_of_integers k) P (SND(c$2$1) P))
                  (adic_completion_abs (ring_of_integers k) P
                    (SND(c$2$2) P))))
        pow 2`]
       siegel_prop_product_le) THEN
      BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC; REAL_LE_REFL] THEN
      ASM_SIMP_TAC[siegel_prop_lower_pos_gl2];
      ALL_TAC] THEN
    X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
         THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_matrix (adele_ring k) (c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_unit (adele_ring k) (ring_matrix_det (adele_ring (k:A ring)) c) /\
      x IN group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        adelic_level_zero k (ring_carrier(ring_of_integers (k:A ring)))` THEN
      UNDISCH_TAC
       `(c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      SIMP_TAC[adelic_level_zero; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) c IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring)):
         ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0(ring_of_integers k)})}`;
      `\P. adic_local_height (ring_of_integers k) P
            (lambda i j.
              SND((ring_matrix_mul (adele_ring k)
                    (x:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                    (c:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                   $i$j) P)`;
      `\P. adic_completion_abs (ring_of_integers k) P
         (SND(ring_matrix_det (adele_ring k) (c:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) P) /
        (max (max (adic_completion_abs (ring_of_integers k) P (SND(c$1$1) P))
                  (adic_completion_abs (ring_of_integers k) P (SND(c$1$2) P)))
             (max (adic_completion_abs (ring_of_integers k) P (SND(c$2$1) P))
                  (adic_completion_abs (ring_of_integers k) P
                    (SND(c$2$2) P))))
        pow 2`]
     siegel_prop_product_le) THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC ADELIC_HEIGHT_ADIC_LOCAL_FINITE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[siegel_prop_lower_pos_gl2] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `P:A->bool`]
      ADELIC_LEVEL_ZERO_ADIC_ABS_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(adele_ring k,
                        fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
       (\z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND z (P:A->bool))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\z:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND z (P:A->bool))
             =
        (\a. a P) o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `finite_adele_ring(ring_of_integers(k:A ring))` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT] THEN
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `P:A->bool`; `adele_ring(k:A ring)`;
      `\z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND z (P:A->bool)`;
      `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     ADIC_LOCAL_HEIGHT_MAP_INTEGRAL_LMUL_LE) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_PRIME_IDEAL_NORM_NZ;
                   IDELE_SND_COMPONENT_NONZERO];
      REWRITE_TAC[ring_matrix_map] THEN BETA_TAC THEN SIMP_TAC[]]) in
  let siegel_prop_inv_step = prove
   (`!(e:real) (f:real) (b:real).
          &0 < e /\ e <= f /\ inv e <= b ==> &1 <= max (&1) b * f`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv e * (e:real)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      ASM_REAL_ARITH_TAC]) in
  let siegel_prop_fin_rmul =
    let pick pat th =
      if can (term_match [] pat) (concl th) then th
      else failwith "pick" in
    prove
     (`!(k:A ring)
         (g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
            number_field k /\
            g IN group_carrier(general_linear_group(adele_ring k)) /\
            u IN adelic_level_zero k (ring_carrier(ring_of_integers k))
            ==> product {P | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0(ring_of_integers k)})}
                 (\P. adic_local_height (ring_of_integers k) P
                       (lambda i j.
                          SND((ring_matrix_mul (adele_ring k) g u)$i$j) P)) =
                product {P | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0(ring_of_integers k)})}
                 (\P. adic_local_height (ring_of_integers k) P
                       (lambda i j. SND(g$i$j) P))`,
     (GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
      MAP_EVERY X_GEN_TAC
       [`g11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
      STRIP_TAC) THEN
     (FIRST_X_ASSUM(MP_TAC o
        REWRITE_RULE[adelic_level_zero;
                     finite_level_zero; IN_ELIM_THM;
                         MATRIX_LAMBDA_SND_RING_MAT2;
                     MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] o
        pick `x IN adelic_level_zero (k:A ring) n`) THEN
      STRIP_TAC) THEN
     (FIRST_ASSUM(ASSUME_TAC o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS)))
            THEN
     (FIRST_X_ASSUM(MP_TAC o
        REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] o
        pick `ring_mat2 a b c d IN
                   group_carrier(general_linear_group(adele_ring(k:A ring)))`)
                       THEN
      STRIP_TAC) THEN
     (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2]) THEN
     (REWRITE_TAC[MATRIX_LAMBDA_SND_MAT2; RING_MAT2_COMPONENT]) THEN
     (MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
     (MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t;
                                         `P:A->bool`]
                                             ADELE_RING_SND_IN_CARRIER))
       [`g11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `P:A->bool`] NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
     (FIRST_X_ASSUM(MP_TAC o
        SPECL [`ring_carrier(ring_of_integers(k:A ring))`; `P:A->bool`]) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC) THEN
     (ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS] THEN
      MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_INTEGRAL_RMUL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS])) in
  prove
   (`!(k:A ring) (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool).
          number_field k /\
          compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                     w
          ==> ?B2. &1 <= B2 /\
                   !x c. x IN adelic_level_zero k
                                (ring_carrier(ring_of_integers k)) /\
                         c IN w
                         ==> &1 <= B2 *
                              product {P | prime_ideal (ring_of_integers k) P /\
                                           ~(P = {ring_0(ring_of_integers k)})}
                               (\P. adic_local_height (ring_of_integers k) P
                                     (lambda i j.
                                        SND((ring_matrix_mul (adele_ring k)
                                              x c)$i$j) P))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` siegel_prop_finite_lower) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real`
      (LABEL_TAC "e") o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [compact_in]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (ASSUME_TAC o REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET])
     (MP_TAC o SPEC
       `IMAGE (\c:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
                 left_coset (general_linear_group(adele_ring(k:A ring))) c
                  (adelic_level_zero k (ring_carrier(ring_of_integers k))))
              w`)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN BETA_TAC THEN
        X_GEN_TAC `c:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL
         [`general_linear_group(adele_ring(k:A ring))
            :((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
          `general_linear_topology (adele_ring(k:A ring)) (adele_topology k)
            :((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
          `c:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
          `adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))`]
         OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER] THEN
          MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
          MP_TAC(MATCH_MP TOPOLOGICAL_RING_ADELE_RING
            (ASSUME `number_field(k:A ring)`)) THEN
          REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
          SIMP_TAC[]];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN BETA_TAC THEN
        X_GEN_TAC `c:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
        DISCH_TAC THEN
        EXISTS_TAC `c:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
        ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
        EXISTS_TAC `group_id(general_linear_group(adele_ring(k:A ring)))
                     :(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
                         THEN
        ASM_SIMP_TAC[GROUP_MUL_RID;
                     REWRITE_RULE[subgroup_of] ADELIC_LEVEL_ZERO_SUBGROUP]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `vs:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov0")))) THEN
    MP_TAC(ISPECL
     [`\c:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         left_coset (general_linear_group(adele_ring(k:A ring))) c
          (adelic_level_zero k (ring_carrier(ring_of_integers k)))`;
      `w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `vs:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)->bool`]
     FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    REMOVE_THEN "cov0" (LABEL_TAC "cov" o REWRITE_RULE[GENERAL_LINEAR_GROUP] o
      REWRITE_RULE[LEFT_COSET_AS_IMAGE; IN_IMAGE] o BETA_RULE o
      REWRITE_RULE[SUBSET; UNIONS_IMAGE; IN_ELIM_THM]) THEN
    MP_TAC(ISPECL
     [`\c:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         inv(e c:real)`;
      `cs:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
     UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "b")) THEN
    EXISTS_TAC `max (&1) (b:real)` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `c:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC
     `c:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ci:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `u:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
          (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring))) /\
      (ci:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k)) /\
      (u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
        ADELIC_LEVEL_ZERO_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
        (x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        (ring_matrix_mul (adele_ring k) ci
          (u:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
      ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) x ci) u`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring))
          :((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ci:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `u:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL_ASSOC) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_matrix_mul (adele_ring k)
        (x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        (ci:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
      `u:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      siegel_prop_fin_rmul) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring))
          :((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ci:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "e" (MP_TAC o SPEC
     `ci:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "b" (MP_TAC o SPEC
     `ci:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC siegel_prop_inv_step THEN
    EXISTS_TAC `(e:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real) ci` THEN
    ASM_SIMP_TAC[]);;

(* The adelic height of y times a central scalar, for y in the level zero,   *)
(* is the archimedean height of its archimedean part.                        *)
let ADELIC_HEIGHT_LEVEL_ZERO_MUL_SCALAR =
  let siegel_prop_level_zero_height_1 = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) P.
          number_field k /\
          x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
          prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k)})
          ==> adic_local_height (ring_of_integers k) P
               (lambda i j. SND(x$i$j) P) = &1`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`x11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `x12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `x21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `x22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `P:A->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_mat2 (x11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) x12 x21 x22`;
      `P:A->bool`] ADELIC_LEVEL_ZERO_ADIC_ABS_BOUNDS) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (x11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) x12 x21 x22 IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    MP_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[subgroup_of; SUBSET]
                      ADELIC_LEVEL_ZERO_SUBGROUP];
      ALL_TAC] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    REWRITE_TAC[MATRIX_LAMBDA_SND_MAT2; RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_EQ_1 THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_PRIME_IDEAL_NORM_NZ;
                 ADELE_RING_SND_IN_CARRIER] THEN
    FIRST_X_ASSUM(MP_TAC o check (can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_matrix_det")) o concl)) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; ADELE_RING_SND_COMPONENTS]) in
  prove
   (`!(k:A ring)
      (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z.
          number_field k /\
          y IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
          ring_unit (adele_ring k) z
          ==> adelic_height k
               (ring_matrix_mul (adele_ring k) y
                 (ring_matrix_scalar (adele_ring k) z)) =
              arch_height k (ring_matrix_map FST y)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[subgroup_of; SUBSET]
                      ADELIC_LEVEL_ZERO_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (ring_matrix_scalar (adele_ring k) z) =
      ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
      UNDISCH_TAC
       `(y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_unit];
      ALL_TAC] THEN
    MP_TAC(CONJUNCT2(MATCH_MP ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL
      (ASSUME `number_field(k:A ring)`))) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[adelic_height; arch_height] THEN
    MATCH_MP_TAC(prove
     (`!a b c:real. a = b /\ c = &1 ==> a * c = b`, SIMP_TAC[REAL_MUL_RID]))
       THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
      MATCH_MP_TAC PRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC siegel_prop_level_zero_height_1 THEN ASM_REWRITE_TAC[]]);;

let GLOBAL_POINTS_COMPACT_ARCH_HEIGHT_UPPER_TRIANGULAR_SCALAR =
  let siegel_prop_main_real = prove
   (`!(b1:real) (b2:real) (ax:real) (ap:real) (fp:real) (hh:real).
          &1 <= b1 /\ &1 <= b2 /\ ax <= b1 * ap /\ b1 * b2 < ax /\
          &1 <= b2 * fp /\ b1 * b2 < hh
          ==> &1 < (ap * fp) * hh`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `b2 < (ap:real)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`b2:real`; `ap:real`; `b1:real`] REAL_LT_LMUL_EQ) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (fp:real)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`&0:real`; `fp:real`; `b2:real`] REAL_LT_LMUL_EQ) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `b2 * fp < ap * (fp:real)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 * &1 <= b1 * (b2:real)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 * &1 < (ap * fp) * (hh:real)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]) in
  let siegel_prop_arch_part_pos = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k
          ==> &0 <= product (complex_embeddings k)
                     (\s. arch_local_height (lambda i j. FST(x$i$j) s))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; arch_local_height] THEN
    REPEAT STRIP_TAC THEN
    SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LE_ADD; REAL_LE_POW_2]) in
  let siegel_prop_arch_height_fst = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          arch_height k (ring_matrix_map FST x) =
          product (complex_embeddings k)
           (\s. arch_local_height (lambda i j. FST(x$i$j) s))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[arch_height] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT]) in
  let siegel_prop_arch_upper = prove
   (`!(k:A ring)
      (w:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
      (b1:real)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\
          (!c. c IN w
               ==> product (complex_embeddings k)
                    (\s. (norm(FST(c$1$1) s) pow 2 +
                          norm(FST(c$1$2) s) pow 2 +
                          norm(FST(c$2$1) s) pow 2 +
                          norm(FST(c$2$2) s) pow 2) /
                         norm(FST(ring_matrix_det (adele_ring k) c) s))
                   <= b1) /\
          x IN group_carrier(general_linear_group(adele_ring k)) /\
          m IN w /\ m IN group_carrier(general_linear_group(adele_ring k))
          ==> arch_height k (ring_matrix_map FST x) <=
              b1 * product (complex_embeddings k)
                    (\s. arch_local_height
                          (lambda i j.
                             FST((ring_matrix_mul (adele_ring k) x m)$i$j) s))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[siegel_prop_arch_height_fst] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     PRODUCT_ARCH_LOCAL_HEIGHT_LE_RMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(prove
     (`!a t p b:real. t <= b /\ &0 <= p ==> a <= t * p ==> a <= b * p`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `t * p:real` THEN ASM_SIMP_TAC[REAL_LE_RMUL])) THEN
    ASM_SIMP_TAC[siegel_prop_arch_part_pos]) in
  let siegel_prop_group_step = prove
   (`!(G:B group) x q y s.
          x IN group_carrier G /\ q IN group_carrier G /\
          y IN group_carrier G /\ s IN group_carrier G
          ==> group_mul G x
               (group_mul G (group_mul G (group_mul G (group_inv G x) q) y) s) =
              group_mul G q (group_mul G y s)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    MP_TAC(ISPECL [`G:B group`; `x:B`; `group_inv G (x:B)`;
                   `group_mul G q (group_mul G y (s:B))`] GROUP_MUL_ASSOC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
  prove
   (`!(k:A ring)
     (w:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool).
          number_field k /\
          compact_in
           (general_linear_topology (adele_ring k) (adele_topology k)) w
          ==> ?t. !x y (q:A^2^2) z.
                x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
                y IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
                t < arch_height k (ring_matrix_map FST x) /\
                t < arch_height k (ring_matrix_map FST y) /\
                q IN group_carrier(general_linear_group k) /\
                ring_unit (adele_ring k) z /\
                ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k)) x)
                     (ring_matrix_map (adele_map k) q)) y)
                 (ring_matrix_scalar (adele_ring k) z) IN w
                ==> q$2$1 = ring_0 k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      ARCH_TRANS_FACTOR_COMPACT_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      ADELIC_HEIGHT_FINITE_PART_COMPACT_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o
      REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] o
      CONJUNCT1 o GEN_REWRITE_RULE I [compact_in]) THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_ADELE_MAP];
      ALL_TAC] THEN
    EXISTS_TAC `b1 * b2:real` THEN
    MAP_EVERY X_GEN_TAC
     [`x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `q:A^2^2`;
      `z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `(q:A^2^2)$2$1 = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring))) /\
      (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
        ADELIC_LEVEL_ZERO_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map k) (q:A^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o ISPEC `q:A^2^2` o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
        MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar (adele_ring k)
        (z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `adele_ring(k:A ring)` (INST_TYPE [`:2`,`:N`]
        SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP)) THEN
      REWRITE_TAC[normal_subgroup_of; subgroup_of; SUBSET; FORALL_IN_GSPEC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (ring_matrix_scalar (adele_ring k) z) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring))
          :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ring_matrix_scalar (adele_ring k)
          (z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] GROUP_MUL)
            THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        m IN w /\
        ring_matrix_mul (adele_ring k)
         (ring_matrix_map (adele_map k) (q:A^2^2))
         (ring_matrix_mul (adele_ring k) y
           (ring_matrix_scalar (adele_ring k) z)) =
        ring_matrix_mul (adele_ring k) x m`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC
       `ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k))
               (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
             (ring_matrix_map (adele_map k) (q:A^2^2)))
           (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
         (ring_matrix_scalar (adele_ring k) z)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring))
          :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ring_matrix_map (adele_map k) (q:A^2^2)`;
        `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ring_matrix_scalar (adele_ring k)
          (z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       siegel_prop_group_step) THEN
      ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `w:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `b1:real`;
      `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     siegel_prop_arch_upper) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `q:A^2^2`;
      `ring_matrix_mul (adele_ring k)
        (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        (ring_matrix_scalar (adele_ring k) z)`]
     ADELIC_HEIGHT_GLOBAL_POINTS_MUL_MUL_LE_1) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ADELIC_HEIGHT_LEVEL_ZERO_MUL_SCALAR] THEN
    REWRITE_TAC[adelic_height; GSYM REAL_NOT_LT] THEN
    REWRITE_TAC[TAUT `~p ==> F <=> p`] THEN
    MATCH_MP_TAC(SPECL
     [`b1:real`; `b2:real`;
      `arch_height k (ring_matrix_map FST
        (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`]
     siegel_prop_main_real) THEN
    ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The height floor HF. The route steps: A1 rank-2 Minkowski for the ring of *)
(* integers, A2 the archimedean floor, A3 the finite piece bound, A4 the     *)
(* finite reduction, A5 the height floor; with their generic lemmas.         *)
(* ------------------------------------------------------------------------- *)

(* A1 (ANT-local re-proof): for an integral basis w (n elements) and an      *)
(* enumeration e of the complex embeddings of k, abs(det(Re(e i (w j)) +     *)
(* Im(e i (w j)))) = sqrt(abs(disc k)).                                      *)
let NUMBER_FIELD_DISCRIMINANT_RE_IM_DET =
  let cx_hom = prove
   (`ring_homomorphism(real_ring,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES;
                SUBSET_UNIV; IN_UNIV; CX_ADD; CX_MUL; CX_NEG])
  (* Re z + Im z = a z + b cnj z for a = (1 - ii) / 2 and b = (1 + ii) / 2; *)
  (* sums with two delta terms; the entries of B conj(B) = I below.          *)
  and reim = prove
   (`!z. (Cx(&1 / &2) * (Cx(&1) - ii)) * z +
         (Cx(&1 / &2) * (Cx(&1) + ii)) * cnj z =
         Cx(Re z + Im z)`,
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; complex_mul; RE; IM; RE_CX; IM_CX;
                RE_II; IM_II; RE_SUB; IM_SUB; RE_CNJ; IM_CNJ] THEN
    REAL_ARITH_TAC)
  and vsum_delta2 = prove
   (`!s i i' a b (X:K->complex).
          FINITE s /\ i IN s /\ i' IN s
          ==> vsum s (\l. ((if l = i then a else Cx(&0)) +
                           (if l = i' then b else Cx(&0))) * X l) =
              a * X i + b * X i'`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum s (\l:K. (if l = i then a * X i else vec 0) +
                    (if l = i' then b * (X:K->complex) i' else vec 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN BINOP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
      ASM_SIMP_TAC[VSUM_ADD; VSUM_DELTA]])
  and bb = prove
   (`!P Q. (Cx(&1 / &2) * (Cx(&1) - ii)) *
           ((if P then cnj(Cx(&1 / &2) * (Cx(&1) - ii)) else Cx(&0)) +
            (if Q then cnj(Cx(&1 / &2) * (Cx(&1) + ii)) else Cx(&0))) +
           (Cx(&1 / &2) * (Cx(&1) + ii)) *
           ((if Q then cnj(Cx(&1 / &2) * (Cx(&1) - ii)) else Cx(&0)) +
            (if P then cnj(Cx(&1 / &2) * (Cx(&1) + ii)) else Cx(&0))) =
           if P then Cx(&1) else Cx(&0)`,
    REWRITE_TAC[CNJ_MUL; CNJ_SUB; CNJ_ADD; CNJ_CX; CNJ_II] THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `P:bool` THEN ASM_CASES_TAC `Q:bool` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_RING) in
  (* |det(Re M + Im M)| = |det M| when conjugation permutes the rows of M    *)
  (* by an involution p: Cx(Re M + Im M) = B M with B conj(B) = I for        *)
  (* B i l = a [l = i] + b [l = p i].                                        *)
  let det_reim = prove
   (`!s (p:K->K) (M:K->K->complex).
          FINITE s /\ (!i. i IN s ==> p i IN s /\ p(p i) = i) /\
          (!i j. i IN s /\ j IN s ==> M (p i) j = cnj(M i j))
          ==> norm(ring_det complex_ring s (\i j. Cx(Re(M i j) + Im(M i j)))) =
              norm(ring_det complex_ring s M)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `B = \i l:K. (if l = i then Cx(&1 / &2) * (Cx(&1) - ii)
                             else Cx(&0)) +
                            (if l = p i then Cx(&1 / &2) * (Cx(&1) + ii)
                             else Cx(&0))` THEN
    SUBGOAL_THEN
     `!X:K->complex i. i IN s
          ==> vsum s (\l. B i l * X l) =
              (Cx(&1 / &2) * (Cx(&1) - ii)) * X i +
              (Cx(&1 / &2) * (Cx(&1) + ii)) * X((p:K->K) i)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN
      MATCH_MP_TAC vsum_delta2 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_det complex_ring s (\i j:K. Cx(Re(M i j) + Im(M i j))) =
      ring_mul complex_ring (ring_det complex_ring s B)
        (ring_det complex_ring s M)`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_DET_MUL o rand o snd) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_DET_EQ THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN
      REWRITE_TAC[reim];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_RING `x:real = &1 ==> x * y = y`) THEN
    SUBGOAL_THEN
     `ring_mul complex_ring (ring_det complex_ring s B)
        (ring_det complex_ring s (\i l:K. cnj(B i l))) = Cx(&1)`
    MP_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_DET_MUL o lhand o snd) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`complex_ring`; `s:K->bool`] RING_DET_I) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_DET_EQ THEN
      MAP_EVERY X_GEN_TAC [`i:K`; `l:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[CNJ_ADD; CNJ_CX; MESON[]
       `!b x y. cnj(if b then x else y) = if b then cnj x else cnj y`] THEN
      ASM_SIMP_TAC[] THEN SUBST1_TAC(ISPECL [`i:K`; `l:K`] EQ_SYM_EQ) THEN
      REWRITE_TAC[bb];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `cnj`; `s:K->bool`;
                   `B:K->K->complex`] RING_DET_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_POS; REAL_POW_ONE; ARITH_EQ]) in
  (* For an enumeration e of E and an integral basis w, the real matrix      *)
  (* Re(e_i(w_j)) + Im(e_i(w_j)) has |det| = sqrt|d_K|.                      *)
  let det_disc = prove
   (`!k n w (e:num->A->complex).
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
          (!i. i < n ==> e i IN complex_embeddings k) /\
          (!i j. i < n /\ j < n /\ e i = e j ==> i = j) /\
          (!g. g IN complex_embeddings k ==> ?i. i < n /\ e i = g)
          ==> abs(ring_det real_ring {i | i < n}
                    (\i j. Re(e i (w j)) + Im(e i (w j)))) =
              sqrt(abs(real_of_int(number_field_discriminant k)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?p. !i. i < n
              ==> p i < n /\
                  (e:num->A->complex)(p i) =
                  RESTRICTION (ring_carrier k) (cnj o e i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_CX] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`real_ring`; `complex_ring`; `Cx`; `{i:num | i < n}`;
      `\i j. Re((e:num->A->complex) i ((w:num->A) j)) + Im(e i (w j))`]
      RING_DET_HOMOMORPHISM)) THEN
    REWRITE_TAC[cx_hom; REAL_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG_LT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`{i:num | i < n}`; `p:num->num`;
      `\i j. (e:num->A->complex) i ((w:num->A) j)`] det_reim)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ];
        ASM_SIMP_TAC[RESTRICTION; o_THM]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(GSYM SQRT_UNIQUE) THEN REWRITE_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_POW; GSYM COMPLEX_NORM_CX] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS THEN
    ASM_REWRITE_TAC[]) in
  det_disc;;

(* A1 (ANT-local re-proof): for a complex embedding g, Re + Im of g(x) * z   *)
(* is linear over the integers: for x the sum of the integer multiples a i   *)
(* of w i (i in s), it is the sum of real_of_int(a i) * (Re(g(w i) * z) +    *)
(* Im(g(w i) * z)).                                                          *)
let COMPLEX_EMBEDDING_INT_COMBINATION_RE_IM_MUL = prove
 (`!k (g:A->complex) s (a:K->int) w z.
        g IN complex_embeddings k /\ FINITE s /\
        (!i. i IN s ==> w i IN ring_carrier k)
        ==> Re(g(ring_sum k s (\i. ring_mul k (ring_of_int k (a i)) (w i))) *
               z) +
            Im(g(ring_sum k s (\i. ring_mul k (ring_of_int k (a i)) (w i))) *
               z) =
            sum s (\i. real_of_int(a i) * (Re(g(w i) * z) + Im(g(w i) * z)))`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `g(ring_sum k s (\i. ring_mul k (ring_of_int k (a i)) ((w:K->A) i))) =
    vsum s (\i. Cx(real_of_int(a i)) * (g:A->complex)(w i))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; RING_MUL;
                   RING_OF_INT]) THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_INT;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_RING_CLAUSES];
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; RE_VSUM; IM_VSUM;
                 GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX; IM_MUL_CX; GSYM SUM_ADD;
                 REAL_ADD_LDISTRIB]]);;

(* A1 (ANT-local re-proof): the real 2n x 2n block lower triangular matrix   *)
(* with diagonal blocks E, E and lower left block X has determinant (det E)  *)
(* pow 2.                                                                    *)
let RING_DET_REAL_BLOCK_LOWER_TRIANGULAR_SQUARE = prove
 (`!n (E:num->num->real) (X:num->num->real).
        ring_det real_ring {i | i < 2 * n}
          (\i j. if i < n then if j < n then E i j else &0
                 else if j < n then X (i - n) j else E (i - n) (j - n)) =
        ring_det real_ring {i | i < n} E pow 2`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{i:num | i < 2 * n} = {i | i < n} UNION IMAGE (\i. n + i) {i | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN ASM_CASES_TAC `m < (n:num)` THEN
    ASM_REWRITE_TAC[] THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `m - n:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_BLOCK_TRIANGULAR o
    lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; REAL_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT s (IMAGE (f:A->B) t) <=> !x. x IN t ==> ~(f x IN s)`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `!m n:num. m + n < m <=> F`];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RING_DET_REINDEX; FINITE_NUMSEG_LT; EQ_ADD_LCANCEL] THEN
  REWRITE_TAC[ARITH_RULE `!m n:num. (m + n < m <=> F) /\ (m + n) - m = n`;
              ETA_AX; REAL_RING_CLAUSES; REAL_POW_2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

(* A1 (ANT-local re-proof): the Minkowski linear forms theorem for the 2n    *)
(* forms of that block matrix: if det E is nonzero, c1 i and c2 i are        *)
(* positive and (det E) pow 2 <= product c1 * product c2, there are integer  *)
(* vectors x and y, not both 0, with abs(E x) <= c1 and abs(X x + E y) <= c2 *)
(* in each row.                                                              *)
let MINKOWSKI_LINEAR_FORMS_BLOCK_LOWER_TRIANGULAR = prove
 (`!n (E:num->num->real) (X:num->num->real) (c1:num->real) (c2:num->real).
        ~(n = 0) /\ ~(ring_det real_ring {i | i < n} E = &0) /\
        (!i. i < n ==> &0 < c1 i /\ &0 < c2 i) /\
        ring_det real_ring {i | i < n} E pow 2 <=
        product {i | i < n} c1 * product {i | i < n} c2
        ==> ?x y:num->int.
              ~(!j. j < n ==> x j = &0 /\ y j = &0) /\
              !i. i < n
                  ==> abs(sum {j | j < n} (\j. E i j * real_of_int(x j)))
                      <= c1 i /\
                      abs(sum {j | j < n} (\j. X i j * real_of_int(x j)) +
                          sum {j | j < n} (\j. E i j * real_of_int(y j)))
                      <= c2 i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f:num->real. sum {i:num | i < 2 * n} f =
       sum {i | i < n} f + sum {i | i < n} (\i. f(n + i))) /\
    (!f:num->real. product {i:num | i < 2 * n} f =
       product {i | i < n} f * product {i | i < n} (\i. f(n + i)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{i:num | i < 2 * n} = {i | i < n} UNION IMAGE (\i. n + i) {i | i < n} /\
      DISJOINT {i:num | i < n} (IMAGE (\i. n + i) {i | i < n})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE
       `DISJOINT s (IMAGE (f:num->num) t) <=> !x. x IN t ==> ~(f x IN s)`] THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
      X_GEN_TAC `m:num` THEN ASM_CASES_TAC `m < (n:num)` THEN
      ASM_REWRITE_TAC[] THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `m - n:num` THEN ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_ARITH_TAC];
      ASM_SIMP_TAC[SUM_UNION; PRODUCT_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT;
                   SUM_IMAGE; PRODUCT_IMAGE; EQ_ADD_LCANCEL; o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(f:num->real) g. product {i:num | i < n} (\i. if i < n then f i else g i)
                       = product {i | i < n} f) /\
    (!(f:num->real) g (z:num->int).
        sum {i:num | i < n}
            (\i. (if i < n then f i else g i) * real_of_int(z i))
        = sum {i | i < n} (\i. f i * real_of_int(z i)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ; MATCH_MP_TAC SUM_EQ] THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < 2 * n}`;
    `\i j. if i < (n:num) then if j < n then (E:num->num->real) i j else &0
           else if j < n then (X:num->num->real) (i - n) j
           else E (i - n) (j - n)`;
    `\i. if i < (n:num) then (c1:num->real) i else (c2:num->real) (i - n)`]
   MINKOWSKI_LINEAR_FORMS) THEN
  REWRITE_TAC[RING_DET_REAL_BLOCK_LOWER_TRIANGULAR_SQUARE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_POW_EQ_0; ARITH_EQ;
                REAL_ABS_POW; REAL_POW2_ABS] THEN
    ASM_REWRITE_TAC[ETA_AX;
      ARITH_RULE `!m i:num. (m + i < m <=> F) /\ (m + i) - m = i`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `i - n:num`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->int` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC)
       (LABEL_TAC "bd")))) THEN
    MAP_EVERY EXISTS_TAC [`z:num->int`; `\j:num. (z:num->int) (n + j)`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      ASM_CASES_TAC `m0 < (n:num)` THENL
       [EXISTS_TAC `m0:num` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `m0 - n:num` THEN
        SUBGOAL_THEN `(n:num) + (m0 - n) = m0` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(i:num) < 2 * n /\ n + i < 2 * n` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REMOVE_THEN "bd" (fun th ->
        MP_TAC(SPEC `n + i:num` th) THEN MP_TAC(SPEC `i:num` th)) THEN
      ASM_REWRITE_TAC[ETA_AX; REAL_MUL_LZERO; SUM_0; REAL_ADD_RID;
        ARITH_RULE `!m i:num. (m + i < m <=> F) /\ (m + i) - m = i`] THEN
      SIMP_TAC[]]]);;

(* A1, rank-2 Minkowski for the ring of integers, indexed by an integral     *)
(* basis w and an enumeration e of the complex embeddings: if c1 i and c2 i  *)
(* are positive and abs(disc k) <= product c1 * product c2, there are        *)
(* integers p and q of k, not both 0, with abs(Re(e i p) + Im(e i p)) <= c1  *)
(* i and abs(Re(e i p * z i + e i q) + Im(e i p * z i + e i q)) <= c2 i for  *)
(* every i < n.                                                              *)
let NUMBER_FIELD_MINKOWSKI_LINEAR_FORMS_PAIR_INDEXED =
  let bounds = prove
 (`!k (g:A->complex) n (w:num->A) (x:num->int) (y:num->int) (z:complex)
     (p:A) (q:A) (c:real) (d:real).
        g IN complex_embeddings k /\ (!j. j < n ==> w j IN ring_carrier k) /\
        p = ring_sum k {j | j < n}
              (\j. ring_mul k (ring_of_int k (x j)) (w j)) /\
        q = ring_sum k {j | j < n}
              (\j. ring_mul k (ring_of_int k (y j)) (w j)) /\
        abs(sum {j | j < n} (\j. (Re(g(w j)) + Im(g(w j))) * real_of_int(x j)))
        <= c /\
        abs(sum {j | j < n}
                (\j. (Re(g(w j) * z) + Im(g(w j) * z)) * real_of_int(x j)) +
            sum {j | j < n} (\j. (Re(g(w j)) + Im(g(w j))) * real_of_int(y j)))
        <= d
        ==> abs(Re(g p) + Im(g p)) <= c /\
            abs(Re(g p * z + g q) + Im(g p * z + g q)) <= d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)))) THEN
  SUBGOAL_THEN
   `!(a:num->int) (u:complex).
      Re((g:A->complex)(ring_sum k {j:num | j < n}
           (\j. ring_mul k (ring_of_int k (a j)) ((w:num->A) j))) * u) +
      Im(g(ring_sum k {j:num | j < n}
           (\j. ring_mul k (ring_of_int k (a j)) (w j))) * u) =
      sum {j:num | j < n}
          (\j. (Re(g(w j) * u) + Im(g(w j) * u)) * real_of_int(a j))`
  (fun th -> MP_TAC(SPECL [`y:num->int`; `Cx(&1)`] th) THEN
             MP_TAC(SPECL [`x:num->int`; `z:complex`] th) THEN
             MP_TAC(SPECL [`x:num->int`; `Cx(&1)`] th)) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `{j:num | j < n}`;
                   `a:num->int`; `w:num->A`; `u:complex`]
      COMPLEX_EMBEDDING_INT_COMBINATION_RE_IM_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[REAL_MUL_SYM];
    REWRITE_TAC[COMPLEX_MUL_RID; RE_ADD; IM_ADD] THEN
    MATCH_ACCEPT_TAC(REAL_ARITH
     `(t1:real) = s1 ==> (r2:real) + i2 = s2 ==> (r3:real) + i3 = s3 ==>
      abs(s1:real) <= (c:real) /\ abs((s2:real) + s3) <= (d:real)
      ==> abs t1 <= c /\ abs((r2 + r3) + (i2 + i3)) <= d`)]) in
  prove
 (`!k n (w:num->A) (e:num->A->complex) (z:num->complex) (c1:num->real)
     (c2:num->real).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        (!i. i < n ==> e i IN complex_embeddings k) /\
        (!i j. i < n /\ j < n /\ e i = e j ==> i = j) /\
        (!g. g IN complex_embeddings k ==> ?i. i < n /\ e i = g) /\
        (!i. i < n ==> &0 < c1 i /\ &0 < c2 i) /\
        abs(real_of_int(number_field_discriminant k)) <=
        product {i | i < n} c1 * product {i | i < n} c2
        ==> ?p q. p IN ring_carrier(ring_of_integers k) /\
                  q IN ring_carrier(ring_of_integers k) /\
                  ~(p = ring_0 k /\ q = ring_0 k) /\
                  !i. i < n
                      ==> abs(Re(e i p) + Im(e i p)) <= c1 i /\
                          abs(Re(e i p * z i + e i q) +
                              Im(e i p * z i + e i q)) <= c2 i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ring_sum (ring_of_integers k) {i | i < n}
          (\i. ring_mul k (ring_of_int k (y i)) ((w:num->A) i)) =
        ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (y i)) (w i))`
  (LABEL_TAC "rs") THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_RING_OF_INTEGERS THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_SUBRING_MUL; RING_OF_INTEGERS_SUBRING;
                 RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `e:num->A->complex`]
    NUMBER_FIELD_DISCRIMINANT_RE_IM_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`;
    `\i j. Re((e:num->A->complex) i ((w:num->A) j)) + Im(e i (w j))`;
    `\i j. Re((e:num->A->complex) i ((w:num->A) j) * (z:num->complex) i) +
           Im(e i (w j) * z i)`;
    `c1:num->real`; `c2:num->real`]
   MINKOWSKI_LINEAR_FORMS_BLOCK_LOWER_TRIANGULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
      ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      UNDISCH_TAC `!g. g IN complex_embeddings k
                       ==> ?i. i < n /\ (e:num->A->complex) i = g` THEN
      MESON_TAC[ARITH_RULE `!i n:num. i < n ==> ~(n = 0)`];
      MATCH_MP_TAC(REAL_ARITH `!x:real. &0 < abs x ==> ~(x = &0)`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      REWRITE_TAC[GSYM REAL_ABS_NZ; REAL_OF_INT_CLAUSES] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO];
      ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_ABS_POS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->int` (X_CHOOSE_THEN `y:num->int`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sum k {j:num | j < n}
      (\j. ring_mul k (ring_of_int k ((x:num->int) j)) ((w:num->A) j))`;
    `ring_sum k {j:num | j < n}
      (\j. ring_mul k (ring_of_int k ((y:num->int) j)) ((w:num->A) j))`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "rs" (fun th -> REWRITE_TAC[GSYM th; RING_SUM]);
    USE_THEN "rs" (fun th -> REWRITE_TAC[GSYM th; RING_SUM]);
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:num->int` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [free_basis]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:num->int` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "bd" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC bounds THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `n:num`; `w:num->A`; `x:num->int`; `y:num->int`] THEN
    ASM_SIMP_TAC[]]);;

(* A1, rank-2 Minkowski for the ring of integers over the complex            *)
(* embeddings: for any b and positive c1 and c2 with abs(disc k) <= product  *)
(* c1 * product c2, there are integers p and q of k, not both 0, with        *)
(* abs(Re(g p) + Im(g p)) <= c1 g and abs(Re(g p * b g + g q) + Im(g p * b g *)
(* + g q)) <= c2 g at every complex embedding g.                             *)
let NUMBER_FIELD_MINKOWSKI_LINEAR_FORMS_PAIR = prove
 (`!k (b:(A->complex)->complex) (c1:(A->complex)->real)
     (c2:(A->complex)->real).
        number_field k /\
        (!g. g IN complex_embeddings k ==> &0 < c1 g /\ &0 < c2 g) /\
        abs(real_of_int(number_field_discriminant k)) <=
        product (complex_embeddings k) c1 * product (complex_embeddings k) c2
        ==> ?p q. p IN ring_carrier(ring_of_integers k) /\
                  q IN ring_carrier(ring_of_integers k) /\
                  ~(p = ring_0 k /\ q = ring_0 k) /\
                  !g. g IN complex_embeddings k
                      ==> abs(Re(g p) + Im(g p)) <= c1 g /\
                          abs(Re(g p * b g + g q) + Im(g p * b g + g q))
                          <= c2 g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j) /\
    (!g. g IN complex_embeddings k ==> ?i. i < n /\ e i = g) /\
    IMAGE e {i:num | i < n} = complex_embeddings k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:(A->complex)->real. product (complex_embeddings k) f =
      product {i:num | i < n} (\i. f((e:num->A->complex) i))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`e:num->A->complex`; `f:(A->complex)->real`;
                                `{i:num | i < n}`] PRODUCT_IMAGE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `e:num->A->complex`;
                 `\i. (b:(A->complex)->complex)((e:num->A->complex) i)`;
                 `\i. (c1:(A->complex)->real)((e:num->A->complex) i)`;
                 `\i. (c2:(A->complex)->real)((e:num->A->complex) i)`]
    NUMBER_FIELD_MINKOWSKI_LINEAR_FORMS_PAIR_INDEXED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i. i < n /\ (e:num->A->complex) i = g` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[]);;

(* If abs(Re z + Im z) <= c and abs(Re(cnj z) + Im(cnj z)) <= c then norm z  *)
(* pow 2 <= c pow 2.                                                         *)
let COMPLEX_NORM_POW_2_RE_IM_CNJ_LE = prove
 (`!(z:complex) (c:real).
        abs(Re z + Im z) <= c /\ abs(Re(cnj z) + Im(cnj z)) <= c
        ==> norm z pow 2 <= c pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RE_CNJ; IM_CNJ; COMPLEX_SQNORM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`2:num`; `abs(Re(z:complex) + Im z)`; `c:real`]
    REAL_POW_LE2) THEN
  MP_TAC(ISPECL [`2:num`; `abs(Re(z:complex) + --Im z)`; `c:real`]
    REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; REAL_POW2_ABS] THEN REAL_ARITH_TAC);;

(* A2 at one complex embedding s: if p and q satisfy the Minkowski bounds    *)
(* scaled by sqrt(norm(b22 g) / norm(b11 g)) and its inverse at every        *)
(* complex embedding g (b11, b12, b22 infinite adeles, b11 s and b22 s       *)
(* nonzero), then norm(s p * b11 s) pow 2 + norm(s p * b12 s + s q * b22 s)  *)
(* pow 2 <= (&2 * r0 pow 2) * norm(b11 s * b22 s).                           *)
let INFINITE_ADELE_BOREL_ROW_BOUND_AT =
  let balanced = prove
   (`!(x:real) (y:real) (u:real) (v:real) (a:real).
          &0 < u /\ &0 < v /\ x <= a * v / u /\ y <= a * u / v
          ==> x * u pow 2 + y * v pow 2 <= &2 * a * u * v`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((a:real) * v / u) * u pow 2 = a * u * v /\
                  ((a:real) * u / v) * v pow 2 = a * u * v`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN UNDISCH_TAC `&0 < (u:real)` THEN
      UNDISCH_TAC `&0 < (v:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x:real`; `(a:real) * v / u`; `(u:real) pow 2`]
      REAL_LE_RMUL) THEN
    MP_TAC(ISPECL [`y:real`; `(a:real) * u / v`; `(v:real) pow 2`]
      REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC) in
  prove
 (`!(k:A ring) (s:A->complex) (p:A) (q:A) (b11:(A->complex)->complex)
     (b12:(A->complex)->complex) (b22:(A->complex)->complex) (r0:real).
        s IN complex_embeddings k /\ p IN ring_carrier k /\
        q IN ring_carrier k /\
        b11 IN ring_carrier(infinite_adele_ring k) /\
        b12 IN ring_carrier(infinite_adele_ring k) /\
        b22 IN ring_carrier(infinite_adele_ring k) /\
        ~(b11 s = Cx(&0)) /\ ~(b22 s = Cx(&0)) /\
        (!g. g IN complex_embeddings k
             ==> abs(Re(g p) + Im(g p)) <=
                 r0 * sqrt(norm(b22 g) / norm(b11 g)) /\
                 abs(Re(g p * b12 g / b22 g + g q) +
                     Im(g p * b12 g / b22 g + g q)) <=
                 r0 * sqrt(norm(b11 g) / norm(b22 g)))
        ==> norm(s p * b11 s) pow 2 + norm(s p * b12 s + s q * b22 s) pow 2
            <= (&2 * r0 pow 2) * norm(b11 s * b22 s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `RESTRICTION (ring_carrier k) (cnj o (s:A->complex))` th) THEN
    MP_TAC(SPEC `s:A->complex` th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; RESTRICTION; o_THM;
               COMPLEX_NORM_CNJ] THEN
  REWRITE_TAC[GSYM CNJ_DIV; GSYM CNJ_MUL; GSYM CNJ_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  REMOVE_THEN "c1" (fun c1 -> REMOVE_THEN "s1" (fun s1 ->
    MP_TAC(MATCH_MP COMPLEX_NORM_POW_2_RE_IM_CNJ_LE (CONJ s1 c1)))) THEN
  REMOVE_THEN "c2" (fun c2 -> REMOVE_THEN "s2" (fun s2 ->
    MP_TAC(MATCH_MP COMPLEX_NORM_POW_2_RE_IM_CNJ_LE (CONJ s2 c2)))) THEN
  ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; REAL_LE_DIV; NORM_POS_LE] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:A->complex) p * (b12:(A->complex)->complex) s +
    (s:A->complex) q * (b22:(A->complex)->complex) s =
    ((s:A->complex) p * b12 s / b22 s + s q) * b22 s`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~((b22:(A->complex)->complex) s = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  MP_TAC(ISPECL
   [`norm((s:A->complex) p) pow 2`;
    `norm((s:A->complex) p * (b12:(A->complex)->complex) s /
          (b22:(A->complex)->complex) s + s q) pow 2`;
    `norm((b11:(A->complex)->complex) s)`;
    `norm((b22:(A->complex)->complex) s)`; `(r0:real) pow 2`]
   balanced) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN REAL_ARITH_TAC);;

(* A2: there is r > 0 such that for every upper triangular b in GL2 of the   *)
(* infinite adeles (bij = b$i$j) some integers p and q of k, not both 0,     *)
(* give norm(s p * b11 s) pow 2 + norm(s p * b12 s + s q * b22 s) pow 2 <= r *)
(* * norm(b11 s * b22 s) at every complex embedding s.                       *)
let NUMBER_FIELD_INFINITE_ADELE_BOREL_ROW_BOUND =
  let sqrt_ratio = prove
   (`!(u:real) (v:real) (a:real).
          &0 < u /\ &0 < v
          ==> (a * sqrt(v / u)) * (a * sqrt(u / v)) = a pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `sqrt((v:real) / u) * sqrt(u / v) = &1` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM SQRT_MUL; REAL_LE_DIV; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `(v:real) / u * u / v = &1` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < (u:real)` THEN UNDISCH_TAC `&0 < (v:real)` THEN
        CONV_TAC REAL_FIELD;
        REWRITE_TAC[SQRT_1]];
      CONV_TAC REAL_RING]) in
  prove
(`!k:A ring.
        number_field k
        ==> ?r. &0 < r /\
                !b:((A->complex)->complex)^2^2.
                  b IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                  b$2$1 = ring_0(infinite_adele_ring k)
                  ==> ?p q. p IN ring_carrier(ring_of_integers k) /\
                            q IN ring_carrier(ring_of_integers k) /\
                            ~(p = ring_0 k /\ q = ring_0 k) /\
                            !s. s IN complex_embeddings k
                                ==> norm(s p * (b$1$1) s) pow 2 +
                                    norm(s p * (b$1$2) s + s q * (b$2$2) s)
                                    pow 2 <= r * norm((b$1$1) s * (b$2$2) s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `r0 = max (&1) (abs(real_of_int(number_field_discriminant(k:A ring))))` THEN
  SUBGOAL_THEN `&1 <= (r0:real) /\ &0 < r0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= CARD(complex_embeddings(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1; CARD_EQ_0; COMPLEX_EMBEDDINGS_NONEMPTY;
                 FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  EXISTS_TAC `&2 * (r0:real) pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`b11:(A->complex)->complex`; `b12:(A->complex)->complex`;
    `b21:(A->complex)->complex`; `b22:(A->complex)->complex`] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `b21:(A->complex)->complex = ring_0(infinite_adele_ring k)`
   SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings k
        ==> ~((b11:(A->complex)->complex) s = Cx(&0)) /\
            ~((b22:(A->complex)->complex) s = Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_INFINITE_ADELE]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL] THEN
    SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; COMPLEX_ENTIRE;
             DE_MORGAN_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\s:A->complex. (b12:(A->complex)->complex) s /
                    (b22:(A->complex)->complex) s`;
    `\s:A->complex. (r0:real) * sqrt(norm((b22:(A->complex)->complex) s) /
                                     norm((b11:(A->complex)->complex) s))`;
    `\s:A->complex. (r0:real) * sqrt(norm((b11:(A->complex)->complex) s) /
                                     norm((b22:(A->complex)->complex) s))`]
   NUMBER_FIELD_MINKOWSKI_LINEAR_FORMS_PAIR) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[COMPLEX_NORM_NZ];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product (complex_embeddings k) (\s:A->complex. (r0:real) pow 2)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS; REAL_POW_POW] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r0:real` THEN
      CONJ_TAC THENL [EXPAND_TAC "r0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `1 <= CARD(complex_embeddings(k:A ring))` THEN ARITH_TAC;
      ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_COMPLEX_EMBEDDINGS] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC PRODUCT_EQ THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC sqrt_ratio THEN
      ASM_SIMP_TAC[COMPLEX_NORM_NZ]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_BOREL_ROW_BOUND_AT THEN
  EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* If &0 < r, &0 <= t, &0 < d and d <= r * n then t / r <= (t * n) / d.      *)
let REAL_DIV_LE_MUL_DIV_BOUND = prove
 (`!(t:real) (n:real) (d:real) (r:real).
        &0 < r /\ &0 <= t /\ &0 < d /\ d <= r * n
        ==> t / r <= (t * n) / d`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(t:real) / r * (r * n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < (r:real)` THEN
    CONV_TAC REAL_FIELD]);;

(* A2: if the bottom row (x * b11, x * b12 + y * b22) of mat2 a b x y times  *)
(* the upper triangular mat2 b11 b12 0 b22 has squared norm at most r *      *)
(* norm(b11 * b22), then the archimedean local height of that product is at  *)
(* least norm(a * y - b * x) / r.                                            *)
let ARCH_LOCAL_HEIGHT_UPPER_ROW_LOWER_BOUND = prove
 (`!(a:complex) (b:complex) (x:complex) (y:complex) (b11:complex)
     (b12:complex) (b22:complex) (r:real).
        &0 < r /\ ~(b11 = Cx(&0)) /\ ~(b22 = Cx(&0)) /\
        norm(x * b11) pow 2 + norm(x * b12 + y * b22) pow 2
        <= r * norm(b11 * b22)
        ==> norm(a * y - b * x) / r <=
            arch_local_height
             (ring_mat2 (a * b11) (a * b12 + b * b22)
                        (x * b11) (x * b12 + y * b22))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARCH_LOCAL_HEIGHT_MAT2] THEN
  SUBGOAL_THEN
   `(a * b11) * (x * b12 + y * b22) - (a * b12 + b * b22) * (x * b11) =
    (a * y - b * x) * (b11 * b22:complex)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; REWRITE_TAC[COMPLEX_NORM_MUL]] THEN
  ASM_CASES_TAC `x:complex = Cx(&0) /\ y = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_SUB_REFL;
                    COMPLEX_NORM_0; real_div; REAL_MUL_LZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_DIV_LE_MUL_DIV_BOUND THEN
  ASM_REWRITE_TAC[NORM_POS_LE; GSYM COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC(MESON[REAL_POW_LT; REAL_LE_POW_2;
    REAL_ARITH `!c d:real. &0 < c /\ &0 <= d ==> &0 < c + d /\ &0 < d + c`]
   `!u v:real. &0 < u \/ &0 < v ==> &0 < u pow 2 + v pow 2`) THEN
  REWRITE_TAC[COMPLEX_NORM_NZ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD);;

(* For g in GL2 of the adeles and u in the adelic maximal compact, the       *)
(* product over the complex embeddings of the archimedean local heights of g *)
(* u equals that of g.                                                       *)
let PRODUCT_ARCH_LOCAL_HEIGHT_MUL_MAXIMAL_COMPACT =
  let arch_rmul = prove
   (`!(m:complex^2^2) (c:complex^2^2).
          complex_row_isometry c
          ==> arch_local_height(ring_matrix_mul complex_ring m c) =
              arch_local_height m`,
    REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             ARCH_LOCAL_HEIGHT_MAT2] THEN
    MATCH_MP_TAC ARCH_LOCAL_HEIGHT_MAT2_ISOMETRY_RMUL THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
          number_field k /\
          g IN group_carrier(general_linear_group(adele_ring k)) /\
          u IN adelic_maximal_compact k
          ==> product (complex_embeddings k)
               (\s. arch_local_height
                     (lambda i j.
                        FST((ring_matrix_mul (adele_ring k) g u)$i$j) s)) =
              product (complex_embeddings k)
               (\s. arch_local_height (lambda i j. FST(g$i$j) s))`,
    REWRITE_TAC[adelic_maximal_compact; adelic_level_zero;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         (lambda i j. FST(m$i$j) (s:A->complex)):complex^2^2 =
         ring_matrix_map
          (\x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
             FST x s) m`
     (fun th -> REWRITE_TAC[th]) THENL
     [SIMP_TAC[ring_matrix_map]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `complex_ring`;
      `\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         FST x (s:A->complex)`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     RING_MATRIX_MAP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC arch_rmul THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex` o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[ring_matrix_map]);;

(* A2, the archimedean floor: there is r > 0 such that for every x in GL2 of *)
(* the adeles some integers p and q of k, not both 0, give product           *)
(* norm(s(det g)) <= r * product of the archimedean local heights of g x     *)
(* (products over the complex embeddings s) for every g in GL2(k) with       *)
(* bottom row (p,q).                                                         *)
let NUMBER_FIELD_ARCH_HEIGHT_GLOBAL_ROW_FLOOR =
  let borel_at = prove
 (`!(k:A ring) (g:A^2^2)
    (b:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
    (s:A->complex).
     number_field k /\ g IN group_carrier(general_linear_group k) /\
     b IN group_carrier(general_linear_group(adele_ring k)) /\
     b$2$1 = ring_0(adele_ring k) /\ s IN complex_embeddings k
     ==> ~(FST(b$1$1) s = Cx(&0)) /\ ~(FST(b$2$2) s = Cx(&0)) /\
         s(ring_matrix_det k g) = s(g$1$1) * s(g$2$2) - s(g$1$2) * s(g$2$1) /\
         (lambda i j. FST((ring_matrix_mul (adele_ring k)
                            (ring_matrix_map (adele_map k) g) b)$i$j) s)
         :complex^2^2 =
         ring_mat2 (s(g$1$1) * FST(b$1$1) s)
                   (s(g$1$1) * FST(b$1$2) s + s(g$1$2) * FST(b$2$2) s)
                   (s(g$2$1) * FST(b$1$1) s)
                   (s(g$2$1) * FST(b$1$2) s + s(g$2$2) * FST(b$2$2) s)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`g11:A`; `g12:A`; `g21:A`; `g22:A`;
    `b11:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `b12:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `b21:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `b22:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `s:A->complex`] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
              RING_MATRIX_DET_MAT2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (s:A->complex)`
   (fun th -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th) THEN
              ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THENL
   [UNDISCH_TAC `(s:A->complex) IN complex_embeddings (k:A ring)` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier k
          ==> adele_map k z IN ring_carrier(adele_ring k) /\
              FST(adele_map k z) s = s z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[adele_map; infinite_adele_map; RESTRICTION; FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(FST(b11:((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                    s = Cx(&0)) /\
                ~(FST(b22:((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                    s = Cx(&0))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM COMPLEX_ENTIRE] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_matrix_det (adele_ring k)
        (ring_mat2 b11 b12 (ring_0(adele_ring(k:A ring))) b22)`;
      `s:A->complex`] IDELE_FST_COMPONENT_NONZERO) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL;
                 ADELE_RING_FST_COMPONENTS; COMPLEX_MUL_RZERO;
                 COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MUL; COMPLEX_RING_CLAUSES;
               COMPLEX_RING_SUB; IN_UNIV;
               RING_MATRIX_MAP_MAT2;
               RING_MATRIX_MUL_MAT2; RING_0; MATRIX_LAMBDA_FST_MAT2;
               RING_MAT2_COMPONENT; ADELE_RING_FST_COMPONENTS;
               COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]) in
  prove
 (`!k:A ring.
     number_field k
     ==> ?r. &0 < r /\
             !x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
               x IN group_carrier(general_linear_group(adele_ring k))
               ==> ?p q. p IN ring_carrier(ring_of_integers k) /\
                         q IN ring_carrier(ring_of_integers k) /\
                         ~(p = ring_0 k /\ q = ring_0 k) /\
                         !g:A^2^2.
                           g IN group_carrier(general_linear_group k) /\
                           g$2$1 = p /\ g$2$2 = q
                           ==> product (complex_embeddings k)
                                (\s. norm(s(ring_matrix_det k g))) <=
                               r * product (complex_embeddings k)
                                (\s. arch_local_height
                                  (lambda i j.
                                    FST((ring_matrix_mul (adele_ring k)
                                     (ring_matrix_map (adele_map k) g)
                                     x)$i$j) s))`,
  (GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP NUMBER_FIELD_INFINITE_ADELE_BOREL_ROW_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(r0:real) pow CARD(complex_embeddings(k:A ring))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC]) THEN
  (GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP ADELE_GL2_IWASAWA
     (CONJ (ASSUME `number_field(k:A ring)`) th))) THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  (SUBGOAL_THEN
   `ring_matrix_map FST
     (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(infinite_adele_ring(k:A ring))) /\
    (ring_matrix_map FST b)$2$1 = ring_0(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `(b:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
      SIMP_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING];
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
                   adele_ring; PROD_RING; FST]];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_matrix_map FST
     (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A^2^2` THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `ring_matrix_map (adele_map k) (g:A^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:A ring`
      RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    SIMP_TAC[ring_monomorphism]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_matrix_mul (adele_ring(k:A ring))
     (ring_matrix_map (adele_map k) (g:A^2^2))
     (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_matrix_mul (adele_ring(k:A ring))
     (ring_matrix_map (adele_map k) (g:A^2^2))
     (ring_matrix_mul (adele_ring k)
       (b:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (c:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
    ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) g) b) c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_matrix_map (adele_map k) (g:A^2^2) IN
         group_carrier(general_linear_group(adele_ring(k:A ring)))`;
      `(b:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
         group_carrier(general_linear_group(adele_ring(k:A ring)))`;
      `(c:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
         adelic_maximal_compact(k:A ring)`] THEN
    REWRITE_TAC[adelic_maximal_compact; adelic_level_zero;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[]; ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_mul (adele_ring(k:A ring))
      (ring_matrix_map (adele_map k) (g:A^2^2))
      (b:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `c:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   PRODUCT_ARCH_LOCAL_HEIGHT_MUL_MAXIMAL_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  (SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_CONST; GSYM PRODUCT_MUL]) THEN
  (MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC) THEN
  (MP_TAC(ISPECL
   [`k:A ring`; `g:A^2^2`;
    `b:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `s:A->complex`] borel_at) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
  (MP_TAC(ISPECL
   [`(s:A->complex)((g:A^2^2)$1$1)`; `(s:A->complex)((g:A^2^2)$1$2)`;
    `(s:A->complex) p`; `(s:A->complex) q`;
    `FST((b:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1)
         (s:A->complex)`;
    `FST((b:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$2)
         (s:A->complex)`;
    `FST((b:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2)
         (s:A->complex)`;
    `r0:real`] ARCH_LOCAL_HEIGHT_UPPER_ROW_LOWER_BOUND) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC));;

(* A4, the finite reduction: there is a finite set R of finite adele units   *)
(* such that for every x in GL2 of the adeles there are a in R, an upper     *)
(* triangular b in GL2(k) and a finite adele unit s with b (SND x) (scalar   *)
(* s) inv(diag(a,1)) in the finite level-zero subgroup.                      *)
let ADELE_GL2_FINITE_COMPONENT_REDUCTION = prove
 (`!k:A ring.
   number_field k
   ==> ?R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool.
        FINITE R /\
        (!a. a IN R
             ==> ring_unit (finite_adele_ring(ring_of_integers k)) a) /\
        !x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
          x IN group_carrier(general_linear_group(adele_ring k))
          ==> ?(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
               (b:A^2^2)
               (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
                a IN R /\
                b IN group_carrier(general_linear_group k) /\
                b$2$1 = ring_0 k /\
                ring_unit (finite_adele_ring(ring_of_integers k)) s /\
                ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                 (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                  (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                   (ring_matrix_map
                     (finite_adele_map (ring_of_integers k,k) I) b)
                   (ring_matrix_map SND x))
                  (ring_matrix_scalar
                    (finite_adele_ring(ring_of_integers k)) s))
                 (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
                  (ring_mat2 a
                    (ring_0(finite_adele_ring(ring_of_integers k)))
                    (ring_0(finite_adele_ring(ring_of_integers k)))
                    (ring_1(finite_adele_ring(ring_of_integers k)))))
                IN finite_level_zero (ring_of_integers k)
                    (ring_carrier(ring_of_integers k))`,
  (GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ADELE_GL2_ROW_CONTENT_FINITE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
                         ALL_TAC]) THEN
  (X_GEN_TAC `x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC) THEN
  (MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   FINITE_ADELE_GL2_BOREL_SCALAR_DIAG_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ADELICGL2_SND_GL]; ALL_TAC]) THEN
  (REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b:A^2^2`; `s:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `b:A^2^2`;
    `s:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  ASM_REWRITE_TAC[]));;

(* A3, the real inequality of the finite piece bound: D <= max t (inv t) *   *)
(* (D * t / (max X Y) pow 2) for &0 <= D, &0 < t, &0 <= X <= t and &0 <= Y   *)
(* <= &1, with D = &0 when max X Y = &0.                                     *)
let REAL_FLOOR_PIECE_LE = prove
 (`!(D:real) (t:real) (X:real) (Y:real).
    &0 <= D /\ &0 < t /\ &0 <= X /\ X <= t /\ &0 <= Y /\ Y <= &1 /\
    (max X Y = &0 ==> D = &0)
    ==> D <= max t (inv t) * (D * t / (max X Y) pow 2)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(D:real) = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; real_div; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < max (X:real) (Y:real) /\ max X Y <= max (t:real) (&1)`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `max (t:real) (inv t) * t = max t (&1) pow 2`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `(t:real) <= &1` THENL
     [SUBGOAL_THEN `max (t:real) (inv t) = inv t /\ max t (&1) = &1`
       (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(ISPEC `t:real` REAL_INV_1_LE) THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_ONE]];
      SUBGOAL_THEN `max (t:real) (inv t) = t /\ max t (&1) = t`
       (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(ISPEC `t:real` REAL_INV_LE_1) THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_2]]];
    ALL_TAC]) THEN
  (ABBREV_TAC `m = max (X:real) (Y:real)` THEN
  ABBREV_TAC `c = max (t:real) (inv t)` THEN
  SUBGOAL_THEN
   `(c:real) * ((D:real) * (t:real) / (m:real) pow 2) =
    (D * (c * t)) / m pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC));;

(* At a nonzero prime P, the absolute value of the finite adele of an        *)
(* integer of k is at most 1.                                                *)
let ADIC_COMPLETION_ABS_FINITE_ADELE_MAP_INTEGER_LE_1 = prove
 (`!(k:A ring) (P:A->bool) (x:A).
    number_field k /\ prime_ideal (ring_of_integers k) P /\
    ~(P = {ring_0(ring_of_integers k)}) /\
    x IN ring_carrier(ring_of_integers k)
    ==> adic_completion_abs (ring_of_integers k) P
         (finite_adele_map (ring_of_integers k,k) I x P) <= &1`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                 `finite_adele_map (ring_of_integers k,k) (I:A->A) x`]
                ADIC_COMPLETION_ABS_INTEGRAL_LE_1) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEAL_NORM_NZ;
               FINITE_ADELE_MAP_IN_CARRIER] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `x:A`] FINITE_ADELE_MAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[IMAGE_I]));;

(* Over a ring, mat2 a b c d times mat2 t 0 0 1 is mat2 (a * t) b (c * t) d. *)
let RING_MATRIX_MUL_MAT2_DIAG_RIGHT = prove
 (`!(r:B ring) a b c d t.
     a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
     d IN ring_carrier r /\ t IN ring_carrier r
     ==> ring_matrix_mul r (ring_mat2 a b c d)
                           (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)) =
         ring_mat2 (ring_mul r a t) b (ring_mul r c t) d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_RZERO;
               RING_MUL_RID; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL]);;

(* A3, the local det bound at P: for g = mat2 g11 g12 g21 g22 with abs(g21)  *)
(* <= 1 and abs(g22) <= 1, w with entries of absolute value at most 1 and    *)
(* abs(det w) = 1, and t nonzero, abs(det g) <= max abs(t) (inv abs(t)) *    *)
(* the local height of g w diag(t,1).                                        *)
let ADIC_LOCAL_HEIGHT_MAT2_MUL_DIAG_DET_LE =
  let r1 = prove
   (`!(x:real) (a:real) (b:real) (c:real) (d:real).
       &0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\
       &0 <= c /\ c <= &1 /\ &0 <= d /\ d <= &1
       ==> x <= max (a * b) (c * d) ==> x <= &1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `max ((a:real) * b) (c * d)` THEN
    ASM_REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]) in
  let r2 = prove
   (`!(x:real) (t:real). x <= &1 /\ &0 <= t ==> x * t <= t`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]) in
  let r3 = prove
   (`!(x:real) (t:real) (y:real).
       &0 <= x /\ &0 < t /\ &0 <= y
       ==> (max (x * t) y = &0 <=> x = &0 /\ y = &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (x:real) * t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    MP_TAC(SPECL [`x:real`; `t:real`] REAL_ENTIRE) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN ASM_REAL_ARITH_TAC) in
  let core = prove
   (`!(r:A ring) (P:A->bool) a b c d t.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       2 <= ideal_norm r P /\
       a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       d IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       t IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       ~(t = ring_0(fraction_ring(adic_completion_ring r P))) /\
       adic_completion_abs r P c <= &1 /\ adic_completion_abs r P d <= &1
       ==> adic_completion_abs r P
            (ring_sub (fraction_ring(adic_completion_ring r P))
              (ring_mul (fraction_ring(adic_completion_ring r P)) a d)
              (ring_mul (fraction_ring(adic_completion_ring r P)) b c)) <=
           max (adic_completion_abs r P t) (inv(adic_completion_abs r P t)) *
           adic_local_height r P
            (ring_matrix_mul (fraction_ring(adic_completion_ring r P))
              (ring_mat2 a b c d)
              (ring_mat2 t (ring_0(fraction_ring(adic_completion_ring r P)))
                 (ring_0(fraction_ring(adic_completion_ring r P)))
                 (ring_1(fraction_ring(adic_completion_ring r P)))))`,
    (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(ideal_norm (r:A ring) (P:A->bool) = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `2 <= ideal_norm (r:A ring) (P:A->bool)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < adic_completion_abs (r:A ring) (P:A->bool) t`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) <=> &0 <= x /\ ~(x = &0)`;
                   ADIC_COMPLETION_ABS_POS; ADIC_COMPLETION_ABS_EQ_0];
      ALL_TAC]) THEN
    (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAG_RIGHT] THEN
    ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; RING_MUL] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub (r:B ring) (ring_mul r (ring_mul r a t) d)
                          (ring_mul r b (ring_mul r c t)) =
      ring_mul r (ring_sub r (ring_mul r a d) (ring_mul r b c)) t`]) THEN
    (SUBGOAL_THEN
     `ring_sub (fraction_ring(adic_completion_ring (r:A ring) (P:A->bool)))
       (ring_mul (fraction_ring(adic_completion_ring r P)) a d)
       (ring_mul (fraction_ring(adic_completion_ring r P)) b c) IN
      ring_carrier(fraction_ring(adic_completion_ring r P))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REWRITE_RULE[real_div; GSYM REAL_MUL_ASSOC]
                  REAL_FLOOR_PIECE_LE) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_POS; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC r2 THEN ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_POS];
      ALL_TAC]) THEN
    (ASM_SIMP_TAC[r3; ADIC_COMPLETION_ABS_POS] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_EQ_0] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0])) in
  prove
   (`!(r:A ring) (P:A->bool) g11 g12 g21 g22 w11 w12 w21 w22 t.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       2 <= ideal_norm r P /\
       g11 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       g12 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       g21 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       g22 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w11 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w12 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w21 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w22 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       t IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       ~(t = ring_0(fraction_ring(adic_completion_ring r P))) /\
       adic_completion_abs r P g21 <= &1 /\
       adic_completion_abs r P g22 <= &1 /\
       adic_completion_abs r P w11 <= &1 /\
       adic_completion_abs r P w12 <= &1 /\
       adic_completion_abs r P w21 <= &1 /\
       adic_completion_abs r P w22 <= &1 /\
       adic_completion_abs r P
        (ring_sub (fraction_ring(adic_completion_ring r P))
          (ring_mul (fraction_ring(adic_completion_ring r P)) w11 w22)
          (ring_mul (fraction_ring(adic_completion_ring r P)) w12 w21)) = &1
       ==> adic_completion_abs r P
            (ring_sub (fraction_ring(adic_completion_ring r P))
              (ring_mul (fraction_ring(adic_completion_ring r P)) g11 g22)
              (ring_mul (fraction_ring(adic_completion_ring r P)) g12 g21)) <=
           max (adic_completion_abs r P t) (inv(adic_completion_abs r P t)) *
           adic_local_height r P
            (ring_matrix_mul (fraction_ring(adic_completion_ring r P))
              (ring_matrix_mul (fraction_ring(adic_completion_ring r P))
                (ring_mat2 g11 g12 g21 g22) (ring_mat2 w11 w12 w21 w22))
              (ring_mat2 t (ring_0(fraction_ring(adic_completion_ring r P)))
                 (ring_0(fraction_ring(adic_completion_ring r P)))
                 (ring_1(fraction_ring(adic_completion_ring r P)))))`,
    (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(ideal_norm (r:A ring) (P:A->bool) = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `2 <= ideal_norm (r:A ring) (P:A->bool)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
    W(MP_TAC o PART_MATCH (rand o rand) core o rand o snd)) THEN
    (ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN CONJ_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ADIC_COMPLETION_ABS_ADD_LE o
        lhand o snd) THEN
      ASM_SIMP_TAC[RING_MUL; ADIC_COMPLETION_ABS_MUL] THEN
      MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_POS];
      ALL_TAC]) THEN
    (MATCH_MP_TAC(REAL_ARITH `(x:real) = y ==> y <= z ==> x <= z`) THEN
    SUBGOAL_THEN
     `ring_sub (fraction_ring(adic_completion_ring (r:A ring) (P:A->bool)))
        (ring_mul (fraction_ring(adic_completion_ring r P)) g11 g22)
        (ring_mul (fraction_ring(adic_completion_ring r P)) g12 g21) IN
      ring_carrier(fraction_ring(adic_completion_ring r P)) /\
      ring_sub (fraction_ring(adic_completion_ring r P))
        (ring_mul (fraction_ring(adic_completion_ring r P)) w11 w22)
        (ring_mul (fraction_ring(adic_completion_ring r P)) w12 w21) IN
      ring_carrier(fraction_ring(adic_completion_ring r P))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub (r:B ring)
       (ring_mul r (ring_add r (ring_mul r a p) (ring_mul r b q))
                   (ring_add r (ring_mul r c s) (ring_mul r d u)))
       (ring_mul r (ring_add r (ring_mul r a s) (ring_mul r b u))
                   (ring_add r (ring_mul r c p) (ring_mul r d q))) =
      ring_mul r (ring_sub r (ring_mul r a d) (ring_mul r b c))
                 (ring_sub r (ring_mul r p u) (ring_mul r s q))`] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; REAL_MUL_RID]));;

(* A3, the local bound at P: for g in GL2(k) with integral bottom row, kk in *)
(* the finite level-zero subgroup and a finite adele unit a, abs(det g) at P *)
(* <= max abs(a P) (inv abs(a P)) * the local height at P of g kk diag(a,1). *)
let ADIC_COMPLETION_ABS_GLOBAL_DET_LE_LOCAL_HEIGHT = prove
 (`!(k:A ring) (g:A^2^2)
   (kk:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
   (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (P:A->bool).
     number_field k /\ g IN group_carrier(general_linear_group k) /\
     g$2$1 IN ring_carrier(ring_of_integers k) /\
     g$2$2 IN ring_carrier(ring_of_integers k) /\
     kk IN finite_level_zero (ring_of_integers k)
            (ring_carrier(ring_of_integers k)) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) a /\
     prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)})
     ==> adic_completion_abs (ring_of_integers k) P
          (finite_adele_map (ring_of_integers k,k) I
            (ring_matrix_det k g) P) <=
         max (adic_completion_abs (ring_of_integers k) P (a P))
             (inv(adic_completion_abs (ring_of_integers k) P (a P))) *
         adic_local_height (ring_of_integers k) P
          (lambda i j.
            ((ring_matrix_mul (finite_adele_ring(ring_of_integers k))
              (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                (ring_matrix_map
                  (finite_adele_map (ring_of_integers k,k) I) g)
                kk)
              (ring_mat2 a (ring_0(finite_adele_ring(ring_of_integers k)))
                 (ring_0(finite_adele_ring(ring_of_integers k)))
                 (ring_1(finite_adele_ring(ring_of_integers k)))))$i$j) P)`,
  (GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`g11:A`; `g12:A`; `g21:A`; `g22:A`;
    `w11:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `w12:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `w21:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `w22:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `P:A->bool`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; finite_level_zero; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ideal_norm (ring_of_integers(k:A ring)) (P:A->bool) = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_NORM_NZ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= ideal_norm (ring_of_integers(k:A ring)) (P:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(P = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `ring_carrier(ring_of_integers(k:A ring))`;
    `P:A->bool`;
    `ring_mat2 (w11:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
               w12 w21 w22`]
   FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I y IN
              ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_ADELE_MAP_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
      x IN ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))
      ==> x (P:A->bool) IN
          ring_carrier(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring))
                                          (P:A->bool))`;
      `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x (P:A->bool)`;
      `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `P:A->bool`]
   FINITE_IDELE_COMPONENT_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (SUBGOAL_THEN
   `ring_homomorphism((k:A ring),
      fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool)))
     (\x:A. finite_adele_map (ring_of_integers k,k) I x P)`
  (fun th -> ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
             ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                          BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                          RING_MUL]) THENL
   [SUBGOAL_THEN
     `(\x:A. finite_adele_map (ring_of_integers k,k) I x (P:A->bool)) =
      (\a. a P) o finite_adele_map (ring_of_integers(k:A ring),k) I`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `finite_adele_ring(ring_of_integers(k:A ring))` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                 RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT];
    ALL_TAC]) THEN
  (REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA; RING_MATRIX_MAP_MAT2] THEN
  ASM_SIMP_TAC[ISPECL
   [`finite_adele_ring(ring_of_integers(k:A ring))`;
    `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring))
                                        (P:A->bool))`] RING_MATRIX_MAP_MUL;
   RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT; RING_MATRIX_MUL;
   RING_MATRIX_MAT2; RING_0; RING_1; RING_MATRIX_MAP_MAT2;
   FINITE_ADELE_RING_EVAL]) THEN
  (MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_MUL_DIAG_DET_LE THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_FINITE_ADELE_MAP_INTEGER_LE_1; ETA_AX]));;

(* For m in GL2 of the finite adeles of a Dedekind domain whose nonzero      *)
(* primes have nonzero norm, the local height of m at P is 1 for all but     *)
(* finitely many P.                                                          *)
let ADIC_LOCAL_HEIGHT_FINITE_SUPPORT = prove
 (`!(r:A ring) (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
     dedekind_domain r /\
     (!P. prime_ideal r P /\ ~(P = {ring_0 r}) ==> ~(ideal_norm r P = 0)) /\
     m IN group_carrier(general_linear_group(finite_adele_ring r))
     ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                     ~(adic_local_height r P (lambda i j. (m$i$j) P) = &1)}`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA; RING_MATRIX_MAP_MAT2]
    THEN
  MP_TAC(ISPECL
   [`r:A ring`; `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `ring_sub (finite_adele_ring r)
      (ring_mul (finite_adele_ring r)
        (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) d)
      (ring_mul (finite_adele_ring (r:A ring)) b c)`]
   FINITE_ADELE_LOCAL_HEIGHT_FINITE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_MUL]));;

(* A3, the product over the primes: with g, kk and a as above, the finite    *)
(* idele norm of det g is at most the product of max abs(a P) (inv abs(a P)) *)
(* times the product of the local heights of g kk diag(a,1).                 *)
let FINITE_IDELE_NORM_GLOBAL_DET_LE_HEIGHT_PRODUCT = prove
 (`!(k:A ring) (g:A^2^2)
   (kk:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
   (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
     number_field k /\ g IN group_carrier(general_linear_group k) /\
     g$2$1 IN ring_carrier(ring_of_integers k) /\
     g$2$2 IN ring_carrier(ring_of_integers k) /\
     kk IN finite_level_zero (ring_of_integers k)
            (ring_carrier(ring_of_integers k)) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) a
     ==> finite_idele_norm (ring_of_integers k)
          (finite_adele_map (ring_of_integers k,k) I
            (ring_matrix_det k g)) <=
         product {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0(ring_of_integers k)})}
          (\P. max (adic_completion_abs (ring_of_integers k) P (a P))
                   (inv(adic_completion_abs (ring_of_integers k) P (a P)))) *
         product {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0(ring_of_integers k)})}
          (\P. adic_local_height (ring_of_integers k) P
           (lambda i j.
            ((ring_matrix_mul (finite_adele_ring(ring_of_integers k))
              (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                (ring_matrix_map
                  (finite_adele_map (ring_of_integers k,k) I) g)
                kk)
              (ring_mat2 a (ring_0(finite_adele_ring(ring_of_integers k)))
                 (ring_0(finite_adele_ring(ring_of_integers k)))
                 (ring_1(finite_adele_ring(ring_of_integers k)))))$i$j) P))`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(k:A ring)) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> ~(ideal_norm (ring_of_integers k) P = 0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_NORM_NZ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers(k:A ring)))
     (finite_adele_map (ring_of_integers k,k) I
       (ring_matrix_det k (g:A^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_map (ring_of_integers(k:A ring),k) I`;
      `ring_matrix_det k (g:A^2^2)`] RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP] THEN
    UNDISCH_TAC
     `(g:A^2^2) IN group_carrier(general_linear_group(k:A ring))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FINITE_IDELE_NORM_ALL_PRIMES] THEN
  MATCH_MP_TAC PRODUCT_LE_MUL_FINITE_SUPPORT THEN REWRITE_TAC[IN_ELIM_THM; GSYM
    CONJ_ASSOC] THEN
  REPEAT CONJ_TAC) THENL
  [(MATCH_MP_TAC FINITE_IDELE_VALUATION_FINITE THEN ASM_REWRITE_TAC[]);
   (MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers(k:A ring)) P /\
         ~(P = {ring_0(ring_of_integers k)}) /\
         ~(&(ideal_norm (ring_of_integers k) P) zpow
           --(finite_adele_valuation (ring_of_integers k) P
               (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) = &1)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IDELE_VALUATION_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `P:A->bool`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   ADIC_COMPLETION_ABS_FINITE_ADELE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`;
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `P:A->bool`]
     FINITE_IDELE_COMPONENT_NONZERO) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_INV_1] THEN REAL_ARITH_TAC);
   (MATCH_MP_TAC ADIC_LOCAL_HEIGHT_FINITE_SUPPORT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    UNDISCH_TAC
     `(kk:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
      finite_level_zero (ring_of_integers(k:A ring))
       (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[finite_level_zero; IN_ELIM_THM];
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_UNIT_IN_CARRIER; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO]]);
   (X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `P:A->bool`;
    `finite_adele_map (ring_of_integers(k:A ring),k) I
       (ring_matrix_det k (g:A^2^2))`] ADIC_COMPLETION_ABS_FINITE_ADELE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`;
      `finite_adele_map (ring_of_integers(k:A ring),k) I
         (ring_matrix_det k (g:A^2^2))`; `P:A->bool`]
     FINITE_IDELE_COMPONENT_NONZERO) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[ADIC_COMPLETION_ABS_POS] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `g:A^2^2`;
    `kk:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `P:A->bool`]
   ADIC_COMPLETION_ABS_GLOBAL_DET_LE_LOCAL_HEIGHT) THEN ASM_REWRITE_TAC[])]);;

(* The product formula for det g, g in GL2(k): the product of norm(s(det g)) *)
(* over the complex embeddings s times the finite idele norm of det g is 1.  *)
let NUMBER_FIELD_GL_DET_PRODUCT_FORMULA = prove
 (`!(k:A ring) (g:A^2^2).
     number_field k /\ g IN group_carrier(general_linear_group k)
     ==> product (complex_embeddings k) (\s. norm(s(ring_matrix_det k g))) *
         finite_idele_norm (ring_of_integers k)
          (finite_adele_map (ring_of_integers k,k) I
            (ring_matrix_det k g)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A^2^2`] IDELE_NORM_DET_GLOBAL_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring k) (ring_matrix_map (adele_map k) (g:A^2^2)) =
    adele_map k (ring_matrix_det (k:A ring) g)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_DET_MAP THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group(k:A ring))`
      THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[idele_norm; infinite_idele_norm; adele_map; infinite_adele_map;
              FST; SND] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* For square matrices over a ring with det m3 a unit, m1 ((m2 (scalar c))   *)
(* inv(m3)) m3 = (scalar c) (m1 m2).                                         *)
let RING_MATRIX_MUL_SCALAR_INV_CANCEL = prove
 (`!(r:A ring) (m1:A^N^N) (m2:A^N^N) (c:A) (m3:A^N^N).
     ring_matrix r m1 /\ ring_matrix r m2 /\ c IN ring_carrier r /\
     ring_matrix r m3 /\ ring_unit r (ring_matrix_det r m3)
     ==> ring_matrix_mul r
          (ring_matrix_mul r m1
            (ring_matrix_mul r
              (ring_matrix_mul r m2 (ring_matrix_scalar r c))
              (ring_matrix_inv r m3))) m3 =
         ring_matrix_mul r (ring_matrix_scalar r c)
          (ring_matrix_mul r m1 m2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL; RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_SCALAR; RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RID]);;

(* Over prod_ring r1 r2, the FST and SND parts of the scalar (c,d) times m   *)
(* are scalar c times the FST part of m and scalar d times the SND part of   *)
(* m.                                                                        *)
let RING_MATRIX_MAP_PROD_RING_SCALAR_MUL = prove
 (`!(r1:A ring) (r2:B ring) (c:A) (d:B) (m:(A#B)^N^N).
     c IN ring_carrier r1 /\ d IN ring_carrier r2 /\
     ring_matrix (prod_ring r1 r2) m
     ==> ring_matrix_map FST
          (ring_matrix_mul (prod_ring r1 r2)
            (ring_matrix_scalar (prod_ring r1 r2) (c,d)) m) =
         ring_matrix_mul r1 (ring_matrix_scalar r1 c) (ring_matrix_map FST m) /\
         ring_matrix_map SND
          (ring_matrix_mul (prod_ring r1 r2)
            (ring_matrix_scalar (prod_ring r1 r2) (c,d)) m) =
         ring_matrix_mul r2 (ring_matrix_scalar r2 d) (ring_matrix_map SND m)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (prod_ring (r1:A ring) (r2:B ring))
     (ring_matrix_scalar (prod_ring r1 r2) (c:A,d:B):(A#B)^N^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_SCALAR THEN ASM_REWRITE_TAC[PROD_RING; IN_CROSS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`prod_ring (r1:A ring) (r2:B ring)`; `r1:A ring`;
                   `FST:A#B->A`;
                   `ring_matrix_scalar (prod_ring (r1:A ring) (r2:B ring))
                     (c:A,d:B):(A#B)^N^N`;
                   `m:(A#B)^N^N`] RING_MATRIX_MAP_MUL);
    MP_TAC(ISPECL [`prod_ring (r1:A ring) (r2:B ring)`; `r2:B ring`;
                   `SND:A#B->B`;
                   `ring_matrix_scalar (prod_ring (r1:A ring) (r2:B ring))
                     (c:A,d:B):(A#B)^N^N`;
                   `m:(A#B)^N^N`] RING_MATRIX_MAP_MUL)] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; ring_matrix_scalar; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[PROD_RING; FST; SND]);;

(* The adelic height is the archimedean product over the complex embeddings  *)
(* (FST part) times the product of the local heights over the primes (SND    *)
(* part).                                                                    *)
let ADELIC_HEIGHT_SPLIT = prove
 (`!(k:A ring)
   (m:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     adelic_height k m =
     product (complex_embeddings k)
      (\t. arch_local_height (lambda i j. ((ring_matrix_map FST m)$i$j) t)) *
     product {P | prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0(ring_of_integers k)})}
      (\P. adic_local_height (ring_of_integers k) P
            (lambda i j. ((ring_matrix_map SND m)$i$j) P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_height] THEN BINOP_TAC THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT]);;

(* A finite adele unit s gives the adele unit (ring_1 of the infinite        *)
(* adeles, s).                                                               *)
let ADELE_RING_UNIT_ONE_FINITE = prove
 (`!(k:A ring) (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
     ring_unit (finite_adele_ring(ring_of_integers k)) s
     ==> ring_unit (adele_ring k) (ring_1(infinite_adele_ring k),s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
     STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; EXISTS_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[PAIR_EQ; RING_1] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1(infinite_adele_ring(k:A ring))`;
    `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_LID]);;

(* A5: for g and b in GL2(k), x in GL2 of the adeles and finite adele units  *)
(* s and a, the adelic height of g b x is the archimedean product of g b x   *)
(* times the product of the local heights of g z diag(a,1), z = b (SND x)    *)
(* (scalar s) inv(diag(a,1)).                                                *)
let ADELIC_HEIGHT_GLOBAL_POINTS_MUL_SPLIT = prove
 (`!(k:A ring) (g:A^2^2) (b:A^2^2)
   (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
   (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
   (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
    number_field k /\
    g IN group_carrier(general_linear_group k) /\
    b IN group_carrier(general_linear_group k) /\
    x IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_unit (finite_adele_ring(ring_of_integers k)) s /\
    ring_unit (finite_adele_ring(ring_of_integers k)) a
    ==> adelic_height k
         (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) g)
           (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) b)
             x)) =
        product (complex_embeddings k)
         (\t. arch_local_height
               (lambda i j.
                  FST((ring_matrix_mul (adele_ring k)
                        (ring_matrix_map (adele_map k) g)
                        (ring_matrix_mul (adele_ring k)
                          (ring_matrix_map (adele_map k) b) x))$i$j) t)) *
        product {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 (ring_of_integers k)})}
         (\P. adic_local_height (ring_of_integers k) P
          (lambda i j.
            ((ring_matrix_mul (finite_adele_ring(ring_of_integers k))
              (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
               (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I) g)
               (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                 (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                  (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I)
                   b)
                  (ring_matrix_map SND x))
                 (ring_matrix_scalar (finite_adele_ring(ring_of_integers k))
                  s))
                (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
                 (ring_mat2 a (ring_0 (finite_adele_ring(ring_of_integers k)))
                  (ring_0 (finite_adele_ring(ring_of_integers k)))
                  (ring_1 (finite_adele_ring(ring_of_integers k)))))))
              (ring_mat2 a (ring_0 (finite_adele_ring(ring_of_integers k)))
               (ring_0 (finite_adele_ring(ring_of_integers k)))
               (ring_1 (finite_adele_ring(ring_of_integers k)))))$i$j) P))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map k) (g:A^2^2) IN
      group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (b:A^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k) (ring_matrix_map (adele_map k) (g:A^2^2)) /\
    ring_matrix (adele_ring k) (ring_matrix_map (adele_map k) (b:A^2^2)) /\
    ring_matrix (adele_ring k)
     (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 GENERAL_LINEAR_GROUP;
                                IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(adele_ring k,finite_adele_ring(ring_of_integers k))
      SND /\
    !m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
      ring_matrix (adele_ring k) m
      ==> ring_matrix (infinite_adele_ring k) (ring_matrix_map FST m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:A^2^2. ring_matrix_map SND (ring_matrix_map (adele_map k) m) =
              ring_matrix_map (finite_adele_map (ring_of_integers k,k) I) m`
  (LABEL_TAC "sm") THENL
   [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; adele_map]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers k))
     (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I)
       (g:A^2^2)) /\
    ring_matrix (finite_adele_ring(ring_of_integers k))
     (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I)
       (b:A^2^2))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "sm" (fun th -> REWRITE_TAC[GSYM th]) THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `adele_ring(k:A ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers k))
     (ring_mat2 (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
       (ring_0 (finite_adele_ring(ring_of_integers k)))
       (ring_0 (finite_adele_ring(ring_of_integers k)))
       (ring_1 (finite_adele_ring(ring_of_integers k)))) /\
    ring_unit (finite_adele_ring(ring_of_integers k))
     (ring_matrix_det (finite_adele_ring(ring_of_integers k))
       (ring_mat2 a (ring_0 (finite_adele_ring(ring_of_integers k)))
         (ring_0 (finite_adele_ring(ring_of_integers k)))
         (ring_1 (finite_adele_ring(ring_of_integers k)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2; RING_0; RING_1;
                 RING_UNIT_IN_CARRIER; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (ring_1(infinite_adele_ring k),
      (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL [MATCH_MP_TAC ADELE_RING_UNIT_ONE_FINITE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (g:A^2^2))
     (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) b)
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                 GROUP_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun zth -> DISCH_THEN(fun yth ->
    MP_TAC(MATCH_MP (CONJUNCT2(MATCH_MP ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL
      (ASSUME `number_field(k:A ring)`))) (CONJ zth yth)))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ADELIC_HEIGHT_SPLIT] THEN
  ASM_SIMP_TAC[REWRITE_RULE[GSYM adele_ring] (ISPECL
     [`infinite_adele_ring(k:A ring)`;
      `finite_adele_ring(ring_of_integers(k:A ring))`]
        RING_MATRIX_MAP_PROD_RING_SCALAR_MUL);
     RING_1; RING_MATRIX_MUL; RING_UNIT_IN_CARRIER] THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID; RING_MATRIX_MUL;
               ISPECL [`adele_ring(k:A ring)`;
                       `finite_adele_ring(ring_of_integers(k:A ring))`]
                      RING_MATRIX_MAP_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR_INV_CANCEL; RING_MATRIX_MUL;
    RING_UNIT_IN_CARRIER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT]));;

(* A5, the height floor HF: there is c > 0 such that for every x in GL2 of   *)
(* the adeles some q in GL2(k) gives c <= the adelic height of q x.          *)
let ADELIC_HEIGHT_GLOBAL_POINTS_MUL_LOWER_BOUND =
  let arith = prove
   (`!(y1:real) (y2:real) (y3:real) (y4:real) (y5:real) (y6:real) (y7:real).
       &0 < y1 /\ &0 <= y2 /\ &0 <= y3 /\ &0 <= y4 /\ y4 <= y1 * y2 /\
       y5 <= y6 * y3 /\ y4 * y5 = &1 /\ y6 <= &1 + y7 /\ &0 <= y7
       ==> inv(y1 * (&1 + y7)) <= y2 * y3`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (y5:real)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~((y5:real) < &0) ==> &0 <= y5`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`y4:real`; `--(y5:real)`] REAL_LE_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y4:real) * (y5:real) = &1` THEN
      UNDISCH_TAC `(y5:real) < &0` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= ((y1:real) * (y2:real)) * ((y6:real) * (y3:real))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (y1:real) * ((y2:real) * (y3:real))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`y6:real`; `&1 + (y7:real)`;
                   `(y1:real) * ((y2:real) * (y3:real))`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (y1:real) * (&1 + (y7:real))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= (y7:real)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC
     `(y6:real) * (y1:real) * (y2:real) * (y3:real) <=
      (&1 + (y7:real)) * y1 * y2 * y3` THEN
    UNDISCH_TAC `&1 <= ((y1:real) * (y2:real)) * ((y6:real) * (y3:real))` THEN
    REAL_ARITH_TAC) in
  prove
 (`!(k:A ring).
    number_field k
    ==> ?(c:real).
          &0 < c /\
          !(x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
            x IN group_carrier(general_linear_group(adele_ring k))
            ==> ?(q:A^2^2).
                  q IN group_carrier(general_linear_group k) /\
                  c <= adelic_height k
                         (ring_matrix_mul (adele_ring k)
                           (ring_matrix_map (adele_map k) q) x)`,
  (GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELE_GL2_FINITE_COMPONENT_REDUCTION) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p07x")))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_ARCH_HEIGHT_GLOBAL_ROW_FLOOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p06x")))) THEN
  (SUBGOAL_THEN
   `?pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real.
      !a. pc a =
          product {P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0(ring_of_integers k)})}
           (\P. max (adic_completion_abs (ring_of_integers k) P (a P))
                  (inv(adic_completion_abs (ring_of_integers k) P (a P))))`
   (X_CHOOSE_THEN `pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`
     (LABEL_TAC "pcdef")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!a:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
      &0 <= (pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real) a`
   ASSUME_TAC THENL
   [USE_THEN "pcdef" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    MATCH_MP_TAC PRODUCT_POS_LE_GEN THEN BETA_TAC THEN
    REWRITE_TAC[REAL_LE_MAX; ADIC_COMPLETION_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sum R (pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (EXISTS_TAC
   `inv((r:real) *
    (&1 + sum R (pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)))`
  THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
  THEN DISCH_TAC) THEN
  (REMOVE_THEN "p07x" (MP_TAC o SPEC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
   (X_CHOOSE_THEN `b:A^2^2`
    (X_CHOOSE_THEN `s:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC)))) THEN
  (SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers k))
     (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
   ASSUME_TAC THENL
   [UNDISCH_TAC `number_field (k:A ring)` THEN
    MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map (adele_map k) (b:A^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k) (b:A^2^2))
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP GROUP_MUL (CONJ
      (ASSUME `ring_matrix_map (adele_map k) (b:A^2^2) IN
                group_carrier(general_linear_group(adele_ring k))`)
      (ASSUME `(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                group_carrier(general_linear_group(adele_ring k))`))) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC]) THEN
  (REMOVE_THEN "p06x" (MP_TAC o SPEC `ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k) (b:A^2^2)) (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:A` (X_CHOOSE_THEN `q0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p06g"))))))) THEN
  (MP_TAC(ISPECL [`k:A ring`; `p0:A`; `q0:A`]
    GENERAL_LINEAR_GROUP_MAT2_EXISTS_BOTTOM_ROW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (SPEC `k:A ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:A^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_mul k (g1:A^2^2) (b:A^2^2)` THEN CONJ_TAC THENL
   [MP_TAC(MATCH_MP GROUP_MUL (CONJ
      (ASSUME `(g1:A^2^2) IN group_carrier(general_linear_group k)`)
      (ASSUME `(b:A^2^2) IN group_carrier(general_linear_group k)`))) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_matrix_map (adele_map k) (g1:A^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix k (g1:A^2^2) /\ ring_matrix k (b:A^2^2) /\
    ring_matrix (adele_ring k) (ring_matrix_map (adele_map k) g1) /\
    ring_matrix (adele_ring k) (ring_matrix_map (adele_map k) b) /\
    ring_matrix (adele_ring k) (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 GENERAL_LINEAR_GROUP;
                                IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
     (ring_matrix_map (adele_map k) (ring_matrix_mul k g1 b))
     (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
     ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (g1:A^2^2))
      (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) b) x)`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`k:A ring`; `adele_ring(k:A ring)`]
                   RING_MATRIX_MAP_MUL; RING_MATRIX_MUL_ASSOC]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `g1:A^2^2`; `b:A^2^2`;
    `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `s:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      ADELIC_HEIGHT_GLOBAL_POINTS_MUL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  (SUBGOAL_THEN `!g:A^2^2. &0 <= product (complex_embeddings (k:A ring))
      (\t. norm(t(ring_matrix_det k g)))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE_GEN THEN BETA_TAC THEN
    REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
      &0 <= product (complex_embeddings (k:A ring))
       (\t. arch_local_height (lambda i j. FST(m$i$j) t))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE_GEN THEN BETA_TAC THEN
    REWRITE_TAC[arch_local_height] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    SIMP_TAC[NORM_POS_LE; REAL_LE_ADD; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
      &0 <= product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                         ~(P = {ring_0(ring_of_integers k)})}
       (\P. adic_local_height (ring_of_integers k) P
             (lambda i j. ((m$i$j) P)))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE_GEN THEN BETA_TAC THEN
    REWRITE_TAC[adic_local_height] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    SIMP_TAC[ADIC_COMPLETION_ABS_POS; REAL_LE_POW_2]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `g1:A^2^2`;
    `ring_matrix_mul (finite_adele_ring(ring_of_integers(k:A ring)))
   (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
    (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
     (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I)
       (b:A^2^2))
     (ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))
    (ring_matrix_scalar (finite_adele_ring(ring_of_integers k))
      (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
   (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
    (ring_mat2 (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (ring_0(finite_adele_ring(ring_of_integers k)))
      (ring_0(finite_adele_ring(ring_of_integers k)))
      (ring_1(finite_adele_ring(ring_of_integers k)))))`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_IDELE_NORM_GLOBAL_DET_LE_HEIGHT_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "pcdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN
  REMOVE_THEN "p06g" (MP_TAC o SPEC `g1:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A^2^2`] NUMBER_FIELD_GL_DET_PRODUCT_FORMULA)
    THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`{a:(A->bool)->(num->A->bool)#(num->A->bool)->bool}`;
    `R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`]
    SUM_SUBSET_SIMPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET]; REWRITE_TAC[SUM_SING] THEN DISCH_TAC]) THEN
  (MATCH_MP_TAC arith THEN
  MAP_EVERY EXISTS_TAC [
    `product (complex_embeddings (k:A ring))
               (\t. norm(t(ring_matrix_det k (g1:A^2^2))))`;
    `finite_idele_norm (ring_of_integers (k:A ring))
               (finite_adele_map (ring_of_integers k,k) I
                 (ring_matrix_det k (g1:A^2^2)))`;
    `(pc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real) a`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  MATCH_MP_TAC(REAL_ARITH `!x y:real. x <= y ==> x <= &1 + y`) THEN
  FIRST_ASSUM ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* The generic lemmas, ADELIC_HEIGHT_FINITE_REDUCTION_ARCH_HEIGHT_BOUND,     *)
(* CENTRE_CUT_SIEGEL_SET_CENTRAL_SCALAR_EXISTS,                              *)
(* GLOBAL_UPPER_UNIT_MOVE_ARCH_FLOOR_WINDOW and                              *)
(* CENTRE_CUT_SIEGEL_SET_FINITE_COVER.                                       *)
(* ------------------------------------------------------------------------- *)

(* ADIC_LOCAL_HEIGHT_MUL_SCALAR: the P-adic local height of a matrix is      *)
(* unchanged by a nonzero scalar on the right.                               *)
let ADIC_LOCAL_HEIGHT_MUL_SCALAR = prove
 (`!(r:A ring) P (m:((num->A->bool)#(num->A->bool)->bool)^2^2) s.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     ~(ideal_norm r P = 0) /\
     ring_matrix (fraction_ring(adic_completion_ring r P)) m /\
     s IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
     ~(s = ring_0(fraction_ring(adic_completion_ring r P)))
     ==> adic_local_height r P
          (ring_matrix_mul (fraction_ring(adic_completion_ring r P)) m
            (ring_matrix_scalar (fraction_ring(adic_completion_ring r P))
               s)) =
         adic_local_height r P m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
   `s:(num->A->bool)#(num->A->bool)->bool`;
   `ring_0(fraction_ring(adic_completion_ring (r:A ring) P))`;
   `(m:((num->A->bool)#(num->A->bool)->bool)^2^2)$1$1`;
   `(m:((num->A->bool)#(num->A->bool)->bool)^2^2)$1$2`;
   `(m:((num->A->bool)#(num->A->bool)->bool)^2^2)$2$1`;
   `(m:((num->A->bool)#(num->A->bool)->bool)^2^2)$2$2`]
  ADIC_LOCAL_HEIGHT_MAT2_UPPER_SCALAR) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN BINOP_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* ADIC_LOCAL_HEIGHT_LEVEL_ZERO_MUL_DIAG_LE: for an integral matrix m with   *)
(* unit determinant the P-adic local height of m times diag(t,1) is at most  *)
(* max(|t|_P, inv |t|_P).                                                    *)
let ADIC_LOCAL_HEIGHT_LEVEL_ZERO_MUL_DIAG_LE =
  let ra = prove
   (`!a b c d:real.
        &0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\ &0 <= c /\ &0 <= d
        ==> &1 <= max (a * d) (b * c) ==> &1 <= max c d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `a * d <= d:real /\ b * c <= c:real` MP_TAC THENL
     [CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC]) in
  let rb = prove
   (`!x a b:real.
        &0 < x /\ &0 <= a /\ &0 <= b /\ &1 <= max a b
        ==> x / max (a * x) b pow 2 <= max x (inv x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `min x (&1) <= max (a * x) b:real` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [REAL_LE_MAX]) THENL
       [MATCH_MP_TAC(REAL_ARITH `x:real <= y ==> min x (&1) <= max y b`) THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < min x (&1):real` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `x / min x (&1) pow 2` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      ASM_CASES_TAC `x:real <= &1` THENL
       [ASM_SIMP_TAC[REAL_ARITH `x:real <= &1 ==> min x (&1) = x`] THEN
        ASM_SIMP_TAC[REAL_FIELD `&0 < x ==> x / x pow 2 = inv x`] THEN
        REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_ARITH `~(x:real <= &1) ==> min x (&1) = &1`] THEN
        REWRITE_TAC[REAL_POW_ONE; REAL_DIV_1] THEN REAL_ARITH_TAC]]) in
  prove
   (`!(r:A ring) P w11 w12 w21 w22 t.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       2 <= ideal_norm r P /\
       w11 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w12 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w21 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       w22 IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       t IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       ~(t = ring_0(fraction_ring(adic_completion_ring r P))) /\
       adic_completion_abs r P w11 <= &1 /\
       adic_completion_abs r P w12 <= &1 /\
       adic_completion_abs r P w21 <= &1 /\
       adic_completion_abs r P w22 <= &1 /\
       adic_completion_abs r P
        (ring_sub (fraction_ring(adic_completion_ring r P))
          (ring_mul (fraction_ring(adic_completion_ring r P)) w11 w22)
          (ring_mul (fraction_ring(adic_completion_ring r P)) w12 w21)) =
       &1
       ==> adic_local_height r P
            (ring_matrix_mul (fraction_ring(adic_completion_ring r P))
              (ring_mat2 w11 w12 w21 w22)
              (ring_mat2 t (ring_0(fraction_ring(adic_completion_ring r P)))
                 (ring_0(fraction_ring(adic_completion_ring r P)))
                 (ring_1(fraction_ring(adic_completion_ring r P))))) <=
           max (adic_completion_abs r P t) (inv(adic_completion_abs r P t))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(ideal_norm r (P:A->bool) = 0)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < adic_completion_abs (r:A ring) P t` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x:real /\ ~(x = &0) ==> &0 < x`) THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_ABS_POS; ADIC_COMPLETION_ABS_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&1 <= max (adic_completion_abs (r:A ring) P w21)
                (adic_completion_abs r P w22)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `adic_completion_abs (r:A ring) P
         (ring_sub (fraction_ring(adic_completion_ring r P))
           (ring_mul (fraction_ring(adic_completion_ring r P)) w11 w22)
           (ring_mul (fraction_ring(adic_completion_ring r P)) w12 w21)) <=
        max (adic_completion_abs r P
              (ring_mul (fraction_ring(adic_completion_ring r P)) w11 w22))
            (adic_completion_abs r P
              (ring_mul (fraction_ring(adic_completion_ring r P)) w12 w21))`
      MP_TAC THENL
       [MATCH_MP_TAC ADIC_COMPLETION_ABS_SUB_LE THEN ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL]] THEN
      MATCH_MP_TAC ra THEN ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_MUL] THEN
    ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; RING_MUL] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub (r:B ring) (ring_mul r (ring_mul r a t) d)
                (ring_mul r b (ring_mul r c t)) =
      ring_mul r t (ring_sub r (ring_mul r a d) (ring_mul r b c))`] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; RING_SUB; RING_MUL;
                 REAL_MUL_RID] THEN
    MATCH_MP_TAC rb THEN ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_POS]);;

(* ADELIC_HEIGHT_FINITE_REDUCTION_ARCH_HEIGHT_BOUND: after the finite        *)
(* component reduction by a finite set R of finite idele units, the adelic   *)
(* height of x is at most M times the arch height of the archimedean part    *)
(* of b x, for b upper triangular in GL2(k).                                 *)
let ADELIC_HEIGHT_FINITE_REDUCTION_ARCH_HEIGHT_BOUND =
  let glmul = GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))
  and glinv = GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))) in
  let gl_matrix = prove
 (`!r (m:B^N^N). m IN group_carrier(general_linear_group r)
                 ==> ring_matrix r m`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) in
  let local_bound = prove
 (`!(r:A ring) P
     (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) a s.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     2 <= ideal_norm r P /\
     y IN group_carrier(general_linear_group(finite_adele_ring r)) /\
     ring_unit (finite_adele_ring r) a /\
     ring_unit (finite_adele_ring r) s /\
     ring_matrix_mul (finite_adele_ring r)
      (ring_matrix_mul (finite_adele_ring r) y
        (ring_matrix_scalar (finite_adele_ring r) s))
      (ring_matrix_inv (finite_adele_ring r)
        (ring_mat2 a (ring_0(finite_adele_ring r))
           (ring_0(finite_adele_ring r)) (ring_1(finite_adele_ring r))))
     IN finite_level_zero r (ring_carrier r)
     ==> adic_local_height r P (lambda i j. (y$i$j) P) <=
         max (adic_completion_abs r P (a P))
             (inv(adic_completion_abs r P (a P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ideal_norm (r:A ring) P = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= ideal_norm (r:A ring) P` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a IN ring_carrier(finite_adele_ring (r:A ring)) /\
                s IN ring_carrier(finite_adele_ring r)` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `ring_unit (finite_adele_ring (r:A ring)) a` THEN
         UNDISCH_TAC `ring_unit (finite_adele_ring (r:A ring)) s` THEN
         SIMP_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
     x IN ring_carrier(finite_adele_ring r)
     ==> x P IN ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN
  SUBGOAL_THEN `ring_matrix (finite_adele_ring (r:A ring))
   (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)` ASSUME_TAC
  THENL [UNDISCH_TAC
   `(y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier(general_linear_group(finite_adele_ring (r:A ring)))` THEN
   SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (fraction_ring(adic_completion_ring (r:A ring) P))
   (ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P)
     (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))` ASSUME_TAC
  THENL [MATCH_MP_TAC RING_MATRIX_MAP THEN
         EXISTS_TAC `finite_adele_ring (r:A ring)` THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
   `ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P)
     (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
   `(s:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
   ADIC_LOCAL_HEIGHT_MUL_SCALAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IDELE_COMPONENT_NONZERO];
                  DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P)
     (ring_matrix_scalar (finite_adele_ring (r:A ring)) s
       :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) =
    ring_matrix_scalar (fraction_ring(adic_completion_ring r P)) (s P)`
  ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT;
             RING_MATRIX_SCALAR_COMPONENT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  W(fun (_,w) -> SUBGOAL_THEN (mk_eq(rand(lhand w),
    `ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P)
     (ring_matrix_mul (finite_adele_ring (r:A ring))
       (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
       (ring_matrix_scalar (finite_adele_ring r) s))`)) SUBST1_TAC) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 a (ring_0(finite_adele_ring (r:A ring)))
   (ring_0(finite_adele_ring r)) (ring_1(finite_adele_ring r)) IN
   group_carrier(general_linear_group(finite_adele_ring r))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
     RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (finite_adele_ring (r:A ring))
   (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
   (ring_matrix_scalar (finite_adele_ring r) s) IN
   group_carrier(general_linear_group(finite_adele_ring r))` ASSUME_TAC
  THENL [REWRITE_TAC[glmul] THEN MATCH_MP_TAC GROUP_MUL THEN
         ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  ABBREV_TAC `z = ring_matrix_mul (finite_adele_ring (r:A ring))
   (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
   (ring_matrix_scalar (finite_adele_ring r) s)` THEN
  ABBREV_TAC `m = ring_mat2 a (ring_0(finite_adele_ring (r:A ring)))
   (ring_0(finite_adele_ring r)) (ring_1(finite_adele_ring r))` THEN
  ABBREV_TAC `w = ring_matrix_mul (finite_adele_ring (r:A ring))
   (z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
   (ring_matrix_inv (finite_adele_ring r) m)` THEN
  SUBGOAL_THEN `(z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) =
   ring_matrix_mul (finite_adele_ring (r:A ring))
   (w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) m` SUBST1_TAC THENL
  [EXPAND_TAC "w" THEN REWRITE_TAC[glmul; glinv] THEN
   ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                GROUP_MUL_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (finite_adele_ring (r:A ring))
   (w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) /\
   ring_matrix (finite_adele_ring r)
   (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "w" THEN REWRITE_TAC[RING_MATRIX_MUL] THEN UNDISCH_TAC
    `(m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
     group_carrier(general_linear_group(finite_adele_ring (r:A ring)))` THEN
   SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`finite_adele_ring (r:A ring)`;
   `fraction_ring(adic_completion_ring (r:A ring) P)`;
   `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P`;
   `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
   `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
   RING_MATRIX_MAP_MUL) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "m" THEN REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  SUBGOAL_THEN `(w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$1$1
   IN ring_carrier(finite_adele_ring (r:A ring)) /\
   w$1$2 IN ring_carrier(finite_adele_ring r) /\
   w$2$1 IN ring_carrier(finite_adele_ring r) /\
   w$2$2 IN ring_carrier(finite_adele_ring r)` STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `ring_matrix (finite_adele_ring (r:A ring))
     (w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
   SIMP_TAC[ring_matrix; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier (r:A ring)`; `P:A->bool`;
   `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
   FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS) THEN ANTS_TAC THENL
  [UNDISCH_TAC `(w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
     finite_level_zero (r:A ring) (ring_carrier r)` THEN
   ASM_SIMP_TAC[finite_level_zero; IN_ELIM_THM]; STRIP_TAC] THEN
  MATCH_MP_TAC ADIC_LOCAL_HEIGHT_LEVEL_ZERO_MUL_DIAG_LE THEN
  ASM_SIMP_TAC[FINITE_IDELE_COMPONENT_NONZERO] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]) in
  let support_finite = prove
 (`!(r:A ring) a.
     dedekind_domain r /\
     (!P. prime_ideal r P /\ ~(P = {ring_0 r}) ==> 2 <= ideal_norm r P) /\
     ring_unit (finite_adele_ring r) a
     ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                     ~(max (adic_completion_abs r P (a P))
                           (inv(adic_completion_abs r P (a P))) = &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_mat2 a (ring_0(finite_adele_ring (r:A ring)))
   (ring_0(finite_adele_ring r)) (ring_1(finite_adele_ring r))`]
   ADIC_LOCAL_HEIGHT_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring (r:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (finite_adele_ring (r:A ring)) a` THEN
    SIMP_TAC[ring_unit]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0)`] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
      RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; FINITE_ADELE_RING_EVAL]] THEN
  SUBGOAL_THEN `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring (r:A ring) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; RING_0; RING_1; RING_MUL_RID;
    RING_MUL_LZERO; RING_SUB_RZERO; ADIC_COMPLETION_ABS_0;
    ADIC_COMPLETION_ABS_1] THEN
  REWRITE_TAC[REAL_ARITH `max (&0) (&1) = &1:real`; REAL_POW_ONE;
              REAL_DIV_1] THEN
  UNDISCH_TAC `~(max (adic_completion_abs (r:A ring) P
     ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P))
     (inv(adic_completion_abs r P (a P))) = &1)` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_INV_1] THEN REAL_ARITH_TAC) in
  prove
 (`!(k:A ring) (R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool).
     number_field k /\ FINITE R /\
     (!a. a IN R ==> ring_unit (finite_adele_ring(ring_of_integers k)) a)
     ==> ?M. &0 < M /\
             !(x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
              (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
              (b:A^2^2)
              (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
               x IN group_carrier(general_linear_group(adele_ring k)) /\
               a IN R /\
               b IN group_carrier(general_linear_group k) /\
               b$2$1 = ring_0 k /\
               ring_unit (finite_adele_ring(ring_of_integers k)) s /\
               ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                 (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
                  (ring_matrix_map
                    (finite_adele_map (ring_of_integers k,k) I) b)
                  (ring_matrix_map SND x))
                 (ring_matrix_scalar
                   (finite_adele_ring(ring_of_integers k)) s))
                (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
                 (ring_mat2 a
                   (ring_0(finite_adele_ring(ring_of_integers k)))
                   (ring_0(finite_adele_ring(ring_of_integers k)))
                   (ring_1(finite_adele_ring(ring_of_integers k)))))
               IN finite_level_zero (ring_of_integers k)
                   (ring_carrier(ring_of_integers k))
               ==> adelic_height k x <=
                   M * arch_height k
                        (ring_matrix_map FST
                          (ring_matrix_mul (adele_ring k)
                            (ring_matrix_map (adele_map k) b) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\a:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
      product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                   ~(P = {ring_0(ring_of_integers k)})}
       (\P. max (adic_completion_abs (ring_of_integers k) P (a P))
                (inv(adic_completion_abs (ring_of_integers k) P (a P))))`;
    `R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
   UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:real` o BETA_RULE) THEN
  EXISTS_TAC `abs c + &1:real` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring))` ASSUME_TAC
  THENL [ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. prime_ideal (ring_of_integers (k:A ring)) P /\
                    ~(P = {ring_0(ring_of_integers k)})
                    ==> 2 <= ideal_norm (ring_of_integers k) P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A^2^2`; `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ADELIC_HEIGHT_GLOBAL_POINTS_MUL_BOREL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ADELIC_HEIGHT_SPLIT; GSYM arch_height] THEN
  MATCH_MP_TAC(MESON[REAL_LE_LMUL; REAL_MUL_SYM]
   `!a f m:real. &0 <= a /\ f <= m ==> a * f <= m * a`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[arch_height] THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; arch_local_height] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    SIMP_TAC[NORM_POS_LE; REAL_LE_ADD; REAL_LE_POW_2];
    ALL_TAC]
 THEN
  SUBGOAL_THEN `ring_matrix_map (adele_map (k:A ring)) (b:A^2^2) IN
                group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_ADELE_MATRIX_MAP)) THEN
    ASM_REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map SND
     (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) b)
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) IN
     group_carrier(general_linear_group
      (finite_adele_ring(ring_of_integers (k:A ring))))` MP_TAC THENL
   [MATCH_MP_TAC ADELICGL2_SND_GL THEN REWRITE_TAC[glmul] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map SND
     (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) b)
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
     ring_matrix_mul (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I)
        (b:A^2^2))
      (ring_matrix_map SND x)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`;
      `finite_adele_ring(ring_of_integers (k:A ring))`;
      `SND:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `ring_matrix_map (adele_map (k:A ring)) (b:A^2^2)`;
      `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[gl_matrix] THEN ANTS_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; adele_map];
    DISCH_TAC]
 THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                           ~(P = {ring_0(ring_of_integers k)})}
   (\P. max (adic_completion_abs (ring_of_integers k) P
             ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P))
            (inv(adic_completion_abs (ring_of_integers k) P (a P)))) *
   product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                ~(P = {ring_0(ring_of_integers k)})} (\P:A->bool. &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE_MUL_FINITE_SUPPORT THEN BETA_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC; REAL_MUL_RID; EMPTY_GSPEC;
                FINITE_EMPTY] THEN
    ASM_SIMP_TAC[support_finite] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ADIC_LOCAL_HEIGHT_FINITE_SUPPORT THEN
      ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0)`];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[adic_local_height] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      REWRITE_TAC[ADIC_COMPLETION_ABS_POS; REAL_LE_POW_2];
      MATCH_MP_TAC local_bound THEN
      EXISTS_TAC `s:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[PRODUCT_ONE; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `x:real <= c ==> x <= abs c + &1`) THEN
    ASM_SIMP_TAC[]]);;

(* NUMBER_FIELD_UNIT_BALANCE_LOWER_BOUND: for a positive                     *)
(* conjugation-invariant weight h on the complex embeddings whose product is *)
(* at least kappa > 0, some unit e makes every norm(s e) * h s at least a    *)
(* constant c > 0 depending only on k and kappa (exp/log step from           *)
(* NUMBER_FIELD_UNIT_LOG_BALANCE).                                           *)
let NUMBER_FIELD_UNIT_BALANCE_LOWER_BOUND = prove
 (`!(k:A ring) (kappa:real).
    number_field k /\ &0 < kappa
    ==> ?c. &0 < c /\
            !h:(A->complex)->real.
              (!s. s IN complex_embeddings k ==> &0 < h s) /\
              (!s. s IN complex_embeddings k
                   ==> h(RESTRICTION (ring_carrier k) (cnj o s)) = h s) /\
              kappa <= product (complex_embeddings k) h
              ==> ?e. ring_unit (ring_of_integers k) e /\
                      !s. s IN complex_embeddings k
                          ==> c <= norm(s e) * h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_UNIT_LOG_BALANCE) THEN
  DISCH_THEN(X_CHOOSE_TAC `r:real`) THEN
  EXISTS_TAC `exp(log kappa / &(CARD(complex_embeddings(k:A ring))) - r)` THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN
  X_GEN_TAC `h:(A->complex)->real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:(A->complex)->real`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm((s:A->complex) u) * h s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_NZ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`] RING_OF_INTEGERS_UNIT_NORM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `product (complex_embeddings k) (\g:A->complex. norm(g (u:A))) = &0`
    MP_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_EQ_0] THEN EXISTS_TAC `s:A->complex` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0];
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP EXP_LOG th)]) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN
   `log kappa / &(CARD(complex_embeddings(k:A ring))) <=
    log(product (complex_embeddings k) h) /
    &(CARD(complex_embeddings k))`
  MP_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* INFINITE_ADELE_INTEGER_TRANSLATE_BOUND: for a number field k there is r   *)
(* such that every infinite adele y has an integer a of k with norm(s a + y  *)
(* s) <= r at every complex embedding s.                                     *)
let INFINITE_ADELE_INTEGER_TRANSLATE_BOUND = prove
 (`!k:A ring.
     number_field k
     ==> ?r:real. !y:(A->complex)->complex.
           y IN ring_carrier(infinite_adele_ring k)
           ==> ?a:A. a IN ring_carrier(ring_of_integers k) /\
                     !s:A->complex. s IN complex_embeddings k
                                    ==> norm(s a + y s) <= r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k
                   ==> ?i. i < n /\ (e:num->A->complex) i = g`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `e:num->A->complex`]
    NUMBER_FIELD_DISCRIMINANT_RE_IM_DET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `m = \i j. Re((e:num->A->complex) i ((w:num->A) j)) + Im(e i (w j))` THEN
  ABBREV_TAC `d = ring_det real_ring {i:num | i < n} m` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  ASM_REWRITE_TAC[int_eq; int_of_num_th] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(d:real = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `abs d = sqrt(abs(real_of_int(number_field_discriminant(k:A ring))))` THEN
    ASM_REWRITE_TAC[REAL_ABS_0] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[SQRT_EQ_0; REAL_ABS_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\i:num. sum {j:num | j < n} (\j. abs((m:num->num->real) i j))`;
    `{i:num | i < n}`] UPPER_BOUND_FINITE_SET_REAL)) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `c:real` THEN
  X_GEN_TAC `y:(A->complex)->complex` THEN DISCH_TAC THEN
  ABBREV_TAC
   `v = \l:num. --(Re((y:(A->complex)->complex)((e:num->A->complex) l)) +
                  Im(y(e l)))` THEN
  ABBREV_TAC
   `t = \j:num. inv d * sum {l:num | l < n}
          (\l. ring_cofactor real_ring {i:num | i < n} m l j *
               (v:num->real) l)` THEN
  SUBGOAL_THEN
   `!i. i < n ==> sum {j:num | j < n}
                    (\j. (m:num->num->real) i j * (t:num->real) j) =
                  (v:num->real) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!l. l < n
          ==> sum {j:num | j < n}
                (\j. (m:num->num->real) i j *
                     ring_cofactor real_ring {i:num | i < n} m l j) =
              if i = l then d else &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`real_ring`; `{i:num | i < n}`; `m:num->num->real`;
                     `i:num`; `l:num`] RING_DET_ADJUGATE_ROWS) THEN
      ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES; IN_UNIV;
                      FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `inv d * sum {l:num | l < n}
        (\l. (v:num->real) l *
             sum {j:num | j < n}
               (\j. (m:num->num->real) i j *
                    ring_cofactor real_ring {i:num | i < n} m l j))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
      GEN_REWRITE_TAC LAND_CONV
       [MATCH_MP SUM_SWAP (CONJ (SPEC `n:num` FINITE_NUMSEG_LT)
                                (SPEC `n:num` FINITE_NUMSEG_LT))] THEN
      MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[REAL_MUL_AC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `inv d * sum {l:num | l < n}
                (\l. if l = i then (v:num->real) i * d else &0)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `l:num = i` THEN ASM_REWRITE_TAC[REAL_MUL_RZERO];
      REWRITE_TAC[SUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_FIELD `~(d = &0) ==> inv d * (x * d) = x:real`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:num->int. !j. real_of_int(x j) = floor((t:num->real) j)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\j. int_of_real(floor((t:num->real) j))` THEN
    REWRITE_TAC[] THEN MESON_TAC[int_tybij; FLOOR];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  ABBREV_TAC
   `b = ring_sum k {j:num | j < n}
          (\j. ring_mul k (ring_of_int k ((x:num->int) j)) ((w:num->A) j))` THEN
  EXISTS_TAC `b:A` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    MP_TAC(ISPECL [`k:A ring`; `{j:num | j < n}`;
      `\j. ring_mul k (ring_of_int k ((x:num->int) j)) ((w:num->A) j)`]
      RING_SUM_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; RING_OF_INTEGERS_SUBRING;
                   RING_OF_INT_IN_RING_OF_INTEGERS];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!i j. Re((e:num->A->complex) i ((w:num->A) j)) + Im(e i (w j)) = m i j`
  ASSUME_TAC THENL [EXPAND_TAC "m" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> abs(Re((e:num->A->complex) i b + y(e i)) +
                Im(e i b + y(e i))) <= c`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(e:num->A->complex) i`; `{j:num | j < n}`;
                   `x:num->int`; `w:num->A`; `Cx(&1)`]
      COMPLEX_EMBEDDING_INT_COMBINATION_RE_IM_MUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_MUL_RID] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `Re(y((e:num->A->complex) i)) + Im(y(e i)) =
      --sum {j:num | j < n} (\j. (m:num->num->real) i j * (t:num->real) j)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN EXPAND_TAC "v" THEN REWRITE_TAC[REAL_NEG_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[RE_ADD; IM_ADD] THEN
    ONCE_REWRITE_TAC
     [REAL_ARITH `(a + u) + (b + v) = (a + b) + (u + v):real`] THEN
    ASM_REWRITE_TAC[GSYM real_sub] THEN
    SIMP_TAC[GSYM SUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {j:num | j < n} (\j. abs((m:num->num->real) i j))` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[REAL_RING `f * m - m * t:real = (f - t) * m`; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `(t:num->real) j` FLOOR) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] COMPLEX_EMBEDDINGS_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i. i < n /\ (e:num->A->complex) i = s` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?p. p < n /\
        (e:num->A->complex) p = RESTRICTION (ring_carrier k) (cnj o s)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "cl" (fun th -> MP_TAC(SPEC `p:num` th) THEN
                              MP_TAC(SPEC `i:num` th)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM; GSYM CNJ_ADD; RE_CNJ; IM_CNJ] THEN
  MP_TAC(SPEC `(s:A->complex) b + y s` COMPLEX_NORM_LE_RE_IM) THEN
  REAL_ARITH_TAC);;

(* ARCH_LOCAL_HEIGHT_CNJ_EMBEDDING: the archimedean local height of an       *)
(* adelic GL2 matrix is the same at a complex embedding s and at its         *)
(* conjugate (re-proves the locals t3_cnj_height and t3_conj of              *)
(* INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER, which keeps its copies).      *)
let ARCH_LOCAL_HEIGHT_CNJ_EMBEDDING =
  let mat_entries_carrier = prove
   (`!(k:A ring)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) i j.
       g IN group_carrier(general_linear_group(adele_ring k)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> FST(g$i$j) IN ring_carrier(infinite_adele_ring k) /\
           FST((ring_matrix_inv (adele_ring k) g)$i$j) IN
           ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> FST(h$i$j) IN ring_carrier(infinite_adele_ring (k:A ring))`
    MP_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                  DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS_FST_SND] THEN SIMP_TAC[];
      ASM_MESON_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_INV]]) in
  let cnj_height_mat2 = prove
   (`!a b c d:complex.
          arch_local_height (ring_mat2 (cnj a) (cnj b) (cnj c) (cnj d)) =
          arch_local_height (ring_mat2 a b c d)`,
    REWRITE_TAC[arch_local_height; RING_MAT2_COMPONENT;
                COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_NORM_CNJ; GSYM CNJ_MUL;
                GSYM CNJ_SUB]) in
  let cnj_entries = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       s IN complex_embeddings k
       ==> FST(x$1$1) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$1$1) s) /\
           FST(x$1$2) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$1$2) s) /\
           FST(x$2$1) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$2$1) s) /\
           FST(x$2$2) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$2$2) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST((x:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
                   (RESTRICTION (ring_carrier k) (cnj o s)) =
                cnj(FST(x$i$j) s)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `i:num`; `j:num`] mat_entries_carrier) THEN
      ASM_REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[FORALL_1_2_2] THEN SIMP_TAC[]]) in
  prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       s IN complex_embeddings k
       ==> arch_local_height
            (lambda i j. FST(x$i$j) (RESTRICTION (ring_carrier k) (cnj o s))) =
           arch_local_height (lambda i j. FST(x$i$j) s)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATRIX_LAMBDA_FST_MAT2; cnj_entries; cnj_height_mat2]);;

(* CENTRE_CUT_SIEGEL_SET_CENTRAL_SCALAR_EXISTS: a level-zero adelic GL2      *)
(* matrix with archimedean height and window bounds (c, u) is moved into the *)
(* centre-cut Siegel set with determinant window [d1,d2] by a central scalar *)
(* (re-proves the local t3_det_eval of                                       *)
(* INTEGRAL_WINDOWED_SIEGEL_SET_COMPACT_COVER).                              *)
let CENTRE_CUT_SIEGEL_SET_CENTRAL_SCALAR_EXISTS =
  let mat_det_eval = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       s IN complex_embeddings k
       ==> ring_matrix_det complex_ring
            ((lambda i j. FST(x$i$j) s):complex^2^2) =
           FST(ring_matrix_det (adele_ring k) x) s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `complex_ring`;
      `\y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         FST y (s:A->complex)`;
      `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADELE_FST_EVAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_matrix_map]) in
  prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real)
      (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ &0 < d2 /\ d1 <= d2 /\
       h IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
       (!s:A->complex.
          s IN complex_embeddings k
          ==> c <= arch_local_height (lambda i j. FST(h$i$j) s) /\
              arch_window_sq (lambda i j. FST(h$i$j) s) <= u pow 2)
       ==> ?z. ring_unit (adele_ring k) z /\
               ring_matrix_mul (adele_ring k) h
                (ring_matrix_scalar (adele_ring k) z) IN
               centre_cut_siegel_set k c u d1 d2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        adelic_level_zero k (ring_carrier(ring_of_integers(k:A ring)))` THEN
      SIMP_TAC[adelic_level_zero; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      mat_det_eval) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (ring_matrix_det (adele_ring k)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_matrix_det (adele_ring k)
      (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
      IDELE_FST_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `FST(ring_matrix_det (adele_ring k)
        (h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) IN
        ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (adele_ring k) (ring_matrix_det (adele_ring k)
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` THEN
      REWRITE_TAC[ring_unit; adele_ring; PROD_RING; IN_CROSS] THEN
      SIMP_TAC[] THEN SIMP_TAC[IN_CROSS_FST_SND];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\s:A->complex. norm(FST(ring_matrix_det (adele_ring k)
        (h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) s)`;
       `complex_embeddings(k:A ring)`] UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:real`) THEN
    SUBGOAL_THEN `ring_unit (adele_ring k)
       (RESTRICTION (complex_embeddings k)
         (\s. Cx(sqrt(d2 / norm(FST(ring_matrix_det (adele_ring k)
        (h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) s)))),
        ring_1(finite_adele_ring(ring_of_integers(k:A ring))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `FST(ring_matrix_det (adele_ring k)
        (h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`;
         `\t. sqrt(d2 / t)`;
         `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]
        RING_UNIT_ADELE_NORM_FUNCTION) THEN
      REWRITE_TAC[RING_UNIT_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SQRT_EQ_0; REAL_DIV_EQ_0; COMPLEX_NORM_0; DE_MORGAN_THM;
                   REAL_LT_IMP_NZ] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_ZERO];
      ALL_TAC] THEN
    EXISTS_TAC `(RESTRICTION (complex_embeddings k)
         (\s. Cx(sqrt(d2 / norm(FST(ring_matrix_det (adele_ring k)
        (h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) s)))),
        ring_1(finite_adele_ring(ring_of_integers(k:A ring))))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_MUL_SCALAR THEN
    MAP_EVERY EXISTS_TAC [`&0:real`; `D:real`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SND] THEN
      MP_TAC(ISPEC `subring_generated
        (finite_adele_ring (ring_of_integers (k:A ring)))
        (integral_finite_adeles (ring_of_integers k))` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_POW2_ABS; SQRT_POW_2;
      REAL_LE_DIV; REAL_LT_IMP_LE; NORM_POS_LE; REAL_DIV_RMUL;
      COMPLEX_NORM_ZERO; REAL_LE_REFL]);;

(* GLOBAL_UPPER_UNIT_MOVE_ARCH_FLOOR_WINDOW: for kappa > 0 there are c > 0   *)
(* and u such that every adelic GL2 matrix x of arch height at least kappa   *)
(* has a global upper triangular unit move q(e,b) after which every complex  *)
(* embedding has local height >= c and window square <= u pow 2.             *)
let GLOBAL_UPPER_UNIT_MOVE_ARCH_FLOOR_WINDOW =
  let mat_entries_carrier = prove
   (`!(k:A ring)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) i j.
       g IN group_carrier(general_linear_group(adele_ring k)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> FST(g$i$j) IN ring_carrier(infinite_adele_ring k) /\
           FST((ring_matrix_inv (adele_ring k) g)$i$j) IN
           ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> FST(h$i$j) IN ring_carrier(infinite_adele_ring (k:A ring))`
    MP_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                  DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS_FST_SND] THEN SIMP_TAC[];
      ASM_MESON_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_INV]]) in
  let cnj_entries = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       s IN complex_embeddings k
       ==> FST(x$1$1) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$1$1) s) /\
           FST(x$1$2) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$1$2) s) /\
           FST(x$2$1) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$2$1) s) /\
           FST(x$2$2) (RESTRICTION (ring_carrier k) (cnj o s)) =
           cnj(FST(x$2$2) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST((x:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
                   (RESTRICTION (ring_carrier k) (cnj o s)) =
                cnj(FST(x$i$j) s)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `i:num`; `j:num`] mat_entries_carrier) THEN
      ASM_REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[FORALL_1_2_2] THEN SIMP_TAC[]]) in
  let mat_det_eval = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       s IN complex_embeddings k
       ==> ring_matrix_det complex_ring
            ((lambda i j. FST(x$i$j) s):complex^2^2) =
           FST(ring_matrix_det (adele_ring k) x) s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `complex_ring`;
      `\y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         FST y (s:A->complex)`;
      `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADELE_FST_EVAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_matrix_map]) in
  let map_mat2 = prove
   (`!(f:A->B) (m:A^2^2).
          ring_matrix_map f m =
          ring_mat2 (f(m$1$1)) (f(m$1$2)) (f(m$2$1)) (f(m$2$2))`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
                             RING_MAT2_COMPONENT]) in
  let upper_mul_fst_eval = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (e:A) (b:A) (s:A->complex).
       number_field k /\
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       e IN ring_carrier k /\ b IN ring_carrier k /\ s IN complex_embeddings k
       ==> (lambda i j.
             FST((ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k)
                     (ring_mat2 e b (ring_0 k) (ring_1 k))) x)$i$j) s)
           :complex^2^2 =
           ring_mat2 (s e * FST(x$1$1) s + s b * FST(x$2$1) s)
                     (s e * FST(x$1$2) s + s b * FST(x$2$2) s)
                     (FST(x$2$1) s) (FST(x$2$2) s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:A->complex)(ring_0 k) = Cx(&0) /\ s(ring_1 k) = Cx(&1)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
                COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k)
                   (ring_matrix_map (adele_map k)
                     (ring_mat2 e b (ring_0 k) (ring_1 (k:A ring))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        (lambda i j. FST(y$i$j) (s:A->complex)):complex^2^2 =
        ring_matrix_map (\w. FST w s) y`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ring_matrix_map]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISPECL [`adele_ring(k:A ring)`; `complex_ring`]
                   RING_MATRIX_MAP_MUL; RING_MATRIX_MUL] THEN
    REWRITE_TAC[map_mat2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS] THEN
    ASM_REWRITE_TAC[adele_map; infinite_adele_map; RESTRICTION; FST] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             RING_MAT2_EQ] THEN
    CONV_TAC COMPLEX_RING) in
  let lam_fst = prove
   (`!(x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
          (lambda i j. ((ring_matrix_map FST x)$i$j) s):complex^2^2 =
          lambda i j. FST(x$i$j) s`,
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map]) in
  let window_centre_adele = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (e:A).
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       e IN ring_carrier k
       ==> RESTRICTION (complex_embeddings k)
            (\s. s e *
                 ((FST(x$1$1) s * cnj(FST(x$2$1) s) +
                   FST(x$1$2) s * cnj(FST(x$2$2) s)) /
                  Cx(norm(FST(x$2$1) s) pow 2 +
                     norm(FST(x$2$2) s) pow 2)))
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `sg:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; o_THM; cnj_entries] THEN
    REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_ADD; CNJ_CX; CNJ_CNJ;
                COMPLEX_NORM_CNJ]) in
  let height_pos = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (s:A->complex).
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       s IN complex_embeddings k
       ==> &0 < arch_local_height (lambda i j. FST(x$i$j) s) /\
           ~(ring_matrix_det complex_ring
              ((lambda i j. FST(x$i$j) s):complex^2^2) = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `s:A->complex`] mat_det_eval) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IDELE_FST_COMPONENT_NONZERO THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; ARCH_LOCAL_HEIGHT_MAT2;
                  COMPLEX_RING_MATRIX_DET_MAT2] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
      MATCH_MP_TAC COMPLEX_NORM_SUMSQ_POS THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]]) in
  prove
   (`!(k:A ring) (kappa:real).
      number_field k /\ &0 < kappa
      ==> ?(c:real) (u:real).
           &0 < c /\
           !(x:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
             x IN group_carrier(general_linear_group(adele_ring k)) /\
             kappa <= arch_height k (ring_matrix_map FST x)
             ==> ?(e:A) (b:A).
                   ring_unit (ring_of_integers k) e /\
                   b IN ring_carrier(ring_of_integers k) /\
                   !(s:A->complex).
                     s IN complex_embeddings k
                     ==> c <= arch_local_height
                               (lambda i j.
                                 FST((ring_matrix_mul (adele_ring k)
                                      (ring_matrix_map (adele_map k)
                                        (ring_mat2 e b (ring_0 k) (ring_1 k)))
                                      x)$i$j) s) /\
                         arch_window_sq
                          (lambda i j.
                            FST((ring_matrix_mul (adele_ring k)
                                 (ring_matrix_map (adele_map k)
                                   (ring_mat2 e b (ring_0 k) (ring_1 k)))
                                 x)$i$j) s) <= u pow 2`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INFINITE_ADELE_INTEGER_TRANSLATE_BOUND) THEN
    DISCH_THEN(X_CHOOSE_TAC `r:real`) THEN
    MP_TAC(ISPECL [`k:A ring`; `kappa:real`]
      NUMBER_FIELD_UNIT_BALANCE_LOWER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `r:real`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
     `x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\s:A->complex. arch_local_height
        (lambda i j. FST((x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j) s)`) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARCH_LOCAL_HEIGHT_CNJ_EMBEDDING; height_pos] THEN
      UNDISCH_TAC
       `kappa <= arch_height k (ring_matrix_map FST
          (x:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` THEN
      REWRITE_TAC[arch_height; lam_fst] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `s:A->complex`] height_pos) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (ring_of_integers k) (e:A)` THEN
      REWRITE_TAC[ring_unit] THEN
      MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `e:A`] window_centre_adele) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!s:A->complex. s IN complex_embeddings k
        ==> norm(s(e:A) *
                 ((FST((x:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)$1$1) s *
                   cnj(FST(x$2$1) s) +
                   FST(x$1$2) s * cnj(FST(x$2$2) s)) /
                  Cx(norm(FST(x$2$1) s) pow 2 + norm(FST(x$2$2) s) pow 2)) +
                 s(b:A)) <= r`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN REWRITE_TAC[COMPLEX_ADD_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`e:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[upper_mul_fst_eval] THEN
    MP_TAC(SPECL
     [`FST((x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1)
           (s:A->complex)`;
      `FST((x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$2)
           (s:A->complex)`;
      `FST((x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$1)
           (s:A->complex)`;
      `FST((x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2)
           (s:A->complex)`;
      `(s:A->complex) (e:A)`; `(s:A->complex) (b:A)`; `Cx(&1)`]
     ARCH_LOCAL_HEIGHT_WINDOW_UPPER_MOVE) THEN
    REWRITE_TAC[COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `s:A->complex`] height_pos) THEN
      ASM_REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM MATRIX_LAMBDA_FST_MAT2] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

(* CENTRE_CUT_SIEGEL_SET_FINITE_COVER: for a number field k there are a      *)
(* finite set t of adelic GL2 matrices, c > 0 and u such that for all 0 < d2 *)
(* and d1 <= d2 the t-translates of the centre-cut Siegel set cover GL2 of   *)
(* the adeles modulo GL2(k) and the centre.                                  *)
let CENTRE_CUT_SIEGEL_SET_FINITE_COVER =
  let unit_pair = prove
   (`!(k:A ring) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       ring_unit (finite_adele_ring(ring_of_integers k)) a
       ==> ring_unit (adele_ring k) (ring_1(infinite_adele_ring k),a)`,
    SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1]) in
  let map_hom = prove
   (`!k:A ring. number_field k
       ==> ring_homomorphism (k,adele_ring k) (adele_map k)`,
    MESON_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism]) in
  let map_gl = prove
   (`!(k:A ring) (q:A^2^2).
       number_field k /\ q IN group_carrier(general_linear_group k)
       ==> ring_matrix_map (adele_map k) q IN
           group_carrier(general_linear_group(adele_ring k))`,
    MESON_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP; map_hom]) in
  let map_mul = prove
   (`!(k:A ring) (m1:A^2^2) (m2:A^2^2).
       number_field k /\ m1 IN group_carrier(general_linear_group k) /\
       m2 IN group_carrier(general_linear_group k)
       ==> ring_matrix_map (adele_map k) (ring_matrix_mul k m1 m2) =
           ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) m1)
             (ring_matrix_map (adele_map k) m2)`,
    SMT_TAC[RING_MATRIX_MAP_MUL; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
              map_hom]) in
  let diag_gl = prove
   (`!(k:A ring) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       ring_unit (finite_adele_ring(ring_of_integers k)) a
       ==> ring_mat2 (ring_1(infinite_adele_ring k),a) (ring_0(adele_ring k))
             (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
           group_carrier(general_linear_group(adele_ring k))`,
    REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP unit_pair) THEN
    SUBGOAL_THEN `(ring_1(infinite_adele_ring k),a) IN
                  ring_carrier(adele_ring(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO]) in
  let snd_adele_map = prove
   (`!(k:A ring) (b:A^2^2).
       ring_matrix_map SND (ring_matrix_map (adele_map k) b) =
       ring_matrix_map (finite_adele_map (ring_of_integers k,k) I) b`,
    REWRITE_TAC[ring_matrix_map; adele_map; CART_EQ] THEN
    SIMP_TAC[LAMBDA_BETA]) in
  let lam_eq = prove
   (`!(h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (h':(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (s:A->complex).
       ring_matrix_map FST h = ring_matrix_map FST h'
       ==> ((lambda i j. FST(h$i$j) s):complex^2^2) =
           (lambda i j. FST(h'$i$j) s)`,
    REWRITE_TAC[ring_matrix_map; CART_EQ] THEN SIMP_TAC[LAMBDA_BETA] THEN
    MESON_TAC[]) in
  let scal_parts = prove
   (`!(k:A ring) (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       ring_matrix_map SND (ring_matrix_scalar (adele_ring k)
          (ring_1(infinite_adele_ring k),s)) =
       (ring_matrix_scalar (finite_adele_ring(ring_of_integers k)) s
        :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) /\
       ring_matrix_map FST (ring_matrix_scalar (adele_ring k)
          (ring_1(infinite_adele_ring k),s)) =
       (ring_matrix_scalar (infinite_adele_ring k)
          (ring_1(infinite_adele_ring k)):((A->complex)->complex)^2^2)`,
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT;
             RING_MATRIX_SCALAR_COMPONENT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING]) in
  let gl_mul = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)) in
  let mul_assoc3 = prove
   (`!(r:B ring) (p:B^N^N) b q x.
       p IN group_carrier(general_linear_group r) /\
       b IN group_carrier(general_linear_group r) /\
       q IN group_carrier(general_linear_group r) /\
       x IN group_carrier(general_linear_group r)
       ==> ring_matrix_mul r (ring_matrix_mul r (ring_matrix_mul r p b) q) x =
           ring_matrix_mul r p (ring_matrix_mul r b (ring_matrix_mul r q x))`,
    REWRITE_TAC[GSYM gl_mul] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]) in
  let mul_bridge = prove
   (`!(r:B ring) (p:B^N^N) y d x w.
       p IN group_carrier(general_linear_group r) /\
       y IN group_carrier(general_linear_group r) /\
       d IN group_carrier(general_linear_group r) /\
       x IN group_carrier(general_linear_group r) /\
       w IN group_carrier(general_linear_group r) /\
       ring_matrix_mul r y d = ring_matrix_mul r x w
       ==> ring_matrix_mul r (ring_matrix_mul r p y) d =
           ring_matrix_mul r (ring_matrix_mul r p x) w`,
    REWRITE_TAC[GSYM gl_mul] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]) in
  let mul_central = prove
   (`!(r:B ring) (h:B^N^N) c d.
       h IN group_carrier(general_linear_group r) /\
       d IN group_carrier(general_linear_group r) /\ ring_unit r c
       ==> ring_matrix_mul r (ring_matrix_mul r h (ring_matrix_scalar r c)) d =
           ring_matrix_mul r (ring_matrix_mul r h d) (ring_matrix_scalar r c)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:B ring`; `c:B`; `d:B^N^N`] RING_MATRIX_SCALAR_CENTRAL)
      THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ring_unit; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(ring_matrix_scalar r c:B^N^N) IN
                  group_carrier(general_linear_group r)` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[GSYM gl_mul] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
    TRY(AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC)) in
  let inv_parts = prove
   (`!(k:A ring)
      (m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       m IN group_carrier(general_linear_group(adele_ring k))
       ==> ring_matrix_map FST (ring_matrix_inv (adele_ring k) m) =
           ring_matrix_inv (infinite_adele_ring k) (ring_matrix_map FST m) /\
           ring_matrix_map SND (ring_matrix_inv (adele_ring k) m) =
           ring_matrix_inv (finite_adele_ring(ring_of_integers k))
             (ring_matrix_map SND m)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]) in
  let mul_parts = prove
   (`!(k:A ring)
      (m1:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (m2:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       ring_matrix (adele_ring k) m1 /\ ring_matrix (adele_ring k) m2
       ==> ring_matrix_map FST (ring_matrix_mul (adele_ring k) m1 m2) =
           ring_matrix_mul (infinite_adele_ring k) (ring_matrix_map FST m1)
             (ring_matrix_map FST m2) /\
           ring_matrix_map SND (ring_matrix_mul (adele_ring k) m1 m2) =
           ring_matrix_mul (finite_adele_ring(ring_of_integers k))
             (ring_matrix_map SND m1) (ring_matrix_map SND m2)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]) in
  let move_parts = prove
   (`!(k:A ring)
      (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) a s.
       x IN group_carrier(general_linear_group(adele_ring k)) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) a /\
       ring_unit (finite_adele_ring(ring_of_integers k)) s
       ==> ring_matrix_map FST
            (ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) x (ring_matrix_scalar
                (adele_ring k) (ring_1(infinite_adele_ring k),s)))
              (ring_matrix_inv (adele_ring k)
                (ring_mat2 (ring_1(infinite_adele_ring k),a)
                  (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k))))) = ring_matrix_map FST x /\
           ring_matrix_map SND
            (ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) x (ring_matrix_scalar
                (adele_ring k) (ring_1(infinite_adele_ring k),s)))
              (ring_matrix_inv (adele_ring k)
                (ring_mat2 (ring_1(infinite_adele_ring k),a)
                  (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k))))) =
           ring_matrix_mul (finite_adele_ring(ring_of_integers k))
            (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
              (ring_matrix_map SND x)
              (ring_matrix_scalar (finite_adele_ring(ring_of_integers k)) s))
            (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
              (ring_mat2 a (ring_0(finite_adele_ring(ring_of_integers k)))
                (ring_0(finite_adele_ring(ring_of_integers k)))
                (ring_1(finite_adele_ring(ring_of_integers k)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar (adele_ring k) (ring_1(infinite_adele_ring k),s)
       :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring))) /\
      ring_mat2 (ring_1(infinite_adele_ring k),a) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k))` STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; unit_pair; diag_gl];
           ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring k)
                   (ring_matrix_map FST (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` ASSUME_TAC
    THENL
     [UNDISCH_TAC `(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
      REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
      MESON_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
    ASM_SIMP_TAC[mul_parts; inv_parts; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
      GENERAL_LINEAR_GROUP_RING_MATRIX_MUL;
        GENERAL_LINEAR_GROUP_RING_MATRIX_INV;
      scal_parts; RING_MATRIX_MAP_MAT2] THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DIAG; RING_UNIT_1; RING_INV_1;
      RING_MATRIX_SCALAR_1; GSYM RING_MATRIX_1_MAT2; RING_MATRIX_MUL_RID]) in
  prove
   (`!(k:A ring).
       number_field k
       ==> ?(t:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
            (c:real) (u:real).
             FINITE t /\
             t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
             &0 < c /\
             !(d1:real) (d2:real).
               &0 < d2 /\ d1 <= d2
               ==> covers_mod_centre k
                    (UNIONS
                      (IMAGE (\x. IMAGE (\h. ring_matrix_mul (adele_ring k) h x)
                                        (centre_cut_siegel_set k c u d1 d2))
                             t))`,
    (GEN_TAC THEN DISCH_TAC) THEN
    (MP_TAC(ISPEC `k:A ring` ADELIC_HEIGHT_GLOBAL_POINTS_MUL_LOWER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hf")))) THEN
    (MP_TAC(ISPEC `k:A ring` ADELE_GL2_FINITE_COMPONENT_REDUCTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `R:((A->bool)->(num->A->
      bool)#(num->A->bool)->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "red"))))) THEN
    (MP_TAC(ISPECL [`k:A ring`; `R:((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->bool`]
     ADELIC_HEIGHT_FINITE_REDUCTION_ARCH_HEIGHT_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `M:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b1")))) THEN
    (MP_TAC(ISPECL [`k:A ring`; `c0 / M:real`]
     GLOBAL_UPPER_UNIT_MOVE_ARCH_FLOOR_WINDOW) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN DISCH_THEN(X_CHOOSE_THEN `c:real`
     (X_CHOOSE_THEN `u:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b5")))))
       THEN
    (EXISTS_TAC
     `IMAGE (\a:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
              ring_mat2 (ring_1(infinite_adele_ring k),a)
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k))) R` THEN
    EXISTS_TAC `c:real` THEN EXISTS_TAC `u:real` THEN ASM_REWRITE_TAC[]) THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC]) THEN
    (CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC diag_gl THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (MAP_EVERY X_GEN_TAC [`d1:real`; `d2:real`] THEN STRIP_TAC THEN
    REWRITE_TAC[covers_mod_centre] THEN X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC)
        THEN
    (USE_THEN "hf" (MP_TAC o SPEC `x:(((A->complex)->complex)# ((A->bool)->
      (num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:A^2^2` STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k) (q1:A^2^2)) (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL; map_gl];
      ABBREV_TAC `x1 = ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map k) (q1:A^2^2)) (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]) THEN
    (USE_THEN "red" (MP_TAC o SPEC `x1:(((A->complex)->complex)# ((A->bool)->
      (num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      (X_CHOOSE_THEN `b:A^2^2`
     (X_CHOOSE_THEN `s:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
       STRIP_ASSUME_TAC)))) THEN
    (USE_THEN "b1" (MP_TAC o SPECL [`x1:(((A->complex)->complex)# ((A->bool)->
      (num->A->bool)#(num->A->bool)->bool))^2^2`; `a:(A->bool)->(num->A->bool)#
        (num->A->bool)->bool`; `b:A^2^2`; `s:(A->bool)->(num->A->bool)#(num->A->
          bool)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
       (ring_matrix_map (adele_map k) (b:A^2^2)) (x1:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_map SND (ring_matrix_mul (adele_ring k)
       (ring_matrix_map (adele_map k) (b:A^2^2)) x1) =
      ring_matrix_mul (finite_adele_ring(ring_of_integers k))
       (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I) b)
       (ring_matrix_map SND x1)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL; map_gl; mul_parts;
                   GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; snd_adele_map];
      ABBREV_TAC `x2 = ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map k) (b:A^2^2)) (x1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]) THEN
    (USE_THEN "b5" (MP_TAC o SPEC `x2:(((A->complex)->complex)# ((A->bool)->
      (num->A->bool)#(num->A->bool)->bool))^2^2`) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))) THEN
    (SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers k)) (a:(A->
      bool)->(num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_mat2 (ring_1(infinite_adele_ring k),a)
      (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
         group_carrier(general_linear_group(adele_ring k)) /\
      (ring_matrix_scalar (adele_ring k) (ring_1(infinite_adele_ring
        k),s):(((A->complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
            k)) /\
      ring_unit (adele_ring k) (ring_1(infinite_adele_ring k),s:(A->bool)->
        (num->A->bool)#(num->A->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[diag_gl; IN_GENERAL_LINEAR_GROUP_SCALAR; unit_pair];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_mat2 e v (ring_0 (k:A ring)) (ring_1 k) IN
       group_carrier(general_linear_group k) /\
      ring_matrix_map (adele_map k) (ring_mat2 e v (ring_0 k) (ring_1 k)) IN
        adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
      ring_matrix_map (adele_map k) (ring_mat2 e v (ring_0 k) (ring_1 k)) IN
        group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[UPPER_UNIPOTENT_UNIT_ADELIC_LEVEL_ZERO; map_gl]; ALL_TAC])
       THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
      k) (x2:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k)
          (ring_1(infinite_adele_ring k),s)))
       (ring_matrix_inv (adele_ring k) (ring_mat2 (ring_1(infinite_adele_ring
         k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k)))) IN
         group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_map FST (ring_matrix_mul (adele_ring k) (ring_matrix_mul
        (adele_ring k) (x2:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k)
            (ring_1(infinite_adele_ring k),s)))
       (ring_matrix_inv (adele_ring k) (ring_mat2 (ring_1(infinite_adele_ring
         k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k))))) = ring_matrix_map FST
         (x2:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2) /\
      ring_matrix_map SND (ring_matrix_mul (adele_ring k) (ring_matrix_mul
        (adele_ring k) (x2:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k)
            (ring_1(infinite_adele_ring k),s)))
       (ring_matrix_inv (adele_ring k) (ring_mat2 (ring_1(infinite_adele_ring
         k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k))))) =
      ring_matrix_mul (finite_adele_ring(ring_of_integers k)) (ring_matrix_mul
        (finite_adele_ring(ring_of_integers k)) (ring_matrix_map SND x2)
        (ring_matrix_scalar (finite_adele_ring(ring_of_integers k)) s))
       (ring_matrix_inv (finite_adele_ring(ring_of_integers k)) (ring_mat2 a
         (ring_0(finite_adele_ring(ring_of_integers k)))
           (ring_0(finite_adele_ring(ring_of_integers k)))
         (ring_1(finite_adele_ring(ring_of_integers k))))) /\
      ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k) (x2:(((A->complex)->complex)# ((A->
          bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (ring_matrix_scalar
            (adele_ring k) (ring_1(infinite_adele_ring k),s)))
       (ring_matrix_inv (adele_ring k) (ring_mat2 (ring_1(infinite_adele_ring
         k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k))))) (ring_mat2
         (ring_1(infinite_adele_ring k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k))) =
      ring_matrix_mul (adele_ring k) x2 (ring_matrix_scalar (adele_ring k)
        (ring_1(infinite_adele_ring k),s))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[move_parts; GENERAL_LINEAR_GROUP_RING_MATRIX_MUL;
                   GENERAL_LINEAR_GROUP_RING_MATRIX_INV]; ALL_TAC]) THEN
    (ABBREV_TAC `y = ring_matrix_mul (adele_ring k) (ring_matrix_mul
      (adele_ring k) (x2:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring k)
          (ring_1(infinite_adele_ring k),s)))
       (ring_matrix_inv (adele_ring k) (ring_mat2 (ring_1(infinite_adele_ring
         k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k))))`) THEN
    (SUBGOAL_THEN `(y:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2) IN adelic_level_zero k
        (ring_carrier(ring_of_integers k))`
    ASSUME_TAC THENL
     [REWRITE_TAC[adelic_level_zero; IN_ELIM_THM; GSYM ring_matrix_map] THEN
      ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map
      k) (ring_mat2 e v (ring_0 k) (ring_1 k))) (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
      ring_matrix_map FST (ring_matrix_mul (adele_ring k) (ring_matrix_map
        (adele_map k) (ring_mat2 e v (ring_0 k) (ring_1 k))) y) =
      ring_matrix_map FST (ring_matrix_mul (adele_ring k) (ring_matrix_map
        (adele_map k) (ring_mat2 e v (ring_0 k) (ring_1 k))) x2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
          ADELIC_LEVEL_ZERO_SUBGROUP) THEN
        REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[mul_parts; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
      `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (ring_mat2
        e v (ring_0 (k:A ring)) (ring_1 k))) (y:(((A->complex)->complex)# ((A->
          bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
      CENTRE_CUT_SIEGEL_SET_CENTRAL_SCALAR_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP lam_eq th]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:((A->complex)->complex)# ((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC)]) THEN
    (EXISTS_TAC `ring_matrix_mul k (ring_matrix_mul k (ring_mat2 e v (ring_0
      (k:A ring)) (ring_1 k)) (b:A^2^2)) (q1:A^2^2)` THEN EXISTS_TAC `ring_mul
        (adele_ring k) (ring_1(infinite_adele_ring k),s) (z:((A->complex)->
          complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    SUBGOAL_THEN `ring_matrix_mul k (ring_mat2 e v (ring_0 (k:A ring)) (ring_1
      k)) (b:A^2^2) IN group_carrier(general_linear_group k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
      ASM_SIMP_TAC[RING_UNIT_MUL];
      ALL_TAC]) THEN
    (REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN CONJ_TAC
      THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k) (ring_mat2 e v (ring_0 (k:A ring)) (ring_1
        k))) (y:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) (ring_matrix_scalar (adele_ring k) (z:((A->
            complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->
              bool)):(((A->complex)->complex)# ((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]]) THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map
      k) (ring_mat2 e v (ring_0 (k:A ring)) (ring_1 k))) (x2:(((A->complex)->
        complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
          group_carrier(general_linear_group(adele_ring k)) /\
            (ring_matrix_scalar (adele_ring k) (z:((A->complex)->complex)# ((A->
              bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
                complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->
                  bool))^2^2) IN group_carrier(general_linear_group(adele_ring
                    k))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL;
       IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map
      k) (ring_matrix_mul k (ring_matrix_mul k (ring_mat2 e v (ring_0 (k:A
        ring)) (ring_1 k)) (b:A^2^2)) (q1:A^2^2))) (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (ring_mat2
        e v (ring_0 (k:A ring)) (ring_1 k))) (x2:(((A->complex)->complex)# ((A->
          bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[map_mul; mul_assoc3; map_gl;
       GENERAL_LINEAR_GROUP_RING_MATRIX_MUL]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(ring_matrix_scalar (adele_ring k) (ring_mul (adele_ring k)
      (ring_1(infinite_adele_ring k),s) (z:((A->complex)->complex)# ((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))):(((A->complex)->complex)# ((A->
          bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
        (ring_1(infinite_adele_ring k),s):(((A->complex)->complex)# ((A->bool)->
          (num->A->bool)#(num->A->bool)->bool))^2^2) (ring_matrix_scalar
            (adele_ring k) (z:((A->complex)->complex)# ((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)):(((A->complex)->complex)# ((A->
                bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` SUBST1_TAC
                  THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
      k) (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k)
        (ring_mat2 e v (ring_0 (k:A ring)) (ring_1 k))) (y:(((A->complex)->
          complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
            (ring_matrix_scalar (adele_ring k) (z:((A->complex)->complex)# ((A->
              bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
                complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->
                  bool))^2^2)) (ring_mat2 (ring_1(infinite_adele_ring k),a)
                    (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k)):(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map k) (ring_mat2 e v (ring_0 (k:A ring))
          (ring_1 k))) (x2:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2)) (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) (ring_1(infinite_adele_ring
                k),s):(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2) (ring_matrix_scalar (adele_ring
                    k) (z:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)):(((A->complex)->complex)# ((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
                          SUBST1_TAC THENL
     [MP_TAC(ISPECL [`adele_ring(k:A ring)`; `ring_matrix_mul (adele_ring k)
       (ring_matrix_map (adele_map k) (ring_mat2 e v (ring_0 (k:A ring))
         (ring_1 k))) (y:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
           (num->A->bool)->bool))^2^2)`; `z:((A->complex)->complex)# ((A->
             bool)->(num->A->bool)#(num->A->bool)->bool)`; `(ring_mat2
               (ring_1(infinite_adele_ring k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k)):(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`] mul_central)
           THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`adele_ring(k:A ring)`; `ring_matrix_map (adele_map k)
        (ring_mat2 e v (ring_0 (k:A ring)) (ring_1 k))`; `y:(((A->complex)->
          complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
            `(ring_mat2 (ring_1(infinite_adele_ring k),a) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring k)):(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`; `x2:(((A->
           complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->
             bool))^2^2`; `(ring_matrix_scalar (adele_ring k)
               (ring_1(infinite_adele_ring k),s):(((A->complex)->complex)# ((A->
                 bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
                   mul_bridge) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(REWRITE_RULE[gl_mul] (ISPECL [`general_linear_group(adele_ring(k:A
        ring)):((((A->complex)->complex)# ((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)group`;
        `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k)
          (ring_mat2 e v (ring_0 (k:A ring)) (ring_1 k))) (x2:(((A->complex)->
            complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
              `(ring_matrix_scalar (adele_ring k) (ring_1(infinite_adele_ring
                k),s):(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)`; `(ring_matrix_scalar
                    (adele_ring k) (z:((A->complex)->complex)# ((A->bool)->
                      (num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
                        complex)# ((A->bool)->(num->A->bool)#(num->A->bool)->
                          bool))^2^2)`] GROUP_MUL_ASSOC)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC]) THEN
    (REFL_TAC));;
