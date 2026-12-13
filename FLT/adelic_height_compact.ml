(* ========================================================================= *)
(* The adelic height H on GL_2(A_k) of a number field k under right          *)
(* multiplication by a compact set. H(1) = 1 (ADELIC_HEIGHT_RING_MATRIX_1);  *)
(* H(b g) = |b11| / |b22| H(g) for an upper triangular b                     *)
(* (ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL); H > 0 on GL_2(A_k)                  *)
(* (ADELIC_HEIGHT_POS); the maximal compact subgroup K0 is compact           *)
(* (COMPACT_IN_ADELIC_MAXIMAL_COMPACT); and for a compact set c there are    *)
(* kappa, B > 0 with kappa H(g) <= H(g x) <= B H(g) for all g in GL_2(A_k)   *)
(* and x in c (ADELIC_HEIGHT_MUL_COMPACT_BOUNDS): write g = b u (Iwasawa),   *)
(* so H(g x) = H(g) H(u x), and H attains a positive minimum and a maximum   *)
(* on the compact set K0 c.                                                  *)
(* ========================================================================= *)

needs "FLT/automorphic.ml";;
needs "FLT/adele_gltopology.ml";;

(* ------------------------------------------------------------------------- *)
(* The height of the identity matrix.                                        *)
(* ------------------------------------------------------------------------- *)

let ADELIC_HEIGHT_RING_MATRIX_1 = prove
 (`!k:A ring.
        number_field k
        ==> adelic_height k
             (ring_matrix_1 (adele_ring k)
              :(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
            &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[ADELIC_HEIGHT_DIAG_ONE; RING_UNIT_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`;
                 `ring_1(adele_ring(k:A ring))`] IDELE_NORM_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`]
         IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
  SPEC_TAC(`idele_norm k (ring_1(adele_ring(k:A ring)))`,`n:real`) THEN
  GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH `(n:real) = n * n <=> n * (n - &1) = &0`; REAL_ENTIRE]
      THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Left Borel factor: H(b g) = |b11| / |b22| * H(g).                         *)
(* ------------------------------------------------------------------------- *)

let ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL = prove
 (`!(k:A ring)
     (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        b IN group_carrier(general_linear_group(adele_ring k)) /\
        b$2$1 = ring_0(adele_ring k) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> adelic_height k (ring_matrix_mul (adele_ring k) b g) =
            idele_norm k (b$1$1) / idele_norm k (b$2$2) * adelic_height k g`,
  let ut_units = prove
   (`!r (b:A^2^2).
       b IN group_carrier(general_linear_group r) /\ b$2$1 = ring_0 r
       ==> b$1$1 IN ring_carrier r /\ b$1$2 IN ring_carrier r /\
           b$2$2 IN ring_carrier r /\
           ring_unit r (b$1$1) /\ ring_unit r (b$2$2)`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
      IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_unit r (ring_sub r (ring_mul r a d) (ring_mul r (b:A) (ring_0 r)))`
    THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                      RING_UNIT_MUL_EQ]) in
  let ut_factor = prove
   (`!r u w v:A.
       u IN ring_carrier r /\ w IN ring_carrier r /\ v IN ring_carrier r /\
       ring_unit r u /\ ring_unit r v
       ==> ring_mat2 u w (ring_0 r) v =
           ring_matrix_mul r
            (ring_mat2 (ring_mul r u (ring_inv r v)) (ring_0 r) (ring_0 r)
                       (ring_1 r))
            (ring_mat2 v (ring_mul r w (ring_mul r (ring_inv r u) v))
                       (ring_0 r) v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (MP_TAC o C SPEC (ISPEC `r:A ring` RING_MUL_LINV))
     [`u:A`; `v:A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_0; RING_1];
                    DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_INV) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    SPEC_TAC(`ring_inv r (u:A)`,`i:A`) THEN
    SPEC_TAC(`ring_inv r (v:A)`,`j:A`) THEN
    REPEAT STRIP_TAC THEN
    W(fun (asl,w) ->
      let eqs = filter is_eq (map (concl o snd) asl) in
      let t0 = itlist (curry mk_imp) eqs w in
      MP_TAC(SPEC_ALL(RING_RULE(list_mk_forall(frees t0,t0))))) THEN
    ASM_REWRITE_TAC[]) in
  let idn_div = prove
   (`!(k:A ring) u v.
       number_field k /\ ring_unit (adele_ring k) u /\
       ring_unit (adele_ring k) v
       ==> idele_norm k (ring_mul (adele_ring k) u (ring_inv (adele_ring k) v))
           =
           idele_norm k u / idele_norm k v`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`]
           ADELIC_HEIGHT_DIAG_ONE) THEN
    ASM_SIMP_TAC[RING_UNIT_1; GSYM RING_MATRIX_1_MAT2;
        ADELIC_HEIGHT_RING_MATRIX_1] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_inv (adele_ring k)
        (v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))`;
        `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `ring_inv (adele_ring k)
        (v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))`] IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV] THEN
    SPEC_TAC(`idele_norm (k:A ring)
               (ring_mul (adele_ring k) u (ring_inv (adele_ring k) v))`,
             `x:real`) THEN
    SPEC_TAC(`idele_norm (k:A ring) (ring_inv (adele_ring k) v)`,`y:real`) THEN
    SPEC_TAC(`idele_norm (k:A ring) u`,`z:real`) THEN
    SPEC_TAC(`idele_norm (k:A ring) v`,`w:real`) THEN
    CONV_TAC REAL_FIELD) in
  let glmul = prove
   (`!r (x:A^N^N) y.
       x IN group_carrier(general_linear_group r) /\
       y IN group_carrier(general_linear_group r)
       ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r)`,
    MESON_TAC[GROUP_MUL; GENERAL_LINEAR_GROUP]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring(k:A ring)`; `b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] ut_units) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    ring_mat2 (b$1$1) (b$1$2) (ring_0(adele_ring(k:A ring))) (b$2$2)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_MAT2_COMPONENT]] THEN
  MP_TAC(ISPECL [`adele_ring(k:A ring)`; `(b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1`;
                 `(b:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->
                         bool))^2^2)$1$2`; `(b:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->
                         bool))^2^2)$2$2`] ut_factor) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) ((b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$2)
     (ring_mul (adele_ring k) (ring_inv (adele_ring k) (b$1$1)) (b$2$2)) IN
    ring_carrier(adele_ring(k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  MP_TAC(ASSUME `(g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring(k:A ring)))`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_MATRIX_MUL_ASSOC o
    rand o lhs o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MUL; RING_INV; RING_0; RING_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ADELIC_HEIGHT_DIAG_ONE_MUL o
    lhs o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    MATCH_MP_TAC glmul THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MUL; RING_INV; RING_0;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_UNIT_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ADELIC_HEIGHT_UPPER_SCALAR_MUL; RING_MUL; RING_INV] THEN
  ASM_SIMP_TAC[idn_div]);;

(* ------------------------------------------------------------------------- *)
(* The height is positive on GL_2(A_k).                                      *)
(* ------------------------------------------------------------------------- *)

let ADELIC_HEIGHT_POS = prove
 (`!(k:A ring)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> &0 < adelic_height k g`,
  let ut_units = prove
   (`!r (b:A^2^2).
       b IN group_carrier(general_linear_group r) /\ b$2$1 = ring_0 r
       ==> b$1$1 IN ring_carrier r /\ b$1$2 IN ring_carrier r /\
           b$2$2 IN ring_carrier r /\
           ring_unit r (b$1$1) /\ ring_unit r (b$2$2)`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
      IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_unit r (ring_sub r (ring_mul r a d) (ring_mul r (b:A) (ring_0 r)))`
    THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                      RING_UNIT_MUL_EQ]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] ADELE_GL2_IWASAWA)
          THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (X_CHOOSE_THEN `c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC))
           THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[ADELIC_HEIGHT_MUL_MAXIMAL_COMPACT] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `ring_matrix_1(adele_ring(k:A ring)):(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
            ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL) THEN
  MP_TAC(ISPECL [`adele_ring(k:A ring)`; `b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] ut_units) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k) (b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
                ring_matrix_1(adele_ring(k:A ring)):(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 IN
                group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_RID; ADELIC_HEIGHT_RING_MATRIX_1; REAL_MUL_RID]
      THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[IDELE_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* The maximal compact subgroup K0 of GL_2(A_k) is compact.                  *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_ADELIC_MAXIMAL_COMPACT = prove
 (`!k:A ring.
        number_field k
        ==> compact_in
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k
              :((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)`,
  let s0c = prove
   (`!k:A ring. number_field k
     ==> compact_in (adele_topology k)
          ({z | z IN ring_carrier (infinite_adele_ring k) /\
                !s. s IN complex_embeddings k
                    ==> norm((z:(A->complex)->complex) s) <= &1} CROSS
           integral_finite_adeles(ring_of_integers k))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN REPEAT DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
    MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; DEDEKIND_RING_OF_INTEGERS] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]) in
  let acpt = prove
   (`!k:A ring. number_field k
     ==> compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          {g:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
           g IN group_carrier (general_linear_group (adele_ring k)) /\
           !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> g$i$j IN
                     ({z | z IN ring_carrier (infinite_adele_ring k) /\
                           !s. s IN complex_embeddings k ==> norm(z s) <= &1}
                               CROSS
                      integral_finite_adeles(ring_of_integers k)) /\
                     ring_matrix_inv (adele_ring k) g$i$j IN
                     ({z | z IN ring_carrier (infinite_adele_ring k) /\
                           !s. s IN complex_embeddings k ==> norm(z s) <= &1}
                               CROSS
                      integral_finite_adeles(ring_of_integers k))}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (INST_TYPE [`:2`,`:N`] (ISPECL
     [`adele_ring(k:A ring)`; `adele_topology(k:A ring)`;
      `{z | z IN ring_carrier (infinite_adele_ring k) /\
            !s. s IN complex_embeddings k
                ==> norm((z:(A->complex)->complex) s) <= &1} CROSS
       integral_finite_adeles(ring_of_integers(k:A ring))`]
     COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN))) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; HAUSDORFF_SPACE_ADELE_TOPOLOGY;
                 s0c]) in
  let fc = prove
   (`!k:A ring i j. number_field k /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           infinite_adele_topology k)
          (\g:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
                  FST(g$i$j))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. FST(g$i$j)) = FST
            o (\g. g$i$j)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
       [`adele_ring(k:A ring)`; `adele_topology(k:A ring)`; `i:num`; `j:num`]
       CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[DIMINDEX_2; TOPSPACE_ADELE_TOPOLOGY];
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST]]) in
  let bc = prove
   (`!k:A ring. number_field k
     ==> closed_in (general_linear_topology (adele_ring k) (adele_topology k))
          {g:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
           g IN topspace
                (general_linear_topology (adele_ring k) (adele_topology k)) /\
           !s. s IN complex_embeddings k
               ==> complex_row_isometry
                    (ring_mat2 (FST(g$1$1) s) (FST(g$1$2) s)
                               (FST(g$2$1) s) (FST(g$2$2) s))}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology (adele_ring k) (adele_topology k):
       ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `k:A ring`;
      `\g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. FST(g$1$1)`;
              `\g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. FST(g$1$2)`;
      `\g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. FST(g$2$1)`;
              `\g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. FST(g$2$2)`]
     CLOSED_IN_INFINITE_ADELE_ROW_ISOMETRY) THEN
    ASM_SIMP_TAC[fc; ARITH]) in
  let inx = prove
   (`!(p:B#C) s t. p IN s CROSS t <=> FST p IN s /\ SND p IN t`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]) in
  let invb = prove
   (`!k:A ring (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) i j s.
       g IN group_carrier (general_linear_group (adele_ring k)) /\
       (!t. t IN complex_embeddings k
            ==> complex_row_isometry
                 (ring_mat2 (FST(g$1$1) t) (FST(g$1$2) t)
                            (FST(g$2$1) t) (FST(g$2$2) t))) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
       ==> norm(FST(ring_matrix_inv (adele_ring k) g$i$j) s) <= &1`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (adele_ring k,infinite_adele_ring k)
                   (FST:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)->(A->complex)->complex)` ASSUME_TAC
                       THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `infinite_adele_ring(k:A ring)`;
                   `FST:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)->(A->complex)->complex`;
                   `ring_mat2 a b c d:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
                           RING_MATRIX_MAP_INV) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:((A->complex)->complex)^2^2. m$i$j`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    REWRITE_TAC[adele_ring; PROD_RING; inx] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `FST(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`;
        `FST(b:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`;
        `FST(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`;
                   `FST(d:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))`]
                       INFINITE_ADELE_RING_MATRIX_INV_MAT2_EVAL) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->complex` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `complex_row_isometry (ring_mat2
        (FST(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)) s)
        (FST(b:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)) s)
                    (FST(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool)) s)
                        (FST(d:((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool)) s))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS)
        THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPLEX_ROW_ISOMETRY_MAT2]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; NORM_NEG;
                    REAL_MUL_LID]) in
  let ent = prove
   (`!r (g:B^2^2) i j.
       g IN group_carrier(general_linear_group r) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> g$i$j IN ring_carrier r /\ ring_matrix_inv r g$i$j IN ring_carrier
           r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group(r:B ring):(B^2^2)group`; `g:B^2^2`]
           GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:B^2^2) IN group_carrier(general_linear_group r)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    ASM_SIMP_TAC[DIMINDEX_2]) in
  let k0eq = prove
   (`!k:A ring. number_field k
     ==> adelic_maximal_compact k =
         {g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
          g IN topspace
               (general_linear_topology (adele_ring k) (adele_topology k)) /\
          !s. s IN complex_embeddings k
              ==> complex_row_isometry
                   (ring_mat2 (FST(g$1$1) s) (FST(g$1$2) s)
                              (FST(g$2$1) s) (FST(g$2$2) s))} INTER
         {g | g IN group_carrier (general_linear_group (adele_ring k)) /\
              !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                ==> g$i$j IN
                    ({z | z IN ring_carrier (infinite_adele_ring k) /\
                          !s. s IN complex_embeddings k ==> norm(z s) <= &1}
                     CROSS integral_finite_adeles(ring_of_integers k)) /\
                    ring_matrix_inv (adele_ring k) g$i$j IN
                    ({z | z IN ring_carrier (infinite_adele_ring k) /\
                          !s. s IN complex_embeddings k ==> norm(z s) <= &1}
                     CROSS integral_finite_adeles(ring_of_integers k))}`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[adelic_maximal_compact; ADELIC_LEVEL_ZERO_CARRIER_ENTRIES;
                 MATRIX_LAMBDA_FST_MAT2; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SUBGOAL_THEN `ring_carrier(adele_ring(k:A ring)) =
                  ring_carrier(infinite_adele_ring k) CROSS
                  ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL [REWRITE_TAC[adele_ring; PROD_RING]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; inx] THEN
    X_GEN_TAC `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `i:num`;
            `j:num`]
           ent) THEN
    ASM_REWRITE_TAC[inx] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS)
          THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC invb THEN ASM_REWRITE_TAC[]]) in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[k0eq] THEN
  MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_SIMP_TAC[bc; acpt]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant is continuous on GL_2(A_k).             *)
(* Local helpers: a map into a restricted product of unit groups is          *)
(* continuous when it and a pointwise inverse are continuous into the        *)
(* restricted product (lunits), so for the finite ideles (lfin), and the     *)
(* 2 x 2 determinant of a matrix with continuous entries is continuous       *)
(* (ldet2).                                                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_IDELE_NORM_DET = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclideanreal)
             (\g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
                  idele_norm k (ring_matrix_det (adele_ring k) g))`,
  let lunits = prove
   (`!k (tops:K->A topology) (R:K->A ring) (s:K->A->bool) (top:B topology)
       (f:B->K->A) (g:B->K->A).
          (!i. i IN k
               ==> topspace(tops i) = ring_carrier(R i) /\
                   open_in (tops i) (s i) /\ s i subring_of R i /\
                   open_in (subtopology (tops i) {x | ring_unit (R i) x})
                           {y | ring_unit (subring_generated (R i) (s i)) y}) /\
          continuous_map (top,restricted_product_topology k tops s) f /\
          continuous_map (top,restricted_product_topology k tops s) g /\
          (!x i. x IN topspace top /\ i IN k
                 ==> ring_mul (R i) (f x i) (g x i) = ring_1 (R i))
          ==> continuous_map
               (top,restricted_product_topology k
                     (\i. subtopology (tops i) {x | ring_unit (R i) x})
                     (\i. {y | ring_unit (subring_generated (R i) (s i)) y}))
               f`,
    (REPEAT GEN_TAC THEN
      REWRITE_TAC[FORALL_AND_THM;
                  TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
      STRIP_TAC) THEN
      (SUBGOAL_THEN
       `!i y:A. (i:K) IN k
                ==> (ring_unit (subring_generated ((R:K->A ring) i) (s i)) y <=>
                     y IN s i /\ ?z. z IN s i /\ ring_mul (R i) y z = ring_1 (R
                       i))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[SUBRING_GENERATED];
        ALL_TAC]) THEN
      (SUBGOAL_THEN `!i:K. i IN k ==> (s:K->A->bool) i SUBSET ring_carrier(R i)`
      ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC]) THEN
      (SUBGOAL_THEN
       `!x. x IN topspace top
            ==> (f:B->K->A) x IN topspace(restricted_product_topology k tops s)
              /\
                (g:B->K->A) x IN topspace(restricted_product_topology k tops s)`
      MP_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[continuous_map]) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC) THEN
      (REWRITE_TAC[continuous_map; TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY;
                  cartesian_product; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
                  IN_INTER] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
          ASM_SMT_TAC[];
          MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{i | i IN k /\ ~((f:B->K->A) x i IN s i)} UNION
                      {i | i IN k /\ ~((g:B->K->A) x i IN s i)}` THEN
          ASM_REWRITE_TAC[FINITE_UNION] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN ASM_SMT_TAC[]];
        ALL_TAC]) THEN
      (X_GEN_TAC `u:(K->A)->bool` THEN
      W(MP_TAC o PART_MATCH (lhand o rand) OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY o
        lhand o snd) THEN
      ANTS_TAC THENL [BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
        SUBST1_TAC] THEN
      BETA_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(f:B->K->A) x0`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool`
       (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
      DISCH_THEN(MP_TAC o REWRITE_RULE[OPEN_IN_SUBTOPOLOGY;
        RIGHT_IMP_EXISTS_THM;
                                       SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_TAC `w:K->A->bool`)) THEN
      (EXISTS_TAC
       `{x | x IN topspace top /\
             (f:B->K->A) x IN
             cartesian_product k
              (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                              (s i)) y}
                   then s i else w i)} INTER
        {x | x IN topspace top /\
             (g:B->K->A) x IN
             cartesian_product k
              (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                              (s i)) y}
                   then s i else topspace((tops:K->A topology) i))}` THEN
      REPEAT CONJ_TAC) THENL
      [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
        (MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `restricted_product_topology k (tops:K->A topology) s` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
        BETA_TAC THEN CONJ_TAC THENL
         [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
          FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
            FINITE_SUBSET)) THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
          COND_CASES_TAC THEN ASM_SMT_TAC[]]);
       RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM]) THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; cartesian_product] THEN
        REWRITE_TAC[COND_RAND; COND_EXPAND] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_ELIM_THM; IN_INTER]) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
        REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_RINV_UNIQUE; SUBSET;
          ring_unit];
       (REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
          free_in `x:B` (concl th) && is_comb(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "cartesian_product"
                                   with Failure _ -> false)) (concl th)))) THEN
        REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
      (RULE_ASSUM_TAC(fun th -> try MP (SPEC `i:K` th) (ASSUME `(i:K) IN k`)
                                with Failure _ -> th) THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_comb(concl th) && is_cond(rand(concl th))))) THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
      [FIRST_ASSUM(fun th -> if is_conj(concl th) && is_eq(rand(concl th)) &&
          lhs(rand(concl th)) = `(v:K->A->bool) i`
          then SUBST1_TAC(SYM(CONJUNCT2 th)) else failwith "no") THEN
        FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `(v:K->A->bool) i`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        EXISTS_TAC `(g:B->K->A) x i` THEN ASM_SIMP_TAC[];
       REWRITE_TAC[IN_INTER; IN_ELIM_THM; ring_unit] THEN REPEAT DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `(g:B->K->A) x i` THEN
          ASM_SIMP_TAC[]]]) in
  let lfin = prove
   (`!(r:A ring) (top:B topology) f.
          dedekind_domain r /\
          continuous_map (top,finite_adele_topology r) f /\
          continuous_map (top,finite_adele_topology r)
                         (\x. ring_inv (finite_adele_ring r) (f x)) /\
          (!x. x IN topspace top ==> ring_unit (finite_adele_ring r) (f x))
          ==> continuous_map (top,finite_idele_topology r) f`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}`;
        `adic_completion_field_topology (r:A ring)`;
        `\P. fraction_ring(adic_completion_ring (r:A ring) P)`;
        `\P:A->bool. IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P)
                             {a | ring_regular (adic_completion_ring r P) a})
                            (ring_carrier(adic_completion_ring r P))`;
        `top:B topology`;
        `f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `\x:B. ring_inv (finite_adele_ring (r:A ring))
                ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`]
       lunits) THEN
      BETA_TAC THEN
      REWRITE_TAC[GSYM finite_adele_topology; GSYM finite_idele_topology] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC) THENL
      [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY)
          THEN
        ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS;
                     SUBRING_ADIC_COMPLETION_INTEGERS];
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`x:B`; `P:A->bool`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_unit (finite_adele_ring r)
           ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
        REWRITE_TAC[FINITE_ADELE_RING] THEN BETA_TAC THEN
        DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
        ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]]) in
  let ldet2 = prove
   (`!(r:A ring) (top:A topology) (top':B topology) (f:B->A^2^2).
          topological_ring r top /\
          (!x. x IN topspace top' ==> ring_matrix r (f x)) /\
          (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> continuous_map (top',top) (\x. f x$i$j))
          ==> continuous_map (top',top) (\x. ring_matrix_det r (f x))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. ring_sub r (ring_mul r ((f:B->A^2^2) x$1$1) (f x$2$2))
                                 (ring_mul r (f x$1$2) (f x$2$1))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN BETA_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
        ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
        REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
        MP_TAC(ISPECL [`r:A ring`; `\i j. (f:B->A^2^2) x$i$j`]
          RING_DET_NUMSEG_2) THEN
        BETA_TAC THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[ARITH]; DISCH_THEN SUBST1_TAC THEN REFL_TAC];
        MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
        ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]) in
  (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topological_ring (adele_ring k) (adele_topology (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace(adele_topology (k:A ring)) = ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
    ABBREV_TAC
     `G = general_linear_topology (adele_ring k) (adele_topology k):
          ((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`)
              THEN
    (SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map (G,adele_topology k)
                 (\g:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
                      g$i$j) /\
                continuous_map (G,adele_topology k)
                 (\g:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
                      (ring_matrix_inv (adele_ring (k:A ring)) g)$i$j)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "G" THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
      ASM_REWRITE_TAC[DIMINDEX_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
          g IN topspace G
          ==> ring_matrix (adele_ring (k:A ring)) g /\
              ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) g)`
    ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                  IN_ELIM_THM];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `continuous_map (G,adele_topology k)
       (\g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
            ring_matrix_det (adele_ring (k:A ring)) g) /\
      continuous_map (G,adele_topology k)
       (\g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
            ring_matrix_det (adele_ring k) (ring_matrix_inv (adele_ring k) g))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
          `G:((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
          `\g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. g`]
          ldet2);
        MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
          `G:((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
          `\g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
               ring_matrix_inv (adele_ring (k:A ring)) g`]
          ldet2)] THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_INV];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `(\g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           idele_norm k (ring_matrix_det (adele_ring (k:A ring)) g)) =
      idele_norm k o (\g. ring_matrix_det (adele_ring k) g)`
    SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM] THEN
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN
    BETA_TAC THEN CONJ_TAC) THENL
    [(REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
               FST(ring_matrix_det (adele_ring (k:A ring)) x)) =
          FST o (\x. ring_matrix_det (adele_ring k) x)`
        SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `adele_topology (k:A ring)` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[ADELE_RING_UNIT_FST]]);
     (MATCH_MP_TAC lfin THEN BETA_TAC THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; ADELE_RING_UNIT_SND] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
               SND(ring_matrix_det (adele_ring (k:A ring)) x)) =
          SND o (\x. ring_matrix_det (adele_ring k) x)`
        SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `adele_topology (k:A ring)` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]];
        DISCH_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
            SND(ring_matrix_det (adele_ring (k:A ring))
                 (ring_matrix_inv (adele_ring k) x))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC
         `x:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
        DISCH_TAC THEN BETA_TAC THEN
        FIRST_ASSUM(MP_TAC o C MATCH_MP
         (ASSUME `(x:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
             topspace G`)) THEN
        STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_INV] THEN
        MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                       `finite_adele_ring (ring_of_integers (k:A ring))`]
                      RING_HOMOMORPHISM_SND) THEN
        REWRITE_TAC[GSYM adele_ring] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
        ASM_SIMP_TAC[];
        SUBGOAL_THEN
         `(\x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
               SND(ring_matrix_det (adele_ring (k:A ring))
                    (ring_matrix_inv (adele_ring k) x))) =
          SND o (\x. ring_matrix_det (adele_ring k)
                      (ring_matrix_inv (adele_ring k) x))`
        SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `adele_topology (k:A ring)` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]]])]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the continuity of g |-> |det g| on GL_2(A_k): its         *)
(* preimages of closed intervals are Borel, and it is 1 on a compact         *)
(* subgroup: the image is a compact subgroup of the positive reals. Local    *)
(* helpers: the idele norm of 1 is 1 (lone) and a real arithmetic step       *)
(* (lreal).                                                                  *)
(* ------------------------------------------------------------------------- *)

let BOREL_IN_IDELE_NORM_DET_REAL_INTERVAL = prove
 (`!(k:A ring) d1 d2.
        number_field k
        ==> borel_in
             (general_linear_topology (adele_ring k) (adele_topology k))
             {g:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
              g IN topspace(general_linear_topology (adele_ring k)
                                                    (adele_topology k)) /\
              idele_norm k (ring_matrix_det (adele_ring k) g) IN
              real_interval[d1,d2]}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  MP_TAC(ISPECL
   [`\g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `euclideanreal`; `real_interval[d1,d2]`]
   CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET; GSYM REAL_CLOSED_IN;
               REAL_CLOSED_REAL_INTERVAL]);;

let IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP = prove
 (`!(k:A ring)
   (U:((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool) u.
        number_field k /\
        U subgroup_of general_linear_group (adele_ring k) /\
        compact_in
         (general_linear_topology (adele_ring k) (adele_topology k)) U /\
        u IN U
        ==> idele_norm k (ring_matrix_det (adele_ring k) u) = &1`,
  let lone = prove
   (`!k:A ring. number_field k ==> idele_norm k (ring_1(adele_ring k)) = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`;
                   `ring_1(adele_ring(k:A ring))`] IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`]
           IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
    SPEC_TAC(`idele_norm k (ring_1(adele_ring(k:A ring)))`,`n:real`) THEN
    GEN_TAC THEN
    REWRITE_TAC[REAL_ARITH `(n:real) = n * n <=> n * (n - &1) = &0`;
                REAL_ENTIRE] THEN
    REAL_ARITH_TAC) in
  let lreal = prove
   (`!x y. &0 < x /\ &0 < y /\ x <= &1 /\ y <= &1
           ==> x * y = &1 ==> x = &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x * y <= x * &1` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL_EQ]; ASM_REAL_ARITH_TAC]) in
  REWRITE_TAC[subgroup_of; SUBSET] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `euclideanreal`;
    `\g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)`;
    `U:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`]
   IMAGE_COMPACT_IN) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET; COMPACT_IN_EUCLIDEANREAL;
               MBOUNDED_REAL_EUCLIDEAN_METRIC; REAL_BOUNDED_POS;
               FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `!g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        g IN U ==> &0 < idele_norm k (ring_matrix_det (adele_ring k) g)`
  ASSUME_TAC THENL [ASM_MESON_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        g IN U /\ h IN U
        ==> idele_norm k (ring_matrix_det (adele_ring k)
                           (ring_matrix_mul (adele_ring k) g h)) =
            idele_norm k (ring_matrix_det (adele_ring k) g) *
            idele_norm k (ring_matrix_det (adele_ring k) h)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        g IN U
        ==> !n. ?h. h IN U /\
                    idele_norm k (ring_matrix_det (adele_ring k) h) =
                    idele_norm k (ring_matrix_det (adele_ring k) g) pow n`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
     [EXISTS_TAC `ring_matrix_1(adele_ring(k:A ring))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_1; lone; real_pow];
      FIRST_X_ASSUM(X_CHOOSE_THEN
       `h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
       STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_matrix_mul (adele_ring(k:A ring))
        (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        (h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
      ASM_SIMP_TAC[real_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        g IN U ==> idele_norm k (ring_matrix_det (adele_ring k) g) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`;
                  `B:real`] REAL_ARCH_POW) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM; REAL_NOT_LT] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `?h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
          h IN U /\
          idele_norm k (ring_matrix_det (adele_ring k) h) =
          idele_norm k (ring_matrix_det (adele_ring k)
            (g:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) pow n`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
      (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))` THEN
    ASM_SIMP_TAC[REAL_ABS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(adele_ring(k:A ring))
      :((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
            `u:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    GROUP_MUL_RINV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        idele_norm (k:A ring) (ring_matrix_det (adele_ring k) m)`) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_1; lone] THEN
  MATCH_MP_TAC lreal THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two-sided bounds for H(g x) / H(g), x in a compact set.                   *)
(* ------------------------------------------------------------------------- *)

let ADELIC_HEIGHT_MUL_COMPACT_BOUNDS = prove
 (`!(k:A ring)
     (c:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool).
        number_field k /\
        compact_in
         (general_linear_topology (adele_ring k) (adele_topology k)) c
        ==> ?kappa B.
              &0 < kappa /\ &0 < B /\
              !g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
                    x IN c
                    ==> kappa * adelic_height k g <=
                        adelic_height k (ring_matrix_mul (adele_ring k) g x) /\
                        adelic_height k (ring_matrix_mul (adele_ring k) g x) <=
                        B * adelic_height k g`,
  let glmul = prove
   (`!r (x:A^N^N) y.
       x IN group_carrier(general_linear_group r) /\
       y IN group_carrier(general_linear_group r)
       ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r)`,
    MESON_TAC[GROUP_MUL; GENERAL_LINEAR_GROUP]) in
  let hgx = prove
   (`!k:A ring (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x.
       number_field k /\
       g IN group_carrier (general_linear_group (adele_ring k)) /\
       x IN group_carrier (general_linear_group (adele_ring k))
       ==> ?u. u IN adelic_maximal_compact k /\
               adelic_height k (ring_matrix_mul (adele_ring k) g x) =
               adelic_height k g *
               adelic_height k (ring_matrix_mul (adele_ring k) u x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
            ADELE_GL2_IWASAWA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     (X_CHOOSE_THEN `u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
             STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
            ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
             group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
             adelic_maximal_compact k` THEN
      ASM_SIMP_TAC[adelic_maximal_compact; ADELIC_LEVEL_ZERO_CARRIER_ENTRIES;
                   IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (ring_matrix_mul (adele_ring k) (b:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               (u:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) x =
      ring_matrix_mul (adele_ring k) b
       (ring_matrix_mul (adele_ring k) u (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring)):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `b:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `u:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
                GROUP_MUL_ASSOC) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `adelic_height k (ring_matrix_mul (adele_ring k) b
         (u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
      idele_norm k (b$1$1) / idele_norm k (b$2$2)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ADELIC_HEIGHT_MUL_MAXIMAL_COMPACT] THEN
      MP_TAC(ISPECL [`k:A ring`; `b:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                     `ring_matrix_1(adele_ring(k:A
                         ring)):(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
                             ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL) THEN
      SUBGOAL_THEN `ring_matrix (adele_ring k) (b:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
                    ring_matrix_1(adele_ring(k:A
                        ring)):(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 IN
                    group_carrier(general_linear_group(adele_ring k))`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC]
           THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_RID; ADELIC_HEIGHT_RING_MATRIX_1;
          REAL_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL THEN ASM_SIMP_TAC[glmul]) in
  let dcpt = prove
   (`!k (c:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool).
       number_field k /\
       compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
       ==> compact_in (general_linear_topology (adele_ring k) (adele_topology
           k))
            (IMAGE (\z. ring_matrix_mul (adele_ring k) (FST z) (SND z))
                   (adelic_maximal_compact k CROSS c))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology
       (general_linear_topology (adele_ring k) (adele_topology k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#(((A->
               complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
    ASM_SIMP_TAC[COMPACT_IN_CROSS; COMPACT_IN_ADELIC_MAXIMAL_COMPACT] THEN
    SUBGOAL_THEN `topological_group (general_linear_group (adele_ring k)
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_topology (adele_ring k) (adele_topology k))`
    ASSUME_TAC THENL
    [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
     MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
     ASM_REWRITE_TAC[topological_ring];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (adele_ring
        k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
     `general_linear_topology (adele_ring k) (adele_topology k)
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
     `prod_topology
       (general_linear_topology (adele_ring k) (adele_topology k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#(((A->
               complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
     `FST:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#(((A->complex)->
             complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
             complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
     `SND:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#(((A->complex)->
             complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
             complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
             CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                    GENERAL_LINEAR_GROUP]) in
  let mm = prove
   (`!top (f:B->real) d.
       compact_in top d /\ continuous_map (top,euclideanreal) f /\ ~(d = {})
       ==> ?a b. a IN d /\ b IN d /\ !y. y IN d ==> f a <= f y /\ f y <= f b`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `real_compact (IMAGE (f:B->real) d)` ASSUME_TAC THENL
    [REWRITE_TAC[real_compact_def] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
     EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (f:B->real) d` REAL_COMPACT_ATTAINS_INF) THEN
    MP_TAC(ISPEC `IMAGE (f:B->real) d` REAL_COMPACT_ATTAINS_SUP) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_SIMP_TAC[]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN DISCH_TAC THEN
  ABBREV_TAC `d = IMAGE (\z. ring_matrix_mul (adele_ring k) (FST z) (SND z))
                     (adelic_maximal_compact k CROSS
                         (c:((((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->
                             bool))^2^2)->bool))` THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
          (x:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN c
          ==> ?u. ring_matrix_mul (adele_ring k) u x IN d /\
                  adelic_height k (ring_matrix_mul (adele_ring k) g x) =
                  adelic_height k g *
                  adelic_height k (ring_matrix_mul (adele_ring k) u x)`
  (LABEL_TAC "key") THENL
  [REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] hgx) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC)
           THEN
   EXISTS_TAC `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           ASM_REWRITE_TAC[] THEN
   EXPAND_TAC "d" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
   MAP_EVERY EXISTS_TAC [`u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
   ASM_REWRITE_TAC[FST; SND];
   ALL_TAC] THEN
  ASM_CASES_TAC `d:((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool = {}` THENL
  [MAP_EVERY EXISTS_TAC [`&1:real`; `&1:real`] THEN REWRITE_TAC[REAL_LT_01] THEN
   REPEAT STRIP_TAC THEN
   REMOVE_THEN "key" (MP_TAC o SPECL [`g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
   ASM_REWRITE_TAC[NOT_IN_EMPTY];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology (adele_ring k) (adele_topology k))
               (d:((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->
                       bool)` ASSUME_TAC THENL
  [EXPAND_TAC "d" THEN MATCH_MP_TAC dcpt THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring k) (adele_topology k)
      :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `adelic_height (k:A ring)`; `d:((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`] mm) THEN
  ASM_SIMP_TAC[CONTINUOUS_ADELIC_HEIGHT] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (X_CHOOSE_THEN `b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC))
           THEN
  MAP_EVERY EXISTS_TAC
   [`adelic_height k (a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`; `adelic_height k
           (b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`] THEN
  SUBGOAL_THEN `&0 < adelic_height k (a:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
  [MATCH_MP_TAC ADELIC_HEIGHT_POS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LTE_TRANS THEN
   EXISTS_TAC `adelic_height k (a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
           ASM_SIMP_TAC[];
   ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < adelic_height k (g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
  [MATCH_MP_TAC ADELIC_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "key" (MP_TAC o SPECL [`g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
          `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ]);;
