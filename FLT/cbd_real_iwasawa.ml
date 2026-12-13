(* ========================================================================= *)
(* The Haar measure of GL2(C) in Iwasawa form (Langlands-Tunnell, the place  *)
(* C over R).                                                                *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   CR_GL2C_HAAR_IWASAWA  for every Haar measure mu of GL2(C) and every     *)
(*       Borel function fq that is right invariant under U(2) (complex_row_  *)
(*       isometry): the integral of fq against mu is mu(cbd_real_box_c)      *)
(*       times the integral of fq(diag(p1,p2) [[1,v],[0,1]]) over p1, p2 >   *)
(*       0 and v = p3 + i p4 in C against inv(p1 p2) dp;                     *)
(*   CR_GL2C_HAAR_IWASAWA_EXP  the same in the coordinates q of the chart    *)
(*       cbd_real_iwasawa_chart q = [[e^q1, e^q1 (q3 + i q4)],[0, e^q2]],    *)
(*       against Lebesgue measure of real^4;                                 *)
(*   CR_GL2C_HAAR_COORDS  the image of mu under the Iwasawa coordinates      *)
(*       cbd_real_iwasawa_coords is mu(cbd_real_box_c) times Lebesgue        *)
(*       measure on the Borel sets of real^4;                                *)
(*   CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP  a smooth_compact_gl2c function   *)
(*       is continuous for the general linear topology and the closure of    *)
(*       its support is compact.                                             *)
(*                                                                           *)
(* The proof is soft (no chart of GL2(C), no eight-dimensional Jacobian):    *)
(* P = {[[b1, b1 v],[0,b2]] | b1, b2 > 0} is a closed subgroup with G = P K, *)
(* K = U(2) compact, P meeting K in 1. The map x |-> chart(coords x) is the  *)
(* projection G -> P along K; it is continuous, proper and commutes with     *)
(* left multiplication by P, so the image of mu under it is a left           *)
(* invariant measure of P that is finite on compact sets, hence a multiple   *)
(* of the Haar measure of P (LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE of         *)
(* haarmeasure.ml; in general form: HAAR_MEASURE_EQUIVARIANT_PROPER_IMAGE    *)
(* below). The Haar measure of P is the image of Lebesgue measure of real^4  *)
(* under the chart: left translations of P are, in the chart, translations   *)
(* composed with shears of Jacobian determinant 1 (HAS_MEASURE_UNIMODULAR_   *)
(* IMAGE). Neither the unimodularity of GL2(C) nor a Haar measure of U(2)    *)
(* is used: for functions that are right invariant under K the formula       *)
(* holds for a left Haar measure.                                            *)
(*                                                                           *)
(* Two auxiliary constants: cbd_real_iwasawa_chart (the chart of P) and      *)
(* cbd_real_iwasawa_coords (the Iwasawa coordinates of a matrix of GL2(C):   *)
(* x = chart(coords x) k with k in U(2), CR_IWASAWA_DECOMPOSITION).          *)
(*                                                                           *)
(* Part I (sections A to D) consists of general lemmas: complex 2 x 2 *)
(* matrices, U(2), the topological group GL2(C), measures. *)
(* ========================================================================= *)

let cbd_real_iwasawa_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := cbd_real_iwasawa_saved_tie;;

let cbd_real_iwasawa_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(*                                                                           *)
(* A. Complex 2 x 2 matrices in the form ring_mat2.                          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RING_MATRIX_MUL_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex) (a':complex) (b':complex)
   (c':complex) (d':complex).
     ring_matrix_mul complex_ring (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
     ring_mat2 (a * a' + b * c') (a * b' + b * d')
               (c * a' + d * c') (c * b' + d * d')`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let COMPLEX_RING_MATRIX_INV_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     ring_matrix_inv complex_ring (ring_mat2 a b c d) =
     ring_mat2 (inv(a * d - b * c) * d) (inv(a * d - b * c) * --b)
               (inv(a * d - b * c) * --c) (inv(a * d - b * c) * a)`,
  SIMP_TAC[RING_MATRIX_INV_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           COMPLEX_RING_SUB; COMPLEX_RING_INV]);;

let IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     ring_mat2 a b c d IN group_carrier(general_linear_group complex_ring) <=>
     ~(a * d - b * c = Cx(&0))`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUB]);;

let COMPLEX_RING_MATRIX_1_MAT2 = prove
 (`ring_matrix_1 complex_ring:complex^2^2 =
   ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`,
  REWRITE_TAC[RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES]);;

let COMPLEX_RING_MATRIX_MUL_ASSOC_2 = prove
 (`!(x:complex^2^2) (y:complex^2^2) (z:complex^2^2).
     ring_matrix_mul complex_ring x (ring_matrix_mul complex_ring y z) =
     ring_matrix_mul complex_ring (ring_matrix_mul complex_ring x y) z`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ]
    THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* B. The unitary group U(2) = complex_row_isometry.                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ROW_ISOMETRY_MUL_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex) (a':complex) (b':complex)
   (c':complex) (d':complex).
       complex_row_isometry (ring_mat2 a b c d) /\
       complex_row_isometry (ring_mat2 a' b' c' d')
       ==> complex_row_isometry
            (ring_mat2 (a * a' + b * c') (a * b' + b * d')
                       (c * a' + d * c') (c * b' + d * d'))`,
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1"))
                             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h2")))
                               THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COMPLEX_RING
     `(a * a' + b * c') * (c * b' + d * d') -
      (a * b' + b * d') * (c * a' + d * c') =
      (a * d - b * c) * (a' * d' - b' * c'):complex`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    REWRITE_TAC[COMPLEX_RING
     `x * (a * a' + b * c') + y * (c * a' + d * c') =
      (x * a + y * c) * a' + (x * b + y * d) * c':complex`;
                COMPLEX_RING
     `x * (a * b' + b * d') + y * (c * b' + d * d') =
      (x * a + y * c) * b' + (x * b + y * d) * d':complex`] THEN
    ASM_REWRITE_TAC[]]);;

let COMPLEX_ROW_ISOMETRY_INV_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     complex_row_isometry (ring_mat2 a b c d)
     ==> complex_row_isometry
          (ring_mat2 (inv(a * d - b * c) * d) (inv(a * d - b * c) * --b)
                     (inv(a * d - b * c) * --c) (inv(a * d - b * c) * a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_DET_NZ) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  ABBREV_TAC `D = a * d - b * c:complex` THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `(inv D * d) * (inv D * a) - (inv D * --b) * (inv D * --c) =
      inv(D:complex)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`a * d - b * c = D:complex`; `~(D:complex = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[COMPLEX_NORM_INV; REAL_INV_1]];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x * (inv D * d) + y * (inv D * --c):complex`;
      `x * (inv D * --b) + y * (inv D * a):complex`]) THEN
    SUBGOAL_THEN
     `(x * (inv D * d) + y * (inv D * --c)) * a +
      (x * (inv D * --b) + y * (inv D * a)) * c = x /\
      (x * (inv D * d) + y * (inv D * --c)) * b +
      (x * (inv D * --b) + y * (inv D * a)) * d = y:complex`
    (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC
       [`a * d - b * c = D:complex`; `~(D:complex = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      REAL_ARITH_TAC]]);;

let COMPLEX_ROW_ISOMETRY_MUL = prove
 (`!(k1:complex^2^2) (k2:complex^2^2).
     complex_row_isometry k1 /\ complex_row_isometry k2
     ==> complex_row_isometry (ring_matrix_mul complex_ring k1 k2)`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC COMPLEX_ROW_ISOMETRY_MUL_MAT2);;

let COMPLEX_ROW_ISOMETRY_INV = prove
 (`!k:complex^2^2.
     complex_row_isometry k
     ==> complex_row_isometry (ring_matrix_inv complex_ring k)`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_INV_MAT2] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC COMPLEX_ROW_ISOMETRY_INV_MAT2);;

let COMPLEX_ROW_ISOMETRY_1 = prove
 (`complex_row_isometry (ring_matrix_1 complex_ring)`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_1_MAT2; COMPLEX_ROW_ISOMETRY_MAT2] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX;
              REAL_ABS_NUM]);;

let COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP = prove
 (`!k:complex^2^2.
     complex_row_isometry k
     ==> k IN group_carrier(general_linear_group complex_ring)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              COMPLEX_ROW_ISOMETRY_DET_NZ]);;

let COMPLEX_ROW_ISOMETRY_CNJ = prove
 (`!k:complex^2^2.
     complex_row_isometry k
     ==> complex_row_isometry (ring_matrix_map cnj k)`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_ROW_ISOMETRY_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`cnj x`; `cnj y`]) THEN
    REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_ADD; COMPLEX_NORM_CNJ] THEN
    SUBGOAL_THEN
     `norm(x * cnj a + y * cnj c) = norm(cnj x * a + cnj y * c) /\
      norm(x * cnj b + y * cnj d) = norm(cnj x * b + cnj y * d)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_NORM_CNJ] THEN
      REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ];
      REWRITE_TAC[]]]);;

let COMPLEX_ROW_ISOMETRY_ROWS = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     complex_row_isometry (ring_mat2 a b c d)
     ==> norm(a * d - b * c) = &1 /\
         norm a pow 2 + norm b pow 2 = &1 /\
         norm c pow 2 + norm d pow 2 = &1 /\
         a * cnj a + b * cnj b = Cx(&1) /\
         c * cnj c + d * cnj d = Cx(&1) /\
         a * cnj c + b * cnj d = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&0)`] th) THEN
    MP_TAC(SPECL [`Cx(&0)`; `Cx(&1)`] th) THEN
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&1)`] th) THEN
    MP_TAC(SPECL [`Cx(&1)`; `ii`] th)) THEN
  REWRITE_TAC[COMPLEX_EQ; COMPLEX_SQNORM; complex_mul; complex_add; cnj; ii;
              CX_DEF; RE; IM] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* C. GL2(C) as a topological group; continuous maps into it; U(2) is        *)
(* compact.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CR_GL2C_TOPOLOGICAL_GROUP = prove
 (`topological_group (general_linear_group complex_ring:(complex^2^2)group)
                     (general_linear_topology complex_ring euclidean)`,
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
  REWRITE_TAC[GSYM topological_ring; TOPOLOGICAL_RING_COMPLEX_RING]);;

let CR_GL2C_HAUSDORFF = prove
 (`hausdorff_space
    (general_linear_topology complex_ring euclidean:(complex^2^2)topology)`,
  MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
  REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN; TOPSPACE_EUCLIDEAN;
              COMPLEX_RING_CLAUSES]);;

let CR_GL2C_SECOND_COUNTABLE = prove
 (`second_countable
    (general_linear_topology complex_ring euclidean:(complex^2^2)topology)`,
  MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
  REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; TOPSPACE_EUCLIDEAN;
              COMPLEX_RING_CLAUSES]);;

let CR_GL2C_LOCALLY_COMPACT = prove
 (`locally_compact_space
    (general_linear_topology complex_ring euclidean:(complex^2^2)topology)`,
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
  REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; HAUSDORFF_SPACE_EUCLIDEAN;
              LOCALLY_COMPACT_SPACE_EUCLIDEAN]);;

let CR_GL2C_MUL_IN = prove
 (`!(x:complex^2^2) (y:complex^2^2).
     x IN group_carrier(general_linear_group complex_ring) /\
     y IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_mul complex_ring x y IN
         group_carrier(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group complex_ring:(complex^2^2)group`;
                 `x:complex^2^2`; `y:complex^2^2`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let CR_GL2C_INV_IN = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_inv complex_ring x IN
         group_carrier(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group complex_ring:(complex^2^2)group`;
                 `x:complex^2^2`] GROUP_INV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let CR_GL2C_MUL_LID = prove
 (`!x:complex^2^2.
     ring_matrix_mul complex_ring (ring_matrix_1 complex_ring) x = x /\
     ring_matrix_mul complex_ring x (ring_matrix_1 complex_ring) = x`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_1_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let CR_GL2C_MUL_LINV = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x) x =
         ring_matrix_1 complex_ring /\
         ring_matrix_mul complex_ring x (ring_matrix_inv complex_ring x) =
         ring_matrix_1 complex_ring`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              COMPLEX_RING_MATRIX_1_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let CR_GL2C_ENTRY_CONTINUOUS = prove
 (`continuous_map (general_linear_topology complex_ring euclidean,euclidean)
                  (\x:complex^2^2. x$1$1) /\
   continuous_map (general_linear_topology complex_ring euclidean,euclidean)
                  (\x:complex^2^2. x$1$2) /\
   continuous_map (general_linear_topology complex_ring euclidean,euclidean)
                  (\x:complex^2^2. x$2$1) /\
   continuous_map (general_linear_topology complex_ring euclidean,euclidean)
                  (\x:complex^2^2. x$2$2)`,
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`complex_ring`; `euclidean:(complex)topology`; i; j]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)))
   [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`] THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; DIMINDEX_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* Continuity of complex and real valued maps built from continuous ones.    *)
let CR_CONT_TAC =
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_VECTOR_CONST;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
    CONJ_TAC;
    CHANGED_TAC(REWRITE_TAC[ETA_AX]);
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL;
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD;
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN;
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ;
    MATCH_MP_TAC CONTINUOUS_MAP_CX;
    MATCH_MP_TAC CONTINUOUS_MAP_NORM;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
    MATCH_MP_TAC CONTINUOUS_MAP_SQRT]);;

let CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 = prove
 (`!(top:A topology) (a:A->complex) b c d.
     continuous_map (top,euclidean) a /\ continuous_map (top,euclidean) b /\
     continuous_map (top,euclidean) c /\ continuous_map (top,euclidean) d /\
     (!x. x IN topspace top ==> ~(a x * d x - b x * c x = Cx(&0)))
     ==> continuous_map (top,general_linear_topology complex_ring euclidean)
           (\x. ring_mat2 (a x) (b x) (c x) (d x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `complex_ring`;
                 `euclidean:complex topology`;
                 `\x:A. ring_mat2 ((a:A->complex) x) (b x) (c x) (d x)`]
    CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; COMPLEX_RING_MATRIX_INV_MAT2;
              RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclidean)
      (\x:A. inv((a:A->complex) x * d x - b x * c x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV THEN ASM_REWRITE_TAC[] THEN
    CR_CONT_TAC;
    CR_CONT_TAC]);;

let CR_CONTINUOUS_MAP_REAL_EXP = prove
 (`!(top:A topology) (f:A->real).
        continuous_map (top,euclideanreal) f
        ==> continuous_map (top,euclideanreal) (\x. exp(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. exp(f x)) = exp o f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `(:real)` REAL_CONTINUOUS_ON_EXP) THEN
  REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC] THEN
  REWRITE_TAC[METRIC_CONTINUOUS_MAP; real_continuous_on] THEN
  REWRITE_TAC[REAL_EUCLIDEAN_METRIC; IN_UNIV] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:real`; `d:real`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN
  DISCH_THEN(MP_TAC o SPEC `d:real`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  MESON_TAC[REAL_ABS_SUB]);;

let CR_CONTINUOUS_MAP_REAL_LOG = prove
 (`!(top:A topology) (f:A->real).
        continuous_map (top,euclideanreal) f /\
        (!x. x IN topspace top ==> &0 < f x)
        ==> continuous_map (top,euclideanreal) (\x. log(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclideanreal {x:real | &0 < x},
                    euclideanreal) log`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `{x:real | &0 < x}` REAL_CONTINUOUS_ON_LOG) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC;
                GSYM MTOPOLOGY_SUBMETRIC] THEN
    REWRITE_TAC[METRIC_CONTINUOUS_MAP; real_continuous_on] THEN
    REWRITE_TAC[SUBMETRIC; REAL_EUCLIDEAN_METRIC; IN_UNIV; IN_INTER;
                IN_ELIM_THM] THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:real`; `e:real`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    MESON_TAC[REAL_ABS_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:A. log(f x)) = log o f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal {x:real | &0 < x}` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM]);;

let COMPACT_IN_COMPLEX_ROW_ISOMETRY = prove
 (`compact_in
     (general_linear_topology complex_ring (euclidean:(complex)topology))
     {m:complex^2^2 | complex_row_isometry m}`,
  let lem_sub = prove
   (`!m:complex^2^2.
       complex_row_isometry m
       ==> m IN group_carrier(general_linear_group complex_ring) /\
           !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
                 ==> m$i$j IN cball(Cx(&0),&1) /\
                     (ring_matrix_inv complex_ring m)$i$j IN
                     cball(Cx(&0),&1)`,
    REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_DET_NZ) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS o
      MATCH_MP COMPLEX_ROW_ISOMETRY_INV_MAT2) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
                    COMPLEX_RING_MATRIX_INV_MAT2] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT; IN_CBALL;
                dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let lem_det = prove
   (`!m:complex^2^2.
       ring_matrix_det complex_ring m = m$1$1 * m$2$2 - m$1$2 * m$2$1`,
    REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT]) in
  let lem_closed = prove
   (`closed_in (general_linear_topology complex_ring
       (euclidean:(complex)topology))
       {m:complex^2^2 | complex_row_isometry m}`,
    STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN
    ABBREV_TAC `tp = general_linear_topology complex_ring
                       (euclidean:(complex)topology):(complex^2^2)topology`
                         THEN
    MP_TAC(ISPECL [`tp:(complex^2^2)topology`; `{T}`;
      `\(i:bool) (m:complex^2^2). norm(m$1$1 * m$2$2 - m$1$2 * m$2$1)`;
      `\(i:bool) (m:complex^2^2). (&1:real)`;
      `\(i:bool) (u:complex) (v:complex) (m:complex^2^2).
         norm(u * m$1$1 + v * m$2$1) pow 2 + norm(u * m$1$2 + v * m$2$2) pow
           2`;
      `\(i:bool) (u:complex) (v:complex) (m:complex^2^2).
         norm u pow 2 + norm v pow 2`] CLOSED_IN_REAL_EQUATION_FAMILY) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN REPEAT STRIP_TAC THEN infinite_adele_cont_tac;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "tp" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; FORALL_IN_INSERT;
                NOT_IN_EMPTY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; lem_det;
                complex_row_isometry] THEN
    GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[complex_row_isometry; lem_det]) in
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{g:complex^2^2 | g IN group_carrier(general_linear_group complex_ring) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> g$i$j IN cball(Cx(&0),&1) /\
                 (ring_matrix_inv complex_ring g)$i$j IN cball(Cx(&0),&1)}`
                   THEN
  REWRITE_TAC[lem_closed] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; HAUSDORFF_SPACE_EUCLIDEAN;
                COMPACT_IN_EUCLIDEAN; COMPACT_CBALL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:complex^2^2` THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP lem_sub)]);;

(* ------------------------------------------------------------------------- *)
(* D. Measures: diffeomorphisms with Jacobian determinant +-1 preserve       *)
(* Lebesgue measure; the image of a Haar measure under an equivariant proper *)
(* map onto a closed subgroup; derivatives of real expressions with exp.     *)
(* ------------------------------------------------------------------------- *)

(* A diffeomorphism of real^N whose derivative has determinant +-1           *)
(* preserves Lebesgue measurability and Lebesgue measure.                    *)
let HAS_MEASURE_UNIMODULAR_IMAGE = prove
 (`!(f:real^N->real^N) g f' g'.
     (!x. (f has_derivative f' x) (at x)) /\
     (!x. (g has_derivative g' x) (at x)) /\
     (!x. abs(det(matrix(f' x))) = &1) /\
     (!x. g(f x) = x) /\ (!y. f(g y) = y)
     ==> !s. (lebesgue_measurable (IMAGE f s) <=> lebesgue_measurable s) /\
             (!m. IMAGE f s has_measure m <=> s has_measure m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:real^N->bool` THEN
  SUBGOAL_THEN
   `!t. lebesgue_measurable t
        ==> lebesgue_measurable (IMAGE (f:real^N->real^N) t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE THEN
    ASM_REWRITE_TAC[LE_REFL; differentiable_on] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_AT_WITHIN THEN
    REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. lebesgue_measurable t
        ==> lebesgue_measurable (IMAGE (g:real^N->real^N) t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE THEN
    ASM_REWRITE_TAC[LE_REFL; differentiable_on] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_AT_WITHIN THEN
    REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. IMAGE (g:real^N->real^N) (IMAGE (f:real^N->real^N) t) = t`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; IMAGE_ID]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC `m:real` THEN
  ASM_CASES_TAC `lebesgue_measurable(s:real^N->bool)` THENL
   [MP_TAC(ISPECL [`f:real^N->real^N`; `f':real^N->real^N->real^N`;
                   `s:real^N->bool`; `m:real`]
      HAS_MEASURE_DIFFERENTIABLE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[HAS_DERIVATIVE_AT_WITHIN]; ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[has_measure; LIFT_NUM]];
    ASM_MESON_TAC[measurable; MEASURABLE_IMP_LEBESGUE_MEASURABLE]]);;

let LEBESGUE_MEASURE_UNIMODULAR_PREIMAGE = prove
 (`!(f:real^N->real^N) g f' g'.
     (!x. (f has_derivative f' x) (at x)) /\
     (!x. (g has_derivative g' x) (at x)) /\
     (!x. abs(det(matrix(g' x))) = &1) /\
     (!x. g(f x) = x) /\ (!y. f(g y) = y)
     ==> !b. (lebesgue_measurable {x | f x IN b} <=> lebesgue_measurable b) /\
             (measurable {x | f x IN b} <=> measurable b) /\
             measure {x | f x IN b} = measure b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:real^N->bool` THEN
  SUBGOAL_THEN
   `{x | (f:real^N->real^N) x IN b} = IMAGE (g:real^N->real^N) b`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^N->real^N`; `f:real^N->real^N`;
                 `g':real^N->real^N->real^N`; `f':real^N->real^N->real^N`]
    HAS_MEASURE_UNIMODULAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:real^N->bool`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[measurable; measure]);;

(* The image of a Haar measure of G under an equivariant proper map onto a   *)
(* closed subgroup H is a multiple of the Haar measure of H (the form of     *)
(* "G = H K with K compact: functions on G/K are integrated over H").        *)
let HAAR_MEASURE_EQUIVARIANT_PROPER_IMAGE = prove
 (`!(G:A group) top mu (h:A->bool) mh (p:A->A).
       haar_measure G top mu /\
       h subgroup_of G /\
       haar_measure (subgroup_generated G h) (subtopology top h) mh /\
       second_countable (subtopology top h) /\
       continuous_map (top,subtopology top h) p /\
       (!a x. a IN h /\ x IN group_carrier G
              ==> p(group_mul G a x) = group_mul G a (p x)) /\
       (!k. compact_in (subtopology top h) k
            ==> compact_in top {x | x IN group_carrier G /\ p x IN k})
       ==> ?c. &0 <= c /\
               !s. borel_in (subtopology top h) s
                   ==> ({x | x IN group_carrier G /\ p x IN s} IN
                        measure_finite mu <=>
                        c = &0 \/ s IN measure_finite mh) /\
                       measure_value mu
                         {x | x IN group_carrier G /\ p x IN s} =
                       c * measure_value mh s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top mu`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  MP_TAC(ASSUME `radon_measure (top:A topology) mu`) THEN
  REWRITE_TAC[radon_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bor")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cpt")
       (K ALL_TAC))))) THEN
  SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (p:A->A) x IN h`
  ASSUME_TAC THENL
   [UNDISCH_TAC `continuous_map (top,subtopology top h) (p:A->A)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE]
      THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LEFT_INVARIANT_MEASURE_PREIMAGE])
    THEN
  DISCH_THEN(LABEL_TAC "inv" o CONJUNCT2) THEN
  (* the components of the image measure *)
  SUBGOAL_THEN
   `measure_carrier (pushforward_measure (p:A->A) h mu) = h /\
    !s. s SUBSET h
        ==> (s IN measure_sets (pushforward_measure p h mu) <=>
             {x | x IN group_carrier G /\ p x IN s} IN measure_sets mu) /\
            (s IN measure_finite (pushforward_measure p h mu) <=>
             {x | x IN group_carrier G /\ p x IN s} IN measure_finite mu) /\
            measure_value (pushforward_measure p h mu) s =
            measure_value mu {x | x IN group_carrier G /\ p x IN s}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`p:A->A`; `h:A->bool`; `mu:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m' = pushforward_measure (p:A->A) h mu` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pf")) THEN
  MP_TAC(ISPECL [`subgroup_generated (G:A group) h`;
                 `subtopology (top:A topology) h`; `mh:A measure_space`;
                 `m':A measure_space`]
    LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `{x:A | x IN h /\ group_mul G a x IN t} SUBSET h`
      ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `{x:A | x IN group_carrier G /\
               (p:A->A) x IN {x | x IN h /\ group_mul G a x IN t}} =
        {x | x IN group_carrier G /\
             group_mul G a x IN {y | y IN group_carrier G /\ p y IN t}}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      REMOVE_THEN "inv" (MP_TAC o SPECL
       [`a:A`; `{y:A | y IN group_carrier G /\ (p:A->A) y IN t}`]) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]];
      X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:A->bool) SUBSET h` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REMOVE_THEN "bor" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`top:A topology`; `subtopology (top:A topology) h`;
                     `p:A->A`; `s:A->bool`]
        BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `k:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(k:A->bool) SUBSET h` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REMOVE_THEN "cpt" MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "main")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET h` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "main" (MP_TAC o SPEC `s:A->bool`) THEN
    ASM_SIMP_TAC[]]);;

let CR_RESTRICT_LEBESGUE_UNIV = prove
 (`!f:real^M->real^N.
     (measure_integrable (restrict_measure lebesgue_measure (:real^M)) f <=>
      measure_integrable lebesgue_measure f) /\
     measure_integral (restrict_measure lebesgue_measure (:real^M)) f =
     measure_integral lebesgue_measure f`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`lebesgue_measure:(real^M)measure_space`; `(:real^M)`;
                 `f:real^M->real^N`] RESTRICT_MEASURE_INTEGRAL_EQ) THEN
  REWRITE_TAC[LEBESGUE_MEASURE_SETS; LEBESGUE_MEASURABLE_UNIV; IN_UNIV;
              ETA_AX]);;

let CR_HAS_DERIVATIVE_LIFT_EXP_AT = prove
 (`!(p:real^N) f f'.
      ((\x. lift(f x)) has_derivative (\h. lift(f' h))) (at p)
      ==> ((\x. lift(exp(f x))) has_derivative
           (\h. lift(exp(f p) * f' h))) (at p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^N. lift(f x)`; `lift o exp o drop`;
                 `\h:real^N. lift(f' h)`;
                 `\h:real^1. exp((f:real^N->real) p) % h`;
                 `p:real^N`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT;
                HAS_REAL_DERIVATIVE_EXP];
    REWRITE_TAC[o_DEF; LIFT_DROP; LIFT_CMUL]]);;

(* DIFF_LIFT_TAC of archorbreal.ml, with exp of a subexpression.             *)
let CR_DIFF_LIFT_TAC =
  let rules p = CONJUNCTS(ISPEC p HAS_DERIVATIVE_LIFT_RULES_AT) in
  let dbody th = rand(body(rand(rator(concl th)))) in
  let bin r x h a b tha thb =
    let th = BETA_RULE(ISPECL [mk_abs(x,a); mk_abs(h,dbody tha);
                               mk_abs(x,b); mk_abs(h,dbody thb)] r) in
    MP th (CONJ tha thb) in
  let rec df rs rexp x h e =
    let [rc; rk; rcos; rsin; rneg; radd; rsub; rmul] = rs in
    if not (vfree_in x e) then ISPEC e rc else
    match e with
      Comb(Comb(Const("$",_),y),k) when y = x -> ISPEC k rk
    | Comb(Const("real_neg",_),a) ->
        let tha = df rs rexp x h a in
        MP (BETA_RULE(ISPECL [mk_abs(x,a); mk_abs(h,dbody tha)] rneg)) tha
    | Comb(Const("exp",_),a) ->
        let tha = df rs rexp x h a in
        MP (BETA_RULE(ISPECL [mk_abs(x,a); mk_abs(h,dbody tha)] rexp)) tha
    | Comb(Comb(Const("real_add",_),a),b) ->
        bin radd x h a b (df rs rexp x h a) (df rs rexp x h b)
    | Comb(Comb(Const("real_sub",_),a),b) ->
        bin rsub x h a b (df rs rexp x h a) (df rs rexp x h b)
    | Comb(Comb(Const("real_mul",_),a),b) ->
        bin rmul x h a b (df rs rexp x h a) (df rs rexp x h b)
    | _ -> failwith ("CR_DIFF_LIFT_TAC: " ^ string_of_term e) in
  fun (asl,w) ->
    let f = rand(rator(rator w)) and net = rand w in
    let p = rand net in
    let x,bd = dest_abs f in
    let h = mk_var("h",type_of x) in
    let th = df (rules p) (ISPEC p CR_HAS_DERIVATIVE_LIFT_EXP_AT) x h
                (rand bd) in
    (MP_TAC th THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     REWRITE_TAC[FUN_EQ_THM]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Part II. The Haar measure of GL2(C) in Iwasawa form.                      *)
(*                                                                           *)
(* E. Iwasawa coordinates.                                                   *)
(* ------------------------------------------------------------------------- *)

let cbd_real_iwasawa_chart = new_definition
 `cbd_real_iwasawa_chart (q:real^4) : complex^2^2 =
    ring_mat2 (Cx(exp(q$1))) (Cx(exp(q$1)) * complex(q$3,q$4))
              (Cx(&0)) (Cx(exp(q$2)))`;;

let cbd_real_iwasawa_coords = new_definition
 `cbd_real_iwasawa_coords (x:complex^2^2) : real^4 =
    vector[log(norm(x$1$1 * x$2$2 - x$1$2 * x$2$1)) -
           log(sqrt(norm(x$2$1) pow 2 + norm(x$2$2) pow 2));
           log(sqrt(norm(x$2$1) pow 2 + norm(x$2$2) pow 2));
           Re((x$1$1 * cnj(x$2$1) + x$1$2 * cnj(x$2$2)) /
              Cx(norm(x$1$1 * x$2$2 - x$1$2 * x$2$1)));
           Im((x$1$1 * cnj(x$2$1) + x$1$2 * cnj(x$2$2)) /
              Cx(norm(x$1$1 * x$2$2 - x$1$2 * x$2$1)))]`;;

let CR_IWASAWA_CHART_IN_GL = prove
 (`!q:real^4. cbd_real_iwasawa_chart q IN
              group_carrier(general_linear_group complex_ring)`,
  REWRITE_TAC[cbd_real_iwasawa_chart; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2]
    THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL; CX_INJ;
              REAL_ENTIRE; REAL_EXP_NZ]);;

let CR_IWASAWA_COORDS_CHART_MUL = prove
 (`!(q:real^4) (k:complex^2^2).
     complex_row_isometry k
     ==> cbd_real_iwasawa_coords
           (ring_matrix_mul complex_ring (cbd_real_iwasawa_chart q) k) = q`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ROWS) THEN
  REWRITE_TAC[cbd_real_iwasawa_chart; COMPLEX_RING_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
  REWRITE_TAC[cbd_real_iwasawa_coords; RING_MAT2_COMPONENT] THEN
  ABBREV_TAC `e1 = exp((q:real^4)$1)` THEN
  ABBREV_TAC `e2 = exp((q:real^4)$2)` THEN
  ABBREV_TAC `v = complex((q:real^4)$3,q$4)` THEN
  SUBGOAL_THEN `&0 < e1 /\ &0 < e2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"] THEN REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx e1 * a + (Cx e1 * v) * c) * (Cx e2 * d) -
    (Cx e1 * b + (Cx e1 * v) * d) * (Cx e2 * c) =
    Cx(e1 * e2) * (a * d - b * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx e1 * a + (Cx e1 * v) * c) * cnj(Cx e2 * c) +
    (Cx e1 * b + (Cx e1 * v) * d) * cnj(Cx e2 * d) = Cx(e1 * e2) * v`
  SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_MUL; CNJ_CX; CX_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`c * cnj c + d * cnj d = Cx(&1)`; `a * cnj c + b * cnj d = Cx(&0)`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(norm(Cx e2 * c) pow 2 + norm(Cx e2 * d) pow 2) = e2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL;
                REAL_POW2_ABS; GSYM REAL_ADD_LDISTRIB] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(Cx(e1 * e2) * (a * d - b * c)) = e1 * e2`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_MUL_RID;
                    REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Cx(e1 * e2) * v) / Cx(e1 * e2) = v` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(e1 * e2) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL] THEN
  MAP_EVERY EXPAND_TAC ["e1"; "e2"; "v"] THEN
  REWRITE_TAC[LOG_EXP; RE; IM; REAL_ARITH `(a + b) - b:real = a`] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4]);;

let CR_IWASAWA_COORDS_CHART = prove
 (`!q:real^4. cbd_real_iwasawa_coords(cbd_real_iwasawa_chart q) = q`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`q:real^4`; `ring_matrix_1 complex_ring:complex^2^2`]
    CR_IWASAWA_COORDS_CHART_MUL) THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_1] THEN
  REWRITE_TAC[cbd_real_iwasawa_chart; COMPLEX_RING_MATRIX_1_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_MUL_LZERO]);;

let CR_IWASAWA_DECOMPOSITION = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ?k. complex_row_isometry k /\
             x = ring_matrix_mul complex_ring
                   (cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x)) k`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(c = Cx(&0) /\ d = Cx(&0))` ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `~(a * d - b * c = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `D = a * d - b * c:complex` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SQRT_NORM_SUMSQ) THEN
  ABBREV_TAC `n = sqrt(norm(c:complex) pow 2 + norm(d:complex) pow 2)` THEN
  SUBGOAL_THEN `&0 < norm(D:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(norm(D:complex)) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_real_iwasawa_chart(cbd_real_iwasawa_coords(ring_mat2 a b c d)) =
    ring_mat2 (Cx(norm(D:complex)) / Cx n)
              ((a * cnj c + b * cnj d) / Cx n) (Cx(&0)) (Cx n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[cbd_real_iwasawa_coords; cbd_real_iwasawa_chart;
                RING_MAT2_COMPONENT; VECTOR_4] THEN
    ASM_REWRITE_TAC[COMPLEX; RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[REAL_EXP_SUB; EXP_LOG; CX_DIV] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(Cx(norm(D:complex)) = Cx(&0))`; `~(Cx n = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `u = D / Cx(norm(D:complex))` THEN
  SUBGOAL_THEN `norm(u:complex) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_DIV_REFL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mat2 (u * cnj d / Cx n) (--(u * cnj c) / Cx n)
              (c / Cx n) (d / Cx n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(u * cnj d / Cx n) * (d / Cx n) -
        (--(u * cnj c) / Cx n) * (c / Cx n) = u`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`Cx n * Cx n = c * cnj c + d * cnj d`; `~(Cx n = Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
      MP_TAC(ISPECL [`c:complex`; `d:complex`; `n:real`; `--(x * u):complex`;
                     `y:complex`] COMPLEX_ROW_ISOMETRY_ALG) THEN
      ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_MUL; REAL_MUL_RID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING];
    REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    EXPAND_TAC "u" THEN
    MAP_EVERY UNDISCH_TAC
     [`Cx n * Cx n = c * cnj c + d * cnj d`; `~(Cx n = Cx(&0))`;
      `~(Cx(norm(D:complex)) = Cx(&0))`; `a * d - b * c = D:complex`] THEN
    CONV_TAC COMPLEX_FIELD]);;

let CR_IWASAWA_CHART_MUL = prove
 (`!(a:real^4) (q:real^4).
     ring_matrix_mul complex_ring
       (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q) =
     cbd_real_iwasawa_chart
       (vector[a$1 + q$1; a$2 + q$2;
               q$3 + exp(q$2 - q$1) * a$3;
               q$4 + exp(q$2 - q$1) * a$4])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_real_iwasawa_chart; COMPLEX_RING_MATRIX_MUL_MAT2; VECTOR_4;
              RING_MAT2_EQ] THEN
  SUBGOAL_THEN
   `complex((q:real^4)$3 + exp(q$2 - q$1) * (a:real^4)$3,
            q$4 + exp(q$2 - q$1) * a$4) =
    complex(q$3,q$4) + Cx(exp(q$2 - q$1)) * complex(a$3,a$4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_EXP_SUB; CX_MUL; CX_DIV] THEN
  MP_TAC(SPEC `(q:real^4)$1` REAL_EXP_NZ) THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let CR_IWASAWA_CHART_INV = prove
 (`!q:real^4.
     ring_matrix_inv complex_ring (cbd_real_iwasawa_chart q) =
     cbd_real_iwasawa_chart
       (vector[--(q$1); --(q$2);
               --(exp(q$1 - q$2) * q$3); --(exp(q$1 - q$2) * q$4)])`,
  GEN_TAC THEN
  REWRITE_TAC[cbd_real_iwasawa_chart; COMPLEX_RING_MATRIX_INV_MAT2; VECTOR_4;
              RING_MAT2_EQ] THEN
  SUBGOAL_THEN
   `complex(--(exp((q:real^4)$1 - q$2) * q$3),
            --(exp(q$1 - q$2) * q$4)) =
    --(Cx(exp(q$1 - q$2)) * complex(q$3,q$4))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_NEG; IM_NEG; RE_MUL_CX; IM_MUL_CX];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG; REAL_EXP_SUB; CX_INV; CX_DIV] THEN
  MP_TAC(SPEC `(q:real^4)$1` REAL_EXP_NZ) THEN
  MP_TAC(SPEC `(q:real^4)$2` REAL_EXP_NZ) THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let CR_IWASAWA_COORDS_LMUL = prove
 (`!(a:real^4) (x:complex^2^2).
     x IN group_carrier(general_linear_group complex_ring)
     ==> cbd_real_iwasawa_coords
           (ring_matrix_mul complex_ring (cbd_real_iwasawa_chart a) x) =
         vector[a$1 + (cbd_real_iwasawa_coords x)$1;
                a$2 + (cbd_real_iwasawa_coords x)$2;
                (cbd_real_iwasawa_coords x)$3 +
                exp((cbd_real_iwasawa_coords x)$2 -
                    (cbd_real_iwasawa_coords x)$1) * a$3;
                (cbd_real_iwasawa_coords x)$4 +
                exp((cbd_real_iwasawa_coords x)$2 -
                    (cbd_real_iwasawa_coords x)$1) * a$4]`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC o
    MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
  ABBREV_TAC `q = cbd_real_iwasawa_coords x` THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2; CR_IWASAWA_CHART_MUL] THEN
  ASM_SIMP_TAC[CR_IWASAWA_COORDS_CHART_MUL]);;

let CR_IWASAWA_COORDS_RMUL = prove
 (`!(x:complex^2^2) (k:complex^2^2).
     x IN group_carrier(general_linear_group complex_ring) /\
     complex_row_isometry k
     ==> cbd_real_iwasawa_coords(ring_matrix_mul complex_ring x k) =
         cbd_real_iwasawa_coords x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k0:complex^2^2` STRIP_ASSUME_TAC o
    MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
  ABBREV_TAC `q = cbd_real_iwasawa_coords x` THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  MATCH_MP_TAC CR_IWASAWA_COORDS_CHART_MUL THEN
  MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_MUL THEN ASM_REWRITE_TAC[]);;

let CR_IWASAWA_BOREL_SUBGROUP = prove
 (`IMAGE cbd_real_iwasawa_chart (:real^4) subgroup_of
   general_linear_group complex_ring`,
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
              CR_IWASAWA_CHART_IN_GL; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_UNIV] THEN
  REWRITE_TAC[CR_IWASAWA_CHART_INV; CR_IWASAWA_CHART_MUL] THEN
  SIMP_TAC[FUN_IN_IMAGE; IN_UNIV] THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN EXISTS_TAC `vec 0:real^4` THEN
  REWRITE_TAC[cbd_real_iwasawa_chart; COMPLEX_RING_MATRIX_1_MAT2;
              VEC_COMPONENT; REAL_EXP_0; GSYM CX_DEF; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* F. Continuity of the chart and of the coordinates; the group P of the     *)
(* upper triangular matrices with positive diagonal; properness.             *)
(* ------------------------------------------------------------------------- *)

let CR_CONTINUOUS_MAP_IWASAWA_CHART = prove
 (`continuous_map
     (euclidean,general_linear_topology complex_ring euclidean)
     cbd_real_iwasawa_chart`,
  SUBGOAL_THEN
   `cbd_real_iwasawa_chart =
    \q:real^4. ring_mat2 (Cx(exp(q$1))) (Cx(exp(q$1)) * complex(q$3,q$4))
                         (Cx(&0)) (Cx(exp(q$2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; cbd_real_iwasawa_chart]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
  SUBGOAL_THEN
   `!i. continuous_map (euclidean,euclideanreal) (\q:real^4. q$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. continuous_map (euclidean,euclidean) (\q:real^4. Cx(exp(q$i)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CR_CONTINUOUS_MAP_REAL_EXP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (euclidean,euclidean) (\q:real^4. complex(q$3,q$4))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_VECTOR_CONST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL; CX_INJ;
                REAL_ENTIRE; REAL_EXP_NZ]]);;

let CR_CONTINUOUS_MAP_IWASAWA_COORDS = prove
 (`continuous_map
     (general_linear_topology complex_ring euclidean,euclidean)
     cbd_real_iwasawa_coords`,
  SUBGOAL_THEN
   `!x:complex^2^2.
       x IN topspace(general_linear_topology complex_ring euclidean)
       ==> &0 < norm(x$1$1 * x$2$2 - x$1$2 * x$2$1) /\
           &0 < sqrt(norm(x$2$1) pow 2 + norm(x$2$2) pow 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; FORALL_RING_MAT2;
                IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MAT2_COMPONENT;
                COMPLEX_NORM_NZ] THEN
    MAP_EVERY X_GEN_TAC
     [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:complex`; `d:complex`] COMPLEX_SQRT_NORM_SUMSQ) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `~(a * d - b * c = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology complex_ring euclidean,
                    euclideanreal)
      (\x:complex^2^2. norm(x$1$1 * x$2$2 - x$1$2 * x$2$1)) /\
    continuous_map (general_linear_topology complex_ring euclidean,
                    euclideanreal)
      (\x:complex^2^2. sqrt(norm(x$2$1) pow 2 + norm(x$2$2) pow 2)) /\
    continuous_map (general_linear_topology complex_ring euclidean,
                    euclidean)
      (\x:complex^2^2. x$1$1 * cnj(x$2$1) + x$1$2 * cnj(x$2$2))`
  STRIP_ASSUME_TAC THENL [CR_CONT_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4] THEN
  REWRITE_TAC[cbd_real_iwasawa_coords; VECTOR_4] THEN
  REWRITE_TAC[RE_DEF; IM_DEF] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CR_CONTINUOUS_MAP_REAL_LOG THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CR_CONTINUOUS_MAP_REAL_LOG THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_DIV THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CX_INJ; REAL_LT_IMP_NZ];
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_DIV THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CX_INJ; REAL_LT_IMP_NZ]]);;

(* The group P of the upper triangular matrices with positive diagonal: a    *)
(* closed subgroup, homeomorphic to real^4 through the chart.                *)
let CR_IWASAWA_BOREL_HOMEOMORPHIC_MAPS = prove
 (`homeomorphic_maps
     (euclidean:(real^4)topology,
      subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4)))
     (cbd_real_iwasawa_chart,cbd_real_iwasawa_coords)`,
  REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              CR_CONTINUOUS_MAP_IWASAWA_CHART; TOPSPACE_EUCLIDEAN;
              SUBSET_REFL; CR_IWASAWA_COORDS_CHART] THEN
  SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
           CR_CONTINUOUS_MAP_IWASAWA_COORDS] THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_IMAGE; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CR_IWASAWA_COORDS_CHART]);;

let CR_IWASAWA_BOREL_TOPOLOGY = prove
 (`topological_group
     (subgroup_generated (general_linear_group complex_ring)
                         (IMAGE cbd_real_iwasawa_chart (:real^4)))
     (subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4))) /\
   hausdorff_space
     (subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4))) /\
   locally_compact_space
     (subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4))) /\
   second_countable
     (subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4))) /\
   group_carrier
     (subgroup_generated (general_linear_group complex_ring)
                         (IMAGE cbd_real_iwasawa_chart (:real^4))) =
   IMAGE cbd_real_iwasawa_chart (:real^4) /\
   topspace
     (subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4))) =
   IMAGE cbd_real_iwasawa_chart (:real^4)`,
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
    REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP; CR_IWASAWA_BOREL_SUBGROUP];
    MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
    REWRITE_TAC[CR_GL2C_HAUSDORFF];
    MP_TAC(MATCH_MP HOMEOMORPHIC_MAPS_IMP_HOMEOMORPHIC_SPACE
      CR_IWASAWA_BOREL_HOMEOMORPHIC_MAPS) THEN
    DISCH_THEN(SUBST1_TAC o SYM o
      MATCH_MP HOMEOMORPHIC_LOCALLY_COMPACT_SPACE) THEN
    REWRITE_TAC[LOCALLY_COMPACT_SPACE_EUCLIDEAN];
    MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
    REWRITE_TAC[CR_GL2C_SECOND_COUNTABLE];
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    REWRITE_TAC[CR_IWASAWA_BOREL_SUBGROUP];
    MATCH_MP_TAC TOPSPACE_SUBTOPOLOGY_SUBSET THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                CR_IWASAWA_CHART_IN_GL]]);;

(* Preimages of compact sets under the Iwasawa coordinates are compact.      *)
let CR_IWASAWA_COORDS_PROPER = prove
 (`!s:real^4->bool.
     compact s
     ==> compact_in (general_linear_topology complex_ring euclidean)
          {x | x IN group_carrier(general_linear_group complex_ring) /\
               cbd_real_iwasawa_coords x IN s}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(general_linear_group complex_ring) /\
         cbd_real_iwasawa_coords x IN s} =
    IMAGE (\z. ring_matrix_mul complex_ring
                 (cbd_real_iwasawa_chart(FST z)) (SND z))
          ((s:real^4->bool) CROSS {k:complex^2^2 | complex_row_isometry k})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                FST; SND] THEN
    X_GEN_TAC `x:complex^2^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_ASSUM(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC o
        MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
      MAP_EVERY EXISTS_TAC
       [`cbd_real_iwasawa_coords x`; `k:complex^2^2`] THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `q:real^4` (X_CHOOSE_THEN `k:complex^2^2`
        STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[CR_IWASAWA_COORDS_CHART_MUL] THEN
      MATCH_MP_TAC CR_GL2C_MUL_IN THEN
      ASM_SIMP_TAC[CR_IWASAWA_CHART_IN_GL;
                   COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC
   `prod_topology (euclidean:(real^4)topology)
      (general_linear_topology complex_ring euclidean:
         (complex^2^2)topology)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_EUCLIDEAN;
                    COMPACT_IN_COMPLEX_ROW_ISOMETRY];
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^4)topology` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST; CR_CONTINUOUS_MAP_IWASAWA_CHART];
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]]]);;

(* ------------------------------------------------------------------------- *)
(* G. The left translations of P in the chart and the Haar measure of P.     *)
(* ------------------------------------------------------------------------- *)

let CR_IWASAWA_SHEAR = prove
 (`!(a:real^4) (q:real^4).
     cbd_real_iwasawa_coords
      (ring_matrix_mul complex_ring
         (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q)) =
     vector[a$1 + q$1; a$2 + q$2;
            q$3 + exp(q$2 - q$1) * a$3;
            q$4 + exp(q$2 - q$1) * a$4]`,
  REWRITE_TAC[CR_IWASAWA_CHART_MUL; CR_IWASAWA_COORDS_CHART]);;

let CR_IWASAWA_SHEAR_HAS_DERIVATIVE = prove
 (`!(a:real^4) (p:real^4).
     ((\q:real^4. cbd_real_iwasawa_coords
                   (ring_matrix_mul complex_ring
                     (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q)))
      has_derivative
      (\h. (vector[vector[&1; &0; &0; &0];
                   vector[&0; &1; &0; &0];
                   vector[--(exp(p$2 - p$1) * a$3);
                          exp(p$2 - p$1) * a$3; &1; &0];
                   vector[--(exp(p$2 - p$1) * a$4);
                          exp(p$2 - p$1) * a$4; &0; &1]]:real^4^4) ** h))
     (at p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CR_IWASAWA_SHEAR] THEN
  ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4;
           VECTOR_4] THEN
  REPEAT CONJ_TAC THEN CR_DIFF_LIFT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[LIFT_EQ] THEN CONV_TAC REAL_RING);;

let CR_IWASAWA_SHEAR_DET = prove
 (`!(a:real^4) (p:real^4).
     det(matrix(\h:real^4.
        (vector[vector[&1; &0; &0; &0];
                vector[&0; &1; &0; &0];
                vector[--(exp(p$2 - p$1) * a$3);
                       exp(p$2 - p$1) * a$3; &1; &0];
                vector[--(exp(p$2 - p$1) * a$4);
                       exp(p$2 - p$1) * a$4; &0; &1]]:real^4^4) ** h)) = &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; DET_4; VECTOR_4] THEN
  CONV_TAC REAL_RING);;

let CR_IWASAWA_SHEAR_INVERSE = prove
 (`!a:real^4. ?a':real^4.
      (!q. cbd_real_iwasawa_coords
            (ring_matrix_mul complex_ring (cbd_real_iwasawa_chart a')
              (cbd_real_iwasawa_chart
                (cbd_real_iwasawa_coords
                  (ring_matrix_mul complex_ring
                    (cbd_real_iwasawa_chart a)
                    (cbd_real_iwasawa_chart q))))) = q) /\
      (!q. cbd_real_iwasawa_coords
            (ring_matrix_mul complex_ring (cbd_real_iwasawa_chart a)
              (cbd_real_iwasawa_chart
                (cbd_real_iwasawa_coords
                  (ring_matrix_mul complex_ring
                    (cbd_real_iwasawa_chart a')
                    (cbd_real_iwasawa_chart q))))) = q)`,
  GEN_TAC THEN
  EXISTS_TAC `vector[--((a:real^4)$1); --(a$2);
                     --(exp(a$1 - a$2) * a$3);
                     --(exp(a$1 - a$2) * a$4)]:real^4` THEN
  REWRITE_TAC[CR_IWASAWA_SHEAR; VECTOR_4] THEN
  CONJ_TAC THEN X_GEN_TAC `q:real^4` THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  REWRITE_TAC[REAL_EXP_SUB; REAL_EXP_ADD; REAL_EXP_NEG] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_EXP_NZ))
   [`(a:real^4)$1`; `(a:real^4)$2`; `(q:real^4)$1`; `(q:real^4)$2`] THEN
  CONV_TAC REAL_FIELD);;

let CR_IWASAWA_SHEAR_LEBESGUE = prove
 (`!(a:real^4) (b:real^4->bool).
      (lebesgue_measurable
        {q | cbd_real_iwasawa_coords
              (ring_matrix_mul complex_ring
                (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q)) IN b}
                  <=>
       lebesgue_measurable b) /\
      (measurable
        {q | cbd_real_iwasawa_coords
              (ring_matrix_mul complex_ring
                (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q)) IN b}
                  <=>
       measurable b) /\
      measure
        {q | cbd_real_iwasawa_coords
              (ring_matrix_mul complex_ring
                (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q)) IN b} =
      measure b`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `a':real^4` STRIP_ASSUME_TAC
   (SPEC `a:real^4` CR_IWASAWA_SHEAR_INVERSE) THEN
  MP_TAC(ISPECL
   [`\q:real^4. cbd_real_iwasawa_coords
                 (ring_matrix_mul complex_ring
                   (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q))`;
    `\q:real^4. cbd_real_iwasawa_coords
                 (ring_matrix_mul complex_ring
                   (cbd_real_iwasawa_chart a') (cbd_real_iwasawa_chart q))`;
    `\p:real^4. \h:real^4.
        (vector[vector[&1; &0; &0; &0];
                vector[&0; &1; &0; &0];
                vector[--(exp(p$2 - p$1) * (a:real^4)$3);
                       exp(p$2 - p$1) * a$3; &1; &0];
                vector[--(exp(p$2 - p$1) * a$4);
                       exp(p$2 - p$1) * a$4; &0; &1]]:real^4^4) ** h`;
    `\p:real^4. \h:real^4.
        (vector[vector[&1; &0; &0; &0];
                vector[&0; &1; &0; &0];
                vector[--(exp(p$2 - p$1) * (a':real^4)$3);
                       exp(p$2 - p$1) * a'$3; &1; &0];
                vector[--(exp(p$2 - p$1) * a'$4);
                       exp(p$2 - p$1) * a'$4; &0; &1]]:real^4^4) ** h`]
   LEBESGUE_MEASURE_UNIMODULAR_PREIMAGE) THEN
  REWRITE_TAC[CR_IWASAWA_SHEAR_HAS_DERIVATIVE; CR_IWASAWA_SHEAR_DET;
              REAL_ABS_NUM] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:real^4->bool`) THEN
  REWRITE_TAC[]);;

let CR_IWASAWA_BOREL_MEASURE_COMPONENTS = prove
 (`measure_carrier
     (pushforward_measure cbd_real_iwasawa_chart
        (IMAGE cbd_real_iwasawa_chart (:real^4))
        (lebesgue_measure:(real^4)measure_space)) =
   IMAGE cbd_real_iwasawa_chart (:real^4) /\
   !s. s SUBSET IMAGE cbd_real_iwasawa_chart (:real^4)
       ==> (s IN measure_sets
              (pushforward_measure cbd_real_iwasawa_chart
                 (IMAGE cbd_real_iwasawa_chart (:real^4))
                 (lebesgue_measure:(real^4)measure_space)) <=>
            lebesgue_measurable {q | cbd_real_iwasawa_chart q IN s}) /\
           (s IN measure_finite
              (pushforward_measure cbd_real_iwasawa_chart
                 (IMAGE cbd_real_iwasawa_chart (:real^4))
                 (lebesgue_measure:(real^4)measure_space)) <=>
            measurable {q | cbd_real_iwasawa_chart q IN s}) /\
           measure_value
              (pushforward_measure cbd_real_iwasawa_chart
                 (IMAGE cbd_real_iwasawa_chart (:real^4))
                 (lebesgue_measure:(real^4)measure_space)) s =
           measure_value lebesgue_measure {q | cbd_real_iwasawa_chart q IN s}`,
  MP_TAC(ISPECL [`cbd_real_iwasawa_chart`;
                 `IMAGE cbd_real_iwasawa_chart (:real^4)`;
                 `lebesgue_measure:(real^4)measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [SIMP_TAC[FUN_IN_IMAGE; IN_UNIV]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LEBESGUE_MEASURE_CARRIER; IN_UNIV;
                  LEBESGUE_MEASURE_SETS; LEBESGUE_MEASURE_FINITE] THEN
  SIMP_TAC[]);;

let CR_HAAR_MEASURE_IWASAWA_BOREL = prove
 (`haar_measure
     (subgroup_generated (general_linear_group complex_ring)
                         (IMAGE cbd_real_iwasawa_chart (:real^4)))
     (subtopology (general_linear_topology complex_ring euclidean)
                  (IMAGE cbd_real_iwasawa_chart (:real^4)))
     (pushforward_measure cbd_real_iwasawa_chart
        (IMAGE cbd_real_iwasawa_chart (:real^4))
        (lebesgue_measure:(real^4)measure_space))`,
  STRIP_ASSUME_TAC CR_IWASAWA_BOREL_TOPOLOGY THEN
  STRIP_ASSUME_TAC CR_IWASAWA_BOREL_MEASURE_COMPONENTS THEN
  ASM_REWRITE_TAC[haar_measure] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`euclidean:(real^4)topology`;
      `subtopology (general_linear_topology complex_ring euclidean)
                   (IMAGE cbd_real_iwasawa_chart (:real^4))`;
      `cbd_real_iwasawa_chart`; `cbd_real_iwasawa_coords`;
      `lebesgue_measure:(real^4)measure_space`]
     RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC) THEN
    ASM_REWRITE_TAC[CR_IWASAWA_BOREL_HOMEOMORPHIC_MAPS] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(INST_TYPE [`:4`,`:N`] LEBESGUE_MEASURE_HAAR) THEN
    SIMP_TAC[haar_measure];
    REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `a:real^4` THEN X_GEN_TAC `t:complex^2^2->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN IMAGE cbd_real_iwasawa_chart (:real^4) /\
           ring_matrix_mul complex_ring (cbd_real_iwasawa_chart a) x IN t}
      SUBSET IMAGE cbd_real_iwasawa_chart (:real^4)`
    ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `{q:real^4 |
        cbd_real_iwasawa_chart q IN
        {x | x IN IMAGE cbd_real_iwasawa_chart (:real^4) /\
             ring_matrix_mul complex_ring (cbd_real_iwasawa_chart a) x IN t}} =
      {q | cbd_real_iwasawa_coords
            (ring_matrix_mul complex_ring
              (cbd_real_iwasawa_chart a) (cbd_real_iwasawa_chart q)) IN
           {q' | cbd_real_iwasawa_chart q' IN t}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `q:real^4` THEN
      SIMP_TAC[FUN_IN_IMAGE; IN_UNIV] THEN
      REWRITE_TAC[CR_IWASAWA_CHART_MUL; CR_IWASAWA_COORDS_CHART];
      ALL_TAC] THEN
    REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; CR_IWASAWA_SHEAR_LEBESGUE];
    ASM_SIMP_TAC[measure_null; SUBSET_REFL] THEN
    SIMP_TAC[FUN_IN_IMAGE; IN_UNIV; UNIV_GSPEC; NOT_MEASURABLE_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* H. The image of a Haar measure of GL2(C) under the Iwasawa coordinates.   *)
(* ------------------------------------------------------------------------- *)

let CR_HAAR_MEASURE_GL2C_FACTS = prove
 (`!mu:(complex^2^2)measure_space.
      haar_measure (general_linear_group complex_ring)
          (general_linear_topology complex_ring euclidean) mu
        ==> measure_carrier mu =
            group_carrier(general_linear_group complex_ring) /\
            (!s. borel_in (general_linear_topology complex_ring euclidean) s
                 ==> s IN measure_sets mu) /\
            (!k. compact_in (general_linear_topology complex_ring euclidean) k
                 ==> k IN measure_finite mu) /\
            left_invariant_measure (general_linear_group complex_ring) mu /\
            ~measure_null mu
               (group_carrier(general_linear_group complex_ring))`,
  GEN_TAC THEN
  REWRITE_TAC[haar_measure; radon_measure;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  SIMP_TAC[]);;

let CR_IWASAWA_CHART_IN_IMAGE = prove
 (`!(q:real^4) b.
     cbd_real_iwasawa_chart q IN IMAGE cbd_real_iwasawa_chart b <=> q IN b`,
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[CR_IWASAWA_COORDS_CHART]);;

let CR_IWASAWA_BOREL_MEASURE_IMAGE = prove
 (`!b:real^4->bool.
     (IMAGE cbd_real_iwasawa_chart b IN
      measure_finite
       (pushforward_measure cbd_real_iwasawa_chart
          (IMAGE cbd_real_iwasawa_chart (:real^4))
          (lebesgue_measure:(real^4)measure_space)) <=>
      measurable b) /\
     measure_value
       (pushforward_measure cbd_real_iwasawa_chart
          (IMAGE cbd_real_iwasawa_chart (:real^4))
          (lebesgue_measure:(real^4)measure_space))
       (IMAGE cbd_real_iwasawa_chart b) =
     measure_value lebesgue_measure b`,
  GEN_TAC THEN
  MP_TAC(SPEC `IMAGE cbd_real_iwasawa_chart (b:real^4->bool)`
    (CONJUNCT2 CR_IWASAWA_BOREL_MEASURE_COMPONENTS)) THEN
  SIMP_TAC[IMAGE_SUBSET; SUBSET_UNIV; CR_IWASAWA_CHART_IN_IMAGE;
           SET_RULE `{x:real^4 | x IN b} = b`]);;

let CR_IWASAWA_PROJ_LMUL = prove
 (`!a x. a IN IMAGE cbd_real_iwasawa_chart (:real^4) /\
         x IN group_carrier(general_linear_group complex_ring)
         ==> cbd_real_iwasawa_chart
              (cbd_real_iwasawa_coords(ring_matrix_mul complex_ring a x)) =
             ring_matrix_mul complex_ring a
              (cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CR_IWASAWA_COORDS_LMUL; CR_IWASAWA_CHART_MUL]);;

let CR_IWASAWA_PROJ_PROPER = prove
 (`!k. compact_in
         (subtopology (general_linear_topology complex_ring euclidean)
                      (IMAGE cbd_real_iwasawa_chart (:real^4))) k
       ==> compact_in (general_linear_topology complex_ring euclidean)
            {x | x IN group_carrier(general_linear_group complex_ring) /\
                 cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x) IN k}`,
  X_GEN_TAC `k:complex^2^2->bool` THEN
  REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(general_linear_group complex_ring) /\
         cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x) IN k} =
    {x | x IN group_carrier(general_linear_group complex_ring) /\
         cbd_real_iwasawa_coords x IN IMAGE cbd_real_iwasawa_coords k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:complex^2^2` THEN
    ASM_CASES_TAC
     `(x:complex^2^2) IN group_carrier(general_linear_group complex_ring)` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      EXISTS_TAC `cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x)` THEN
      ASM_REWRITE_TAC[CR_IWASAWA_COORDS_CHART];
      DISCH_THEN(X_CHOOSE_THEN `y:complex^2^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?q:real^4. y = cbd_real_iwasawa_chart q`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(y:complex^2^2) IN k` THEN
      ASM_REWRITE_TAC[CR_IWASAWA_COORDS_CHART]];
    ALL_TAC] THEN
  MATCH_MP_TAC CR_IWASAWA_COORDS_PROPER THEN
  REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC
   `general_linear_topology complex_ring euclidean:(complex^2^2)topology` THEN
  ASM_REWRITE_TAC[CR_CONTINUOUS_MAP_IWASAWA_COORDS]);;

let CR_GL2C_HAAR_COORDS = prove
 (`!mu:(complex^2^2)measure_space.
      haar_measure (general_linear_group complex_ring)
          (general_linear_topology complex_ring euclidean) mu
        ==> ?c. &0 < c /\
                !b:real^4->bool.
                    borel b
                    ==> ({x | x IN group_carrier
                                    (general_linear_group complex_ring) /\
                              cbd_real_iwasawa_coords x IN b} IN
                         measure_finite mu <=> measurable b) /\
                        measure_value mu
                          {x | x IN group_carrier
                                     (general_linear_group complex_ring) /\
                               cbd_real_iwasawa_coords x IN b} =
                        c * measure_value lebesgue_measure b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `mu:(complex^2^2)measure_space`;
    `IMAGE cbd_real_iwasawa_chart (:real^4)`;
    `pushforward_measure cbd_real_iwasawa_chart
       (IMAGE cbd_real_iwasawa_chart (:real^4))
       (lebesgue_measure:(real^4)measure_space)`;
    `\x:complex^2^2. cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x)`]
   HAAR_MEASURE_EQUIVARIANT_PROPER_IMAGE) THEN
  ASM_REWRITE_TAC[CR_IWASAWA_BOREL_SUBGROUP; CR_HAAR_MEASURE_IWASAWA_BOREL;
                  CR_IWASAWA_BOREL_TOPOLOGY; CR_IWASAWA_PROJ_PROPER] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; CR_IWASAWA_PROJ_LMUL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[FUN_IN_IMAGE; IN_UNIV] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^4)topology` THEN
    REWRITE_TAC[CR_CONTINUOUS_MAP_IWASAWA_COORDS;
                CR_CONTINUOUS_MAP_IWASAWA_CHART];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "main"))) THEN
  SUBGOAL_THEN
   `!b:real^4->bool.
       borel b
       ==> ({x | x IN group_carrier(general_linear_group complex_ring) /\
                 cbd_real_iwasawa_coords x IN b} IN measure_finite mu <=>
            c = &0 \/ measurable b) /\
           measure_value mu
             {x | x IN group_carrier(general_linear_group complex_ring) /\
                  cbd_real_iwasawa_coords x IN b} =
           c * measure_value lebesgue_measure b`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `b:real^4->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "main" (MP_TAC o SPEC
     `IMAGE cbd_real_iwasawa_chart (b:real^4->bool)`) THEN
    REWRITE_TAC[CR_IWASAWA_CHART_IN_IMAGE; CR_IWASAWA_BOREL_MEASURE_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `euclidean:(real^4)topology` THEN
    ASM_REWRITE_TAC[BOREL_IN_EUCLIDEAN; HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `cbd_real_iwasawa_coords` THEN
    REWRITE_TAC[CR_IWASAWA_BOREL_HOMEOMORPHIC_MAPS];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_HAAR_MEASURE_GL2C_FACTS) THEN
  SUBGOAL_THEN `~(c = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `(:real^4)`) THEN
    REWRITE_TAC[BOREL_UNIV; IN_UNIV] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    REWRITE_TAC[SET_RULE `{x:complex^2^2 | x IN s} = s`] THEN
    UNDISCH_TAC
     `~measure_null mu
        (group_carrier(general_linear_group complex_ring):
           complex^2^2->bool)` THEN
    REWRITE_TAC[measure_null] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  EXISTS_TAC `c:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `b:real^4->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "tr" (MP_TAC o SPEC `b:real^4->bool`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* I. The box and the two forms of the integral formula.                     *)
(* ------------------------------------------------------------------------- *)

let CR_BOX_C_COORDS = prove
 (`cbd_real_box_c =
   {x | x IN group_carrier(general_linear_group complex_ring) /\
        cbd_real_iwasawa_coords x IN interval[vec 0:real^4,vec 1]}`,
  REWRITE_TAC[cbd_real_box_c; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `g:complex^2^2` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_REAL_INTERVAL] THEN
    MAP_EVERY X_GEN_TAC
     [`b1:real`; `b2:real`; `v:complex`; `k:complex^2^2`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (Cx b1) (Cx b1 * v) (Cx(&0)) (Cx b2) =
      cbd_real_iwasawa_chart(vector[log b1; log b2; Re v; Im v])`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[cbd_real_iwasawa_chart; VECTOR_4; COMPLEX] THEN
      SUBGOAL_THEN `exp(log b1) = b1 /\ exp(log b2) = b2`
       (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THEN MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[CR_IWASAWA_COORDS_CHART_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CR_GL2C_MUL_IN THEN
      ASM_SIMP_TAC[CR_IWASAWA_CHART_IN_GL;
                   COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP];
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4;
                  VEC_COMPONENT] THEN
      MP_TAC(SPECL [`b1:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN
      MP_TAC(SPECL [`b2:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN
      MP_TAC(SPEC `b1:real` LOG_POS) THEN
      MP_TAC(SPEC `b2:real` LOG_POS) THEN
      REWRITE_TAC[LOG_EXP] THEN ASM_REAL_ARITH_TAC];
    STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC o
      MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
    ABBREV_TAC `q = cbd_real_iwasawa_coords g` THEN
    MAP_EVERY EXISTS_TAC
     [`exp((q:real^4)$1)`; `exp((q:real^4)$2)`;
      `complex((q:real^4)$3,q$4)`; `k:complex^2^2`] THEN
    UNDISCH_TAC `(q:real^4) IN interval[vec 0,vec 1]` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VEC_COMPONENT] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[RE; IM; IN_REAL_INTERVAL; REAL_EXP_MONO_LE;
                    GSYM cbd_real_iwasawa_chart] THEN
    MP_TAC(SPEC `(q:real^4)$1` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `(q:real^4)$2` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC]);;

let CR_GL2C_HAAR_IWASAWA_EXP = prove
 (`!(mu:(complex^2^2)measure_space).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu
     ==> &0 < measure_value mu cbd_real_box_c /\
         !fq:complex^2^2->real^N.
           borel_measurable_map
            (general_linear_topology complex_ring euclidean,euclidean) fq /\
           (!x k. x IN group_carrier(general_linear_group complex_ring) /\
                  complex_row_isometry k
                  ==> fq(ring_matrix_mul complex_ring x k) = fq x)
           ==> (measure_integrable mu fq <=>
                measure_integrable lebesgue_measure
                  (\q:real^4. fq(cbd_real_iwasawa_chart q))) /\
               measure_integral mu fq =
               measure_value mu cbd_real_box_c %
               measure_integral lebesgue_measure
                  (\q:real^4. fq(cbd_real_iwasawa_chart q))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "main")) o
   MATCH_MP CR_GL2C_HAAR_COORDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_HAAR_MEASURE_GL2C_FACTS) THEN
  SUBGOAL_THEN `measure_value mu cbd_real_box_c = c` SUBST1_TAC THENL
   [REWRITE_TAC[CR_BOX_C_COORDS] THEN
    USE_THEN "main" (MP_TAC o SPEC `interval[vec 0:real^4,vec 1]`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CLOSED_IMP_BOREL THEN REWRITE_TAC[CLOSED_INTERVAL];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    SIMP_TAC[LEBESGUE_MEASURE_VALUE; MEASURABLE_INTERVAL; MEASURE_INTERVAL;
             CONTENT_UNIT; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `fq:complex^2^2->real^N` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`cbd_real_iwasawa_coords`; `(:real^4)`; `mu:(complex^2^2)measure_space`;
    `\q:real^4. (fq:complex^2^2->real^N)(cbd_real_iwasawa_chart q)`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[IN_UNIV; o_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`mu:(complex^2^2)measure_space`;
    `\x:complex^2^2. (fq:complex^2^2->real^N)
        (cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x))`;
    `fq:complex^2^2->real^N`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC o
      MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CR_IWASAWA_CHART_IN_GL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`euclidean:(real^4)topology`; `lebesgue_measure:(real^4)measure_space`;
    `pushforward_measure cbd_real_iwasawa_coords (:real^4)
       (mu:(complex^2^2)measure_space)`;
    `c:real`;
    `\q:real^4. (fq:complex^2^2->real^N)(cbd_real_iwasawa_chart q)`]
   MEASURE_INTEGRAL_BOREL_SCALED_MEASURE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`cbd_real_iwasawa_coords`; `(:real^4)`;
      `mu:(complex^2^2)measure_space`] PUSHFORWARD_MEASURE) THEN
    REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; LEBESGUE_MEASURE_CARRIER;
                    BOREL_IN_EUCLIDEAN; SUBSET_UNIV; IN_ELIM_THM;
                    LEBESGUE_MEASURE_SETS; LEBESGUE_MEASURE_FINITE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:real^4->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BOREL_IMP_LEBESGUE_MEASURABLE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_topology complex_ring euclidean:
           (complex^2^2)topology`;
        `euclidean:(real^4)topology`; `cbd_real_iwasawa_coords`;
        `s:real^4->bool`] BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[CR_CONTINUOUS_MAP_IWASAWA_COORDS; BOREL_IN_EUCLIDEAN;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC
       `general_linear_topology complex_ring euclidean:
          (complex^2^2)topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP;
                   CR_CONTINUOUS_MAP_IWASAWA_CHART]];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[]]);;

let CR_IWASAWA_EXP_DET = prove
 (`!q:real^4.
     det(vector[vector[exp(q$1); &0; &0; &0];
                vector[&0; exp(q$2); &0; &0];
                vector[&0; &0; &1; &0];
                vector[&0; &0; &0; &1]]:real^4^4) = exp(q$1) * exp(q$2)`,
  GEN_TAC THEN REWRITE_TAC[DET_4; VECTOR_4] THEN CONV_TAC REAL_RING);;

let CR_IWASAWA_EXP_CHANGE = prove
 (`!fv:real^4->real^N.
     (measure_integrable
        (restrict_measure lebesgue_measure {p:real^4 | &0 < p$1 /\ &0 < p$2})
        (\p. inv(p$1 * p$2) % fv p) <=>
      measure_integrable lebesgue_measure
        (\q:real^4. fv(vector[exp(q$1); exp(q$2); q$3; q$4]))) /\
     measure_integral
        (restrict_measure lebesgue_measure {p:real^4 | &0 < p$1 /\ &0 < p$2})
        (\p. inv(p$1 * p$2) % fv p) =
     measure_integral lebesgue_measure
        (\q:real^4. fv(vector[exp(q$1); exp(q$2); q$3; q$4]))`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\q:real^4. vector[exp(q$1); exp(q$2); q$3; q$4]:real^4`;
    `\q:real^4. \h:real^4.
        (vector[vector[exp(q$1); &0; &0; &0];
                vector[&0; exp(q$2); &0; &0];
                vector[&0; &0; &1; &0];
                vector[&0; &0; &0; &1]]:real^4^4) ** h`;
    `(:real^4)`;
    `\p:real^4. inv(p$1 * p$2) % (fv:real^4->real^N) p`]
   MEASURE_INTEGRAL_RESTRICT_LEBESGUE_CHANGE_OF_VARIABLES) THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; WITHIN_UNIV; IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:real^4` THEN
      ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4;
               VECTOR_4] THEN
      REPEAT CONJ_TAC THEN CR_DIFF_LIFT_TAC THEN GEN_TAC THEN
      REWRITE_TAC[LIFT_EQ] THEN CONV_TAC REAL_RING;
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; REAL_EXP_INJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\q:real^4. vector[exp(q$1); exp(q$2); q$3; q$4]:real^4) (:real^4) =
    {p | &0 < p$1 /\ &0 < p$2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `p:real^4` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4; REAL_EXP_POS_LT];
      STRIP_TAC THEN
      EXISTS_TAC `vector[log((p:real^4)$1); log(p$2); p$3; p$4]:real^4` THEN
      ASM_SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; EXP_LOG]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[CR_RESTRICT_LEBESGUE_UNIV] THEN
  REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; CR_IWASAWA_EXP_DET; VECTOR_4;
              REAL_ABS_MUL; REAL_ABS_EXP; VECTOR_MUL_ASSOC] THEN
  SIMP_TAC[REAL_MUL_RINV; REAL_ENTIRE; REAL_EXP_NZ; VECTOR_MUL_LID]);;

(* The main theorem.                                                         *)
let CR_GL2C_HAAR_IWASAWA = prove
 (`!(mu:(complex^2^2)measure_space).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu
     ==> &0 < measure_value mu cbd_real_box_c /\
         !fq:complex^2^2->real^N.
           borel_measurable_map
            (general_linear_topology complex_ring euclidean,euclidean) fq /\
           (!x k. x IN group_carrier (general_linear_group complex_ring) /\
                  complex_row_isometry k
                  ==> fq(ring_matrix_mul complex_ring x k) = fq x)
           ==> (measure_integrable mu fq <=>
                measure_integrable
                  (restrict_measure lebesgue_measure
                     {p:real^4 | &0 < p$1 /\ &0 < p$2})
                  (\p. inv(p$1 * p$2) %
                       fq(ring_mat2 (Cx(p$1)) (Cx(p$1) * complex(p$3,p$4))
                                    (Cx(&0)) (Cx(p$2))))) /\
               measure_integral mu fq =
               measure_value mu cbd_real_box_c %
               measure_integral
                  (restrict_measure lebesgue_measure
                     {p:real^4 | &0 < p$1 /\ &0 < p$2})
                  (\p. inv(p$1 * p$2) %
                       fq(ring_mat2 (Cx(p$1)) (Cx(p$1) * complex(p$3,p$4))
                                    (Cx(&0)) (Cx(p$2))))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_GL2C_HAAR_IWASAWA_EXP) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `fq:complex^2^2->real^N` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fq:complex^2^2->real^N`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  MP_TAC(ISPEC
   `\p:real^4. (fq:complex^2^2->real^N)
       (ring_mat2 (Cx(p$1)) (Cx(p$1) * complex(p$3,p$4)) (Cx(&0)) (Cx(p$2)))`
   CR_IWASAWA_EXP_CHANGE) THEN
  REWRITE_TAC[VECTOR_4; GSYM cbd_real_iwasawa_chart] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* J. The bridge from smooth_compact_gl2c.                                   *)
(* ------------------------------------------------------------------------- *)

let CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph
     ==> continuous_map
           (general_linear_topology complex_ring euclidean,euclidean) ph /\
         compact_in (general_linear_topology complex_ring euclidean)
           (general_linear_topology complex_ring euclidean closure_of
            {x | ~(ph x = vec 0)})`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `d8 = \m:complex^2^2.
           vector[Re(m$1$1); Im(m$1$1); Re(m$1$2); Im(m$1$2);
                  Re(m$2$1); Im(m$2$1); Re(m$2$2); Im(m$2$2)]:real^8` THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology complex_ring euclidean,euclidean)
                   (d8:complex^2^2->real^8)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d8" THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_8_LOCAL;
                FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN
    STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:complex^2^2.
      ring_mat2 (complex((d8 m:real^8)$1,(d8 m)$2))
                (complex((d8 m)$3,(d8 m)$4))
                (complex((d8 m)$5,(d8 m)$6))
                (complex((d8 m)$7,(d8 m)$8)) = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "d8" THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `ph:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[smooth_on] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; higher_partial] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(\x:real^8. (ph:complex^2^2->complex)
         (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                    (complex(x$5,x$6)) (complex(x$7,x$8)))) o
      (d8:complex^2^2->real^8)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[o_THM];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^8)topology` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_compact_gl2c]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^8->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology complex_ring euclidean)
      (IMAGE (\x:real^8. ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                 (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclidean (k:real^8->bool)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                      COMPACT_IN_EUCLIDEAN];
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
      ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      SUBGOAL_THEN
       `!i j. continuous_map (subtopology euclidean (k:real^8->bool),euclidean)
                (\x:real^8. complex(x$i,x$j))`
       (fun th -> REWRITE_TAC[th]) THEN
      REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `IMAGE (\x:real^8. ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
              (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) k` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; COMPLEX_VEC_0] THEN
    X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `(d8:complex^2^2->real^8) m` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_REWRITE_TAC[CR_GL2C_HAUSDORFF]]);;

the_interface := cbd_real_iwasawa_saved_interface;;
