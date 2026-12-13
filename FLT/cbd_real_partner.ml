(* ========================================================================= *)
(* The real partner at the place C over R: supplement of the family          *)
(* FLT/cbd_real_*.ml (Langlands-Tunnell).                                    *)
(*                                                                           *)
(* For a number field k with one infinite place, real, and an extension l of *)
(* degree 2 without real place, cbd_real_arch_partner (k,l) h sg pa          *)
(* (FLT/cbd_defs.ml) is the sum of the two summands of weight 0 and -1       *)
(* of the base change of a function pa on GL2 of the infinite adeles of l    *)
(* (cbd_real_arch_bc, cbd_real_defs.ml), with the constant chosen by         *)
(* cbd_real_arch_scale. Statements proved here:                              *)
(*   CR_ARCH_PARTNER         the real partner of a bi-invariant element of   *)
(*                           the archimedean algebra of l is its designated  *)
(*                           partner (cbd_arch_partner: it matches) and lies *)
(*                           in the algebra of k;                            *)
(*   CR_ARCH_PARTNER_CONV    the real partner of a convolution is the        *)
(*                           convolution of the real partners;               *)
(*   CR_ARCH_PARTNER_FLAT    the real partner commutes with the flat         *)
(*                           fa |-> cnj(fa(x^-1)) * |det x|^(-md);           *)
(*   CR_ARCH_PARTNER_VSUM    it is linear over finite sums.                  *)
(* Method. The field hypotheses of the statements give those of the tree     *)
(* theorem CR_ARCH_BASE_CHANGE (the degree 2 follows from the places:        *)
(* CRS_DEGREE_TWO), and the chosen constant has all the clauses of its       *)
(* conclusion (CRS_REAL_ARCH_SCALE). An element of the algebra of l is a     *)
(* test factor (CRS_ALGEBRA_TEST_FACTOR, through the functions on GL2(C)).   *)
(* The flat is treated on GL2(C) and GL2(R) by the characterization of       *)
(* cbd_real_bc (CR_BC_CLASS, CR_BC_UNIQUE): both transforms take the flat to *)
(* (a1 a2)^(1 - md) times the conjugate of the transform at the inverses;    *)
(* the flat of a smooth compactly supported function on GL2(R) is smooth     *)
(* through the chart (inverse matrix, -- log det), whose derivative is a     *)
(* polynomial in its values (SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE).            *)
(*                                                                           *)
(* Needs FLT/cbd_defs.ml (the definitions of cyclic base change for          *)
(* GL2) and FLT/cbd_real_adelic.ml (CR_ARCH_BASE_CHANGE and the              *)
(* coordinates of GL2 of the infinite adeles). The loads run with            *)
(* type_invention_error off and the text of this file with                   *)
(* type_invention_error on; the interface is saved before the pins of the    *)
(* numeral priorities; both are put back at the end.                         *)
(* ========================================================================= *)

let cbd_real_partner_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
needs "Library/galois_lemmas.ml";;
type_invention_error := true;;

let cbd_real_partner_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* A continuous complex function that vanishes off a compact set is          *)
(* integrable for a Radon measure. (FLT/cuspcyclic.ml, outside the           *)
(* closure of this file, has it for Haar measures:                           *)
(* HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT.)                      *)
let RADON_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(top:A topology) (m:A measure_space) (f:A->complex) (k:A->bool).
     radon_measure top m /\ continuous_map (top,euclidean) f /\
     compact_in top k /\
     (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
     ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
    FIRST_ASSUM(MP_TAC o SPEC `k:A->bool` o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `k:A->bool`]
    (INST_TYPE [`:2`,`:N`] RADON_MEASURE_RESTRICT_COMPACT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `f:A->complex`]
    RESTRICT_MEASURE_INTEGRAL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if x IN k then (f:A->complex) x else vec 0`; `f:A->complex`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* The chain rule for a real function of a real-valued function of several   *)
(* variables. (A local lemma of SMOOTH_ON_COMPOSE_REAL in                    *)
(* FLT/cinfinity.ml, restated.)                                              *)
let HAS_DERIVATIVE_LIFT_COMPOSE_REAL = prove
 (`!(u:real->real) u' (f:real^M->real) f' x.
     (u has_real_derivative u') (atreal (f x)) /\
     ((\y. lift(f y)) has_derivative f') (at x)
     ==> ((\y. lift(u(f y))) has_derivative (\h. u' % f' h)) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:real^M. lift((u:real->real)(f y))) =
    (lift o u o drop) o (\y. lift(f y))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^M. u' % (f':real^M->real^1) h) = (\y. u' % y) o f'`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT]);;

(* Composition of a function that is smooth on the whole space with a map jf *)
(* on an open set whose partial derivatives are smooth functions of its      *)
(* VALUES (such as the inverse of a matrix: the derivative of x^-1 in the    *)
(* direction e is -- x^-1 e x^-1). (The lemma                                *)
(* SMOOTH_ON_COMPOSE_COORDINATES_2 of FLT/cbd_real_twisted.ml is the         *)
(* case of two coordinates.)                                                 *)
let SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE = prove
 (`!(s:real^M->bool) (jf:real^M->real^N) (cf:num->real^N->real^N)
    (hh:real^N->real^P).
     open s /\
     (!a. a IN s
          ==> ?jf'. (jf has_derivative jf') (at a) /\
                    !i. 1 <= i /\ i <= dimindex(:M)
                        ==> jf'(basis i) = cf i (jf a)) /\
     (!i. 1 <= i /\ i <= dimindex(:M) ==> smooth_on (:real^N) (cf i)) /\
     smooth_on (:real^N) hh
     ==> smooth_on s (\a. hh(jf a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:real^N->real^P. smooth_on (:real^N) h
                       ==> !x. h differentiable (at x)`
  ASSUME_TAC THENL
   [MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC
   `\q:real^M->real^P.
      ?h. smooth_on (:real^N) h /\
          !a:real^M. a IN s ==> q a = h((jf:real^M->real^N) a)` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `hh:real^N->real^P` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:real^M->real^P` THEN
    DISCH_THEN(X_CHOOSE_THEN `h:real^N->real^P` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN
    EXISTS_TAC `(h:real^N->real^P) o (jf:real^M->real^N)` THEN
    ASM_SIMP_TAC[o_THM; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
    X_GEN_TAC `a:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
     [REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:real^M->real^P`; `i:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `h:real^N->real^P` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `hw = \u:real^N.
           vsum (1..dimindex(:N))
                (\r. ((cf:num->real^N->real^N) i u)$r %
                     higher_partial [r] (h:real^N->real^P) u)` THEN
  EXISTS_TAC `\a:real^M. (hw:real^N->real^P) ((jf:real^M->real^N) a)` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `hw:real^N->real^P` THEN REWRITE_TAC[] THEN
    EXPAND_TAC "hw" THEN MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\u:real^N. lift(((cf:num->real^N->real^N) i u)$r)`;
      `higher_partial [r] (h:real^N->real^P)`]
     SMOOTH_ON_DROP_MUL_UNIV) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(cf:num->real^N->real^N) i`; `\v:real^N. lift(v$r)`]
       SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  LIFT_ADD; LIFT_CMUL];
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL]];
    ALL_TAC] THEN
  X_GEN_TAC `a:real^M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:real^M` o check (fun th ->
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "has_derivative"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `jf':real^M->real^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frechet_derivative (q:real^M->real^P) (at a) =
    frechet_derivative (h:real^N->real^P) (at ((jf:real^M->real^N) a)) o
    (jf':real^M->real^N)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`(h:real^N->real^P) o (jf:real^M->real^N)`; `s:real^M->bool`] THEN
    ASM_SIMP_TAC[o_THM] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM] THEN EXPAND_TAC "hw" THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
  ASM_SIMP_TAC[]);;

(* A map into real^4 with smooth components is smooth (the case of four      *)
(* components of SMOOTH_ON_VECTOR_2_UNIV).                                   *)
let SMOOTH_ON_VECTOR_4_UNIV = prove
 (`!(f1:real^M->real) (f2:real^M->real) (f3:real^M->real)
    (f4:real^M->real).
     smooth_on (:real^M) (\x. lift(f1 x)) /\
     smooth_on (:real^M) (\x. lift(f2 x)) /\
     smooth_on (:real^M) (\x. lift(f3 x)) /\
     smooth_on (:real^M) (\x. lift(f4 x))
     ==> smooth_on (:real^M) (\x. vector[f1 x; f2 x; f3 x; f4 x]:real^4)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^M. vector[(f1:real^M->real) x; (f2:real^M->real) x;
                       (f3:real^M->real) x; (f4:real^M->real) x]:real^4) =
    (\x. drop(lift(f1 x)) % basis 1 + drop(lift(f2 x)) % basis 2 +
         drop(lift(f3 x)) % basis 3 + drop(lift(f4 x)) % basis 4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
         CONJ_TAC) THEN
  MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN
  ASM_SIMP_TAC[SMOOTH_ON_CONST; OPEN_UNIV]);;

(* The inverse of an invertible real 2 x 2 matrix.                           *)
let MATRIX_INV_RING_MAT2 = prove
 (`!(a:real) (b:real) (c:real) (d:real).
     ~(a * d - b * c = &0)
     ==> matrix_inv(ring_mat2 a b c d:real^2^2) =
         ring_mat2 (d * inv(a * d - b * c)) (--(b * inv(a * d - b * c)))
                   (--(c * inv(a * d - b * c))) (a * inv(a * d - b * c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; CR_CONV_MAT_1; RING_MAT2_EQ] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* A component of the first part of a pair is a smooth function of the pair. *)
let SMOOTH_ON_LIFT_FSTCART_COMPONENT_UNIV = prove
 (`!i. smooth_on (:real^(M,N)finite_sum)
                 (\z:real^(M,N)finite_sum. lift((fstcart z)$i))`,
  GEN_TAC THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
  REWRITE_TAC[OPEN_UNIV; linear; FSTCART_ADD; FSTCART_CMUL;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD;
              LIFT_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant of an archimedean matrix. The first     *)
(* lemma and the proof of the third are local lemmas of                      *)
(* FLT/spectralleaves.ml (fin1537, wnorm537), stated there for the           *)
(* product over the embeddings.                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_NORM_1 = prove
 (`!k:A ring. number_field k
     ==> finite_idele_norm (ring_of_integers k)
         (ring_1(finite_adele_ring(ring_of_integers k))) = &1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  MATCH_MP_TAC(MESON[PRODUCT_CLAUSES]
   `s = {} ==> product s (f:(A->bool)->real) = &1`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `P:A->bool` THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    FINITE_ADELE_VALUATION_1) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN MESON_TAC[]);;

(* The infinite idele norm of a 2 x 2 determinant, embedding by embedding.   *)
let INFINITE_IDELE_NORM_DET_MAT2 = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
     ring_matrix (infinite_adele_ring k) y
     ==> infinite_idele_norm k (ring_matrix_det (infinite_adele_ring k) y) =
         product (complex_embeddings k)
           (\em. norm((y$1$1) em * (y$2$2) em - (y$1$2) em * (y$2$1) em))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MATRIX_COMPONENT_IN_CARRIER) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[infinite_idele_norm] THEN MATCH_MP_TAC PRODUCT_EQ THEN
  X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; INFINITE_ADELE_RING; RESTRICTION]);;

(* The idele norm of the determinant of the adelic matrix of an archimedean  *)
(* matrix is the infinite idele norm of its determinant.                     *)
let IDELE_NORM_DET_ARCH_GL_EMBEDDING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
     number_field k /\ ring_matrix (infinite_adele_ring k) y
     ==> idele_norm k
           (ring_matrix_det (adele_ring k) (arch_gl_embedding k y)) =
         infinite_idele_norm k (ring_matrix_det (infinite_adele_ring k) y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INFINITE_IDELE_NORM_DET_MAT2] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_COMPONENT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^2^2) =
    ring_mat2 (y$1$1,ring_1(finite_adele_ring(ring_of_integers k)))
              (y$1$2,ring_0(finite_adele_ring(ring_of_integers k)))
              (y$2$1,ring_0(finite_adele_ring(ring_of_integers k)))
              (y$2$2,ring_1(finite_adele_ring(ring_of_integers k)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT] THEN
    SIMP_TAC[arch_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_DET_MAT2
    (rand(lhand w)))) THEN
  ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[idele_norm; ring_sub; PROD_RING] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_NEG_0; RING_ADD_RZERO;
               RING_0; RING_1; FINITE_IDELE_NORM_1; REAL_MUL_RID;
               GSYM ring_sub] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; RING_1; FINITE_IDELE_NORM_1; REAL_MUL_RID] THEN
  REWRITE_TAC[infinite_idele_norm] THEN MATCH_MP_TAC PRODUCT_EQ THEN
  X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; INFINITE_ADELE_RING; RESTRICTION]);;

(* ========================================================================= *)
(* Part I. The field hypotheses: the generator is not the identity, the      *)
(* degree is 2, and the hypotheses of CR_ARCH_BASE_CHANGE hold at the chosen *)
(* places.                                                                   *)
(* ========================================================================= *)

(* The generator of a cyclic extension of prime degree is not the identity.  *)
let CRS_CYCLIC_NOT_ID = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg
     ==> ~(sg = group_id(galois_group (k,l) h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `extension_degree (k:A ring,l:B ring) h`]
    GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`;
                 `{group_id (galois_group (k:A ring,l:B ring) h)}`]
    TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
  ASM_MESON_TAC[PRIME_1]);;

(* A cyclic extension of prime degree of a field with one infinite place,    *)
(* real, that has no real place itself has degree 2: the field below has     *)
(* degree 1 over its prime field, and the complex embeddings of the field    *)
(* above come in conjugate pairs.                                            *)
let CRS_DEGREE_TWO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     real_infinite_places l = {}
     ==> extension_degree (k,l) h = 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_embeddings (k:A ring) = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `infinite_place_embedding (k:A ring) v` THEN
    ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` CARD_INFINITE_PLACES_EQ_1) THEN
  ASM_REWRITE_TAC[CARD_SING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; MULT_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_embeddings (l:B ring) = {}` ASSUME_TAC THENL
   [UNDISCH_TAC `real_infinite_places (l:B ring) = {}` THEN
    REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c:num. extension_degree (k:A ring,l:B ring) h = 2 * c`
  (X_CHOOSE_TAC `c:num`) THENL
   [MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `l:B ring` CARD_INFINITE_PLACES) THEN
    ASM_REWRITE_TAC[CARD_CLAUSES; ADD_CLAUSES] THEN DISCH_TAC THEN
    EXISTS_TAC `CARD(infinite_places (l:B ring))` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[prime] THEN
  DISCH_THEN(MP_TAC o SPEC `2` o CONJUNCT2) THEN
  REWRITE_TAC[NUMBER_RULE `(2:num) divides 2 * (c:num)`] THEN ARITH_TAC);;

(* The hypotheses of CR_ARCH_BASE_CHANGE at the chosen places, in its order, *)
(* and the one infinite place of l.                                          *)
let CRS_FIELD_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     real_infinite_places l = {}
     ==> (number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
          galois_extension (k,l) h /\ extension_degree (k,l) h = 2 /\
          infinite_places k = {@v. v IN infinite_places k} /\
          (@v. v IN infinite_places k) IN real_infinite_places k /\
          real_infinite_places l = {} /\
          (@w. w IN infinite_places l) IN infinite_places l /\
          sg IN group_carrier(galois_group (k,l) h) /\
          ~(!x. x IN ring_carrier l ==> sg x = x)) /\
         infinite_places l = {@w. w IN infinite_places l}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CRS_DEGREE_TWO) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CRS_CYCLIC_NOT_ID) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [cbd_cyclic_extension]) THEN
  SUBGOAL_THEN `(@v':A->real. v' IN infinite_places (k:A ring)) = v`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[IN_SING; SELECT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `?w:B->real. w IN infinite_places (l:B ring)` MP_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC `w0 = @w:B->real. w IN infinite_places (l:B ring)` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(sg = group_id(galois_group(k:A ring,l:B ring) h))` THEN
    REWRITE_TAC[GALOIS_GROUP; FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; permutes] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC CR_ARCH_QUADRATIC_PLACES THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Part II. An element of the archimedean algebra of a field with one        *)
(* infinite place, complex, is a test factor (the summands need not be       *)
(* bi-invariant: the sum is taken on GL2(C)).                                *)
(* ========================================================================= *)

let CRS_SMOOTH_COMPACT_GL2C_ZERO = prove
 (`smooth_compact_gl2c (\c:complex^2^2. Cx(&0))`,
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_ON_CONST THEN
    REWRITE_TAC[OPEN_UNIV];
    EXISTS_TAC `{}:real^8->bool` THEN
    REWRITE_TAC[COMPACT_EMPTY; NOT_IN_EMPTY]]);;

let CRS_SMOOTH_COMPACT_GL2C_VSUM = prove
 (`!(ph:num->complex^2^2->complex) (n:num).
     (!j. j < n ==> smooth_compact_gl2c (ph j))
     ==> smooth_compact_gl2c (\c. vsum {j | j < n} (\j. ph j c))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                CRS_SMOOTH_COMPACT_GL2C_ZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `{j:num | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  SUBGOAL_THEN
   `(\c:complex^2^2. (ph:num->complex^2^2->complex) n c +
                     vsum {j | j < n} (\j. ph j c)) =
    (\c. Cx(&1) * ph n c +
         Cx(&1) * (\c. vsum {j | j < n} (\j. ph j c)) c)`
  SUBST1_TAC THENL [REWRITE_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC CR_SMOOTH_COMPACT_GL2C_LINEAR THEN CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let CRS_ALGEBRA_TEST_FACTOR = prove
 (`!(l:B ring) (w:B->real) (pa:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {} /\
     pa IN cbd_arch_algebra l (cbd_ktypes l)
     ==> is_arch_test_factor l pa`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `faj:num->((B->complex)->complex)^2^2->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ABBREV_TAC
   `phj = \(j:num) (c:complex^2^2).
            if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
            else (faj:num->((B->complex)->complex)^2^2->complex) j
                   (arch_inf_gl_incl_at (l:B ring) w c)` THEN
  SUBGOAL_THEN
   `!j:num. j < n
            ==> smooth_compact_gl2c ((phj:num->complex^2^2->complex) j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXPAND_TAC "phj" THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `w:B->real`;
      `(faj:num->((B->complex)->complex)^2^2->complex) j`]
     CR_ARCH_TEST_FACTOR_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c
     (\c:complex^2^2.
        vsum {j:num | j < n}
             (\j. (phj:num->complex^2^2->complex) j c))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CRS_SMOOTH_COMPACT_GL2C_VSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`;
    `\c:complex^2^2.
       vsum {j:num | j < n} (\j. (phj:num->complex^2^2->complex) j c)`;
    `\x:((B->complex)->complex)^2^2.
       vsum {j:num | j < n}
            (\j. (faj:num->((B->complex)->complex)^2^2->complex) j x)`]
   CR_ARCH_TEST_FACTOR_OF_GL2C) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN EXPAND_TAC "phj" THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((B->complex)->complex)^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part III. The chosen constant and the real partner: CR_ARCH_PARTNER.      *)
(* ========================================================================= *)

(* The sum of two test factors of the bi-types of weight 0 and -1 is in the  *)
(* archimedean algebra of the K-types cbd_ktypes k.                          *)
let CRS_REAL_SUM_IN_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) kap
    (phia:((B->complex)->complex)^2^2->complex).
     is_arch_test_factor k (cbd_real_arch_bc k l v w kap 0 phia) /\
     is_arch_test_factor k (cbd_real_arch_bc k l v w kap 1 phia) /\
     is_arch_factor_bi_finite k
       (arch_type_of_char
          (\(u:A->real) (m:complex^2^2).
              if u IN real_infinite_places k
              then arch_weight_char_real (&0) m else Cx(&1)))
       (cbd_real_arch_bc k l v w kap 0 phia) /\
     is_arch_factor_bi_finite k
       (arch_type_of_char
          (\(u:A->real) (m:complex^2^2).
              if u IN real_infinite_places k
              then arch_weight_char_real (-- &1) m else Cx(&1)))
       (cbd_real_arch_bc k l v w kap 1 phia)
     ==> (\x. cbd_real_arch_bc k l v w kap 0 phia x +
              cbd_real_arch_bc k l v w kap 1 phia x) IN
         cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  EXISTS_TAC `2` THEN
  EXISTS_TAC
   `\j:num. if j = 0
            then cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 0 phia
            else cbd_real_arch_bc k l v w kap 1 phia` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `cbd_weight_type (k:A ring) (&0)`;
      EXISTS_TAC `cbd_weight_type (k:A ring) (-- &1)`] THEN
    (CONJ_TAC THENL
      [REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
       REWRITE_TAC[IN_INSERT];
       REWRITE_TAC[cbd_weight_type] THEN CONJ_TAC THEN
       FIRST_ASSUM ACCEPT_TAC]);
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    SUBGOAL_THEN `{j:num | j < 2} = 0..1` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
      REWRITE_TAC[num_CONV `1`; VSUM_CLAUSES_NUMSEG] THEN
      REWRITE_TAC[LE_0; NOT_SUC]]]);;

(* The constant cbd_real_arch_scale (k,l) h sg v w is chosen with the        *)
(* conclusion of CR_ARCH_BASE_CHANGE, so it has all its clauses.             *)
let CRS_REAL_ARCH_SCALE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real) (w:B->real).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
         galois_extension (k,l) h /\ extension_degree (k,l) h = 2 /\
         infinite_places k = {v} /\ v IN real_infinite_places k /\
         real_infinite_places l = {} /\ w IN infinite_places l /\ sg IN
         group_carrier(galois_group (k,l) h) /\ ~(!x. x IN ring_carrier l ==>
         sg x = x)
     ==>
     &0 < (cbd_real_arch_scale (k,l) h sg v w) /\
     (!(m:num) phia psia (a:complex) (b:complex).
     (m = 0 \/ m = 1) /\ is_arch_test_factor l phia /\ arch_bi_invariant l
         phia /\ is_arch_test_factor l psia /\ arch_bi_invariant l psia
     ==> (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) m (\x.
         a * phia x + b * psia x)) =
     (\x. a * (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) m
         phia) x + b * (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h
         sg v w) m psia) x)) /\
     (!phia.
     is_arch_test_factor l phia /\ arch_bi_invariant l phia
     ==> is_arch_test_factor k (cbd_real_arch_bc k l v w (cbd_real_arch_scale
         (k,l) h sg v w) 0 phia) /\
     is_arch_test_factor k (cbd_real_arch_bc k l v w (cbd_real_arch_scale
         (k,l) h sg v w) 1 phia) /\
     is_arch_factor_bi_finite k (arch_type_of_char (\(u:A->real)
         (m:complex^2^2). if u IN real_infinite_places k then
         arch_weight_char_real (&0) m else Cx(&1))) (cbd_real_arch_bc k l v w
         (cbd_real_arch_scale (k,l) h sg v w) 0 phia) /\
     is_arch_factor_bi_finite k (arch_type_of_char (\(u:A->real)
         (m:complex^2^2). if u IN real_infinite_places k then
         arch_weight_char_real (-- &1) m else Cx(&1))) (cbd_real_arch_bc k l v
         w (cbd_real_arch_scale (k,l) h sg v w) 1 phia) /\
     is_arch_test_factor k (\x. (cbd_real_arch_bc k l v w (cbd_real_arch_scale
         (k,l) h sg v w) 0 phia) x + (cbd_real_arch_bc k l v w
         (cbd_real_arch_scale (k,l) h sg v w) 1 phia) x) /\
     is_arch_factor_bi_finite k (arch_type_weights k {&0, -- &1})
     (\x. (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) 0
         phia) x + (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v
         w) 1 phia) x) /\
     are_matching_arch (k,l) h sg phia
     (\x. (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) 0
         phia) x + (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v
         w) 1 phia) x) /\
     is_arch_test_factor l (arch_left_casimir l w phia) /\
     arch_bi_invariant l (arch_left_casimir l w phia) /\
     (!(m:num) lam j x.
     (m = 0 \/ m = 1) /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring k))
     ==> (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) m
         (casimir_shift l w lam j phia)) x =
     casimir_shift k v lam j (cbd_real_arch_bc k l v w (cbd_real_arch_scale
         (k,l) h sg v w) m phia) x)) /\
     (!phia psia.
     is_arch_test_factor l phia /\ arch_bi_invariant l phia /\
         is_arch_test_factor l psia /\ arch_bi_invariant l psia
     ==> is_arch_test_factor l (\x. if x IN
         group_carrier(general_linear_group(infinite_adele_ring l)) then
         measure_integral (arch_haar_gl2 l) (\y. phia y * psia(ring_matrix_mul
         (infinite_adele_ring l) (group_inv
         (general_linear_group(infinite_adele_ring l)) y) x)) else Cx(&0)) /\
     arch_bi_invariant l (\x. if x IN
         group_carrier(general_linear_group(infinite_adele_ring l)) then
         measure_integral (arch_haar_gl2 l) (\y. phia y * psia(ring_matrix_mul
         (infinite_adele_ring l) (group_inv
         (general_linear_group(infinite_adele_ring l)) y) x)) else Cx(&0)) /\
     (!(m:num) x.
     (m = 0 \/ m = 1) /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring k))
     ==> (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) m (\x.
         if x IN group_carrier(general_linear_group(infinite_adele_ring l))
         then measure_integral (arch_haar_gl2 l) (\y. phia y *
         psia(ring_matrix_mul (infinite_adele_ring l) (group_inv
         (general_linear_group(infinite_adele_ring l)) y) x)) else Cx(&0))) x =
     (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
         then measure_integral (arch_haar_gl2 k) (\y. (cbd_real_arch_bc k l v
         w (cbd_real_arch_scale (k,l) h sg v w) m phia) y * (cbd_real_arch_bc
         k l v w (cbd_real_arch_scale (k,l) h sg v w) m psia)(ring_matrix_mul
         (infinite_adele_ring k) (group_inv
         (general_linear_group(infinite_adele_ring k)) y) x)) else Cx(&0)) x)
         /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
         k)) then measure_integral (arch_haar_gl2 k) (\y. (cbd_real_arch_bc k
         l v w (cbd_real_arch_scale (k,l) h sg v w) 0 phia) y *
         (cbd_real_arch_bc k l v w (cbd_real_arch_scale (k,l) h sg v w) 1
         psia)(ring_matrix_mul (infinite_adele_ring k) (group_inv
         (general_linear_group(infinite_adele_ring k)) y) x)) else Cx(&0)) x =
         Cx(&0) /\
     (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
         then measure_integral (arch_haar_gl2 k) (\y. (cbd_real_arch_bc k l v
         w (cbd_real_arch_scale (k,l) h sg v w) 1 phia) y * (cbd_real_arch_bc
         k l v w (cbd_real_arch_scale (k,l) h sg v w) 0 psia)(ring_matrix_mul
         (infinite_adele_ring k) (group_inv
         (general_linear_group(infinite_adele_ring k)) y) x)) else Cx(&0)) x =
         Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  PURE_REWRITE_TAC[cbd_real_arch_scale] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC CR_ARCH_BASE_CHANGE THEN FIRST_ASSUM ACCEPT_TAC);;

(* The data of the real partner under the hypotheses of the statements: the  *)
(* chosen places v0, w0 and the chosen constant kap, with the field facts,   *)
(* the clauses of the constant and the form of the partner. A tactic: it     *)
(* expects the three field hypotheses among the assumptions and leaves       *)
(* v0, w0, kap abbreviated, the facts of CRS_FIELD_FACTS and the clauses of  *)
(* CRS_REAL_ARCH_SCALE as assumptions (the clause on single factors under    *)
(* the label "single", the linear one under "linear", the one on             *)
(* convolutions under "conv").                                               *)
let CRS_PARTNER_DATA_TAC : tactic =
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CRS_FIELD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v0 = @v:A->real. v IN infinite_places (k:A ring)` THEN
  ABBREV_TAC `w0 = @w:B->real. w IN infinite_places (l:B ring)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hypa") (LABEL_TAC "onel")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `v0:A->real`; `w0:B->real`] CRS_REAL_ARCH_SCALE) THEN
  ANTS_TAC THENL [USE_THEN "hypa" ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `kap = cbd_real_arch_scale (k:A ring,l:B ring) h sg v0 w0` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "linear")
    (CONJUNCTS_THEN2 (LABEL_TAC "single") (LABEL_TAC "conv")))) THEN
  USE_THEN "hypa" STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `!pa:((B->complex)->complex)^2^2->complex.
      cbd_real_arch_partner (k:A ring,l:B ring) h sg pa =
      (\x. cbd_real_arch_bc k l v0 w0 kap 0 pa x +
           cbd_real_arch_bc k l v0 w0 kap 1 pa x)`
  (LABEL_TAC "partner") THENL
   [GEN_TAC THEN REWRITE_TAC[cbd_real_arch_partner] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The function on GL2(C) of a bi-invariant test factor of l at the chosen   *)
(* place (CR_ARCH_LOCAL_DATA; the tactic CR_ADELIC_LOCAL_DATA_TAC of the     *)
(* family with w0 in the place of w): the cut-off function is replaced by    *)
(* the variable ph, with its properties as assumptions.                      *)
let CRS_LOCAL_DATA_TAC phia ph =
  MP_TAC(ISPECL [`l:B ring`; `w0:B->real`; phia] CR_ARCH_LOCAL_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN ph (CONJUNCTS_THEN2
    (fun th -> SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC(SYM th))
    STRIP_ASSUME_TAC));;

(* The real partner of a bi-invariant element of the algebra of l is its     *)
(* designated partner and lies in the algebra of k.                          *)
let CR_ARCH_PARTNER = prove
 (`!(k:A ring) (l:B ring) h sg pa.
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     extension_degree (k,l) h = 2 /\ real_infinite_places l = {} /\
     pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa
     ==> cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa
           (cbd_real_arch_partner (k,l) h sg pa) /\
         cbd_real_arch_partner (k,l) h sg pa IN
         cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CRS_PARTNER_DATA_TAC THEN
  SUBGOAL_THEN `is_arch_test_factor (l:B ring) pa` ASSUME_TAC THENL
   [MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN EXISTS_TAC `w0:B->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "single"
   (MP_TAC o SPEC `pa:((B->complex)->complex)^2^2->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "partner" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cbd_arch_partner] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "partner" (fun th -> REWRITE_TAC[th]);
    MATCH_MP_TAC CRS_REAL_SUM_IN_ALGEBRA THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Part IV. The real partner of a convolution: CR_ARCH_PARTNER_CONV.         *)
(* ========================================================================= *)

(* The integrand of a convolution of smooth compactly supported functions on *)
(* GL2(R) is integrable, and the convolution is additive in both factors.    *)
let CRS_CONV_INTEGRABLE_R = prove
 (`!(mr:(real^2^2)measure_space) (f:real^2^2->complex)
    (gf:real^2^2->complex) (z:real^2^2).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mr /\
     smooth_compact_gl2r f /\ smooth_compact_gl2r gf
     ==> measure_integrable mr (\y. f y * gf(matrix_inv y ** z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:real^2^2->complex` CR_CONV_GL2R_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:real^2^2->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  MATCH_MP_TAC RADON_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `kf:real^2^2->bool`] THEN
  ASM_SIMP_TAC[CR_CONV_INTEGRAND_CONTINUOUS_R; COMPLEX_MUL_LZERO] THEN
  ASM_MESON_TAC[haar_measure]);;

let CRS_CONV_ADD_R = prove
 (`!(mr:(real^2^2)measure_space) (f0:real^2^2->complex)
    (f1:real^2^2->complex) (g0:real^2^2->complex) (g1:real^2^2->complex)
    (z:real^2^2).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mr /\
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     smooth_compact_gl2r g0 /\ smooth_compact_gl2r g1
     ==> cbd_real_gl2r_conv mr (\x. f0 x + f1 x) (\x. g0 x + g1 x) z =
         cbd_real_gl2r_conv mr f0 g0 z + cbd_real_gl2r_conv mr f0 g1 z +
         cbd_real_gl2r_conv mr f1 g0 z + cbd_real_gl2r_conv mr f1 g1 z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_gl2r_conv] THEN
  MAP_EVERY (fun (a,b) ->
    MP_TAC(ISPECL [`mr:(real^2^2)measure_space`; a; b; `z:real^2^2`]
      CRS_CONV_INTEGRABLE_R))
   [`f1:real^2^2->complex`,`g1:real^2^2->complex`;
    `f1:real^2^2->complex`,`g0:real^2^2->complex`;
    `f0:real^2^2->complex`,`g1:real^2^2->complex`;
    `f0:real^2^2->complex`,`g0:real^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `q00 = \y:real^2^2. (f0:real^2^2->complex) y *
                       (g0:real^2^2->complex)(matrix_inv y ** z)` THEN
  ABBREV_TAC
   `q01 = \y:real^2^2. (f0:real^2^2->complex) y *
                       (g1:real^2^2->complex)(matrix_inv y ** z)` THEN
  ABBREV_TAC
   `q10 = \y:real^2^2. (f1:real^2^2->complex) y *
                       (g0:real^2^2->complex)(matrix_inv y ** z)` THEN
  ABBREV_TAC
   `q11 = \y:real^2^2. (f1:real^2^2->complex) y *
                       (g1:real^2^2->complex)(matrix_inv y ** z)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\y:real^2^2. ((f0:real^2^2->complex) y + f1 y) *
                  ((g0:real^2^2->complex)(matrix_inv y ** z) +
                   (g1:real^2^2->complex)(matrix_inv y ** z))) =
    (\y. (q00:real^2^2->complex) y +
         ((q01:real^2^2->complex) y +
          ((q10:real^2^2->complex) y + (q11:real^2^2->complex) y)))`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q00"; "q01"; "q10"; "q11"] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mr:(real^2^2)measure_space`; `q10:real^2^2->complex`;
                 `q11:real^2^2->complex`] MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mr:(real^2^2)measure_space`; `q01:real^2^2->complex`;
                 `\y:real^2^2. (q10:real^2^2->complex) y +
                               (q11:real^2^2->complex) y`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mr:(real^2^2)measure_space`; `q00:real^2^2->complex`;
                 `\y:real^2^2. (q01:real^2^2->complex) y +
                               ((q10:real^2^2->complex) y +
                                (q11:real^2^2->complex) y)`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The summands kap * b_m ph on GL2(R) are smooth with compact support       *)
(* (first clause of CR_ARCH_BC_REAL_DATA).                                   *)
let CRS_BC_REAL_SMOOTH = prove
 (`!(kap:real) (m:num) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\
     cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2r (\y. Cx kap * cbd_real_bc m ph y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`kap:real`; `m:num`; `ph:complex^2^2->complex`]
    CR_ARCH_BC_REAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The convolution on GL2 of the infinite adeles of a field with one real    *)
(* place is additive in both factors, for functions that come from smooth    *)
(* compactly supported functions on GL2(R).                                  *)
let CRS_ARCH_CONV_SUM_REAL = prove
 (`!(k:A ring) (v:A->real) (f0:real^2^2->complex) (f1:real^2^2->complex)
    (g0:real^2^2->complex) (g1:real^2^2->complex)
    (fa0:((A->complex)->complex)^2^2->complex) fa1 ga0 ga1.
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     smooth_compact_gl2r g0 /\ smooth_compact_gl2r g1 /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa0 x = f0(ring_matrix_map
                 (\z. Re(z(infinite_place_embedding k v))) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa1 x = f1(ring_matrix_map
                 (\z. Re(z(infinite_place_embedding k v))) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> ga0 x = g0(ring_matrix_map
                 (\z. Re(z(infinite_place_embedding k v))) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> ga1 x = g1(ring_matrix_map
                 (\z. Re(z(infinite_place_embedding k v))) x))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> measure_integral (arch_haar_gl2 k)
                   (\y. (fa0 y + fa1 y) *
                        (ga0(ring_matrix_mul (infinite_adele_ring k)
                               (group_inv (general_linear_group
                                  (infinite_adele_ring k)) y) x) +
                         ga1(ring_matrix_mul (infinite_adele_ring k)
                               (group_inv (general_linear_group
                                  (infinite_adele_ring k)) y) x))) =
                 measure_integral (arch_haar_gl2 k)
                   (\y. fa0 y *
                        ga0(ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x)) +
                 measure_integral (arch_haar_gl2 k)
                   (\y. fa0 y *
                        ga1(ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x)) +
                 measure_integral (arch_haar_gl2 k)
                   (\y. fa1 y *
                        ga0(ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x)) +
                 measure_integral (arch_haar_gl2 k)
                   (\y. fa1 y *
                        ga1(ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_HAAR_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `\y:real^2^2. (f0:real^2^2->complex) y + f1 y`;
    `\y:real^2^2. (g0:real^2^2->complex) y + g1 y`;
    `\x:((A->complex)->complex)^2^2.
        (fa0:((A->complex)->complex)^2^2->complex) x + fa1 x`;
    `\x:((A->complex)->complex)^2^2.
        (ga0:((A->complex)->complex)^2^2->complex) x + ga1 x`]
   CR_ARCH_CONVOLUTION_REAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sum" o CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
  MAP_EVERY (fun (f,g,fa,ga) ->
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; f; g; fa; ga]
      CR_ARCH_CONVOLUTION_REAL))
   [`f1:real^2^2->complex`,`g1:real^2^2->complex`,
    `fa1:((A->complex)->complex)^2^2->complex`,
    `ga1:((A->complex)->complex)^2^2->complex`;
    `f1:real^2^2->complex`,`g0:real^2^2->complex`,
    `fa1:((A->complex)->complex)^2^2->complex`,
    `ga0:((A->complex)->complex)^2^2->complex`;
    `f0:real^2^2->complex`,`g1:real^2^2->complex`,
    `fa0:((A->complex)->complex)^2^2->complex`,
    `ga1:((A->complex)->complex)^2^2->complex`;
    `f0:real^2^2->complex`,`g0:real^2^2->complex`,
    `fa0:((A->complex)->complex)^2^2->complex`,
    `ga0:((A->complex)->complex)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CRS_CONV_ADD_R THEN ASM_REWRITE_TAC[]);;

(* The real partner of a convolution is the convolution of the real          *)
(* partners (both sides are 0 off GL2).                                      *)
let CR_ARCH_PARTNER_CONV = prove
 (`!(k:A ring) (l:B ring) h sg pa1 pa2.
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     extension_degree (k,l) h = 2 /\ real_infinite_places l = {} /\
     pa1 IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa1 /\
     pa2 IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa2
     ==> cbd_real_arch_partner (k,l) h sg (cbd_arch_convolution l pa1 pa2) =
         cbd_arch_convolution k (cbd_real_arch_partner (k,l) h sg pa1)
           (cbd_real_arch_partner (k,l) h sg pa2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CRS_PARTNER_DATA_TAC THEN
  SUBGOAL_THEN
   `is_arch_test_factor (l:B ring) pa1 /\ is_arch_test_factor l pa2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `w0:B->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "conv" (MP_TAC o SPECL
   [`pa1:((B->complex)->complex)^2^2->complex`;
    `pa2:((B->complex)->complex)^2^2->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  REWRITE_TAC[cbd_arch_convolution] THEN
  USE_THEN "partner" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  ASM_CASES_TAC
   `(x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[CR_ARCH_BC; COMPLEX_ADD_LID]] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "c3" (fun th ->
    MP_TAC(SPECL [`0`; `x:((A->complex)->complex)^2^2`] th) THEN
    MP_TAC(SPECL [`1`; `x:((A->complex)->complex)^2^2`] th)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CRS_LOCAL_DATA_TAC `pa1:((B->complex)->complex)^2^2->complex`
                     `ph1:complex^2^2->complex` THEN
  CRS_LOCAL_DATA_TAC `pa2:((B->complex)->complex)^2^2->complex`
                     `ph2:complex^2^2->complex` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v0:A->real`;
    `\y:real^2^2. Cx kap * cbd_real_bc 0 (ph1:complex^2^2->complex) y`;
    `\y:real^2^2. Cx kap * cbd_real_bc 1 (ph1:complex^2^2->complex) y`;
    `\y:real^2^2. Cx kap * cbd_real_bc 0 (ph2:complex^2^2->complex) y`;
    `\y:real^2^2. Cx kap * cbd_real_bc 1 (ph2:complex^2^2->complex) y`;
    `cbd_real_arch_bc (k:A ring) (l:B ring) v0 w0 kap 0 pa1`;
    `cbd_real_arch_bc (k:A ring) (l:B ring) v0 w0 kap 1 pa1`;
    `cbd_real_arch_bc (k:A ring) (l:B ring) v0 w0 kap 0 pa2`;
    `cbd_real_arch_bc (k:A ring) (l:B ring) v0 w0 kap 1 pa2`]
   CRS_ARCH_CONV_SUM_REAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CRS_BC_REAL_SMOOTH; ARITH_EQ; CR_ARCH_BC];
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "c4" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

(* ========================================================================= *)
(* Part V. The real partner and the flat: CR_ARCH_PARTNER_FLAT.              *)
(*                                                                           *)
(* V.1. The chart of the flat on GL2(R). For a matrix x of positive          *)
(* determinant, in the coordinates of real^4, the pair (inverse matrix,      *)
(* -- log det) in real^4 x real^1: its partial derivatives are polynomials   *)
(* in its values (the derivative of x^-1 in the direction e is -- x^-1 e     *)
(* x^-1, that of -- log det is minus the transposed inverse), so a smooth    *)
(* function of it is smooth (SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE).            *)
(* ========================================================================= *)

(* The derivative of the determinant.                                        *)
let CRS_FLAT_CHART_DET = prove
 (`!a:real^4.
     ((\x:real^4. lift(x$1 * x$4 - x$2 * x$3)) has_derivative
      (\v. lift(a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3))) (at a)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\y:real. y`; `&1`; `\y:real. y`; `&1`; `1`; `4`;
                 `a:real^4`] HAS_DERIVATIVE_LIFT_COMPONENT_MUL) THEN
  MP_TAC(ISPECL [`\y:real. y`; `&1`; `\y:real. y`; `&1`; `2`; `3`;
                 `a:real^4`] HAS_DERIVATIVE_LIFT_COMPONENT_MUL) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
  DISCH_THEN(fun th23 -> DISCH_THEN(fun th14 ->
    MP_TAC(MATCH_MP HAS_DERIVATIVE_SUB (CONJ th14 th23)))) THEN
  REWRITE_TAC[GSYM LIFT_SUB] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LIFT_EQ] THEN GEN_TAC THEN CONV_TAC REAL_RING);;

(* The derivative of an entry divided by the determinant.                    *)
let CRS_FLAT_CHART_QUOT = prove
 (`!(k:num) (a:real^4).
     ~(a$1 * a$4 - a$2 * a$3 = &0)
     ==> ((\x:real^4. lift(x$k * inv(x$1 * x$4 - x$2 * x$3))) has_derivative
          (\v. lift(v$k * inv(a$1 * a$4 - a$2 * a$3) -
                    a$k * inv((a$1 * a$4 - a$2 * a$3) pow 2) *
                    (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3))))
         (at a)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `a:real^4` CRS_FLAT_CHART_DET) THEN
  MP_TAC(ISPECL
   [`inv:real->real`; `--inv(((a:real^4)$1 * a$4 - a$2 * a$3) pow 2)`;
    `\x:real^4. x$1 * x$4 - x$2 * x$3`;
    `\v:real^4. lift((a:real^4)$4 * v$1 + a$1 * v$4 - a$3 * v$2 -
                     a$2 * v$3)`;
    `a:real^4`] HAS_DERIVATIVE_LIFT_COMPOSE_REAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_BASIC] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^4. x$k`; `\v:real^4. v$k`;
    `\x:real^4. lift(inv(x$1 * x$4 - x$2 * x$3))`;
    `\h:real^4. --inv(((a:real^4)$1 * a$4 - a$2 * a$3) pow 2) %
                lift(a$4 * h$1 + a$1 * h$4 - a$3 * h$2 - a$2 * h$3)`;
    `a:real^4`] HAS_DERIVATIVE_MUL_AT) THEN
  ASM_REWRITE_TAC[o_DEF; HAS_DERIVATIVE_LIFT_COMPONENT] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LIFT_EQ] THEN GEN_TAC THEN CONV_TAC REAL_RING);;

(* The derivative of minus the logarithm of the determinant.                 *)
let CRS_FLAT_CHART_LOG = prove
 (`!a:real^4.
     &0 < a$1 * a$4 - a$2 * a$3
     ==> ((\x:real^4. lift(--log(x$1 * x$4 - x$2 * x$3))) has_derivative
          (\v. lift(--(inv(a$1 * a$4 - a$2 * a$3) *
                       (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3)))))
         (at a)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `a:real^4` CRS_FLAT_CHART_DET) THEN
  MP_TAC(ISPECL
   [`log:real->real`; `inv((a:real^4)$1 * a$4 - a$2 * a$3)`;
    `\x:real^4. x$1 * x$4 - x$2 * x$3`;
    `\v:real^4. lift((a:real^4)$4 * v$1 + a$1 * v$4 - a$3 * v$2 -
                     a$2 * v$3)`;
    `a:real^4`] HAS_DERIVATIVE_LIFT_COMPOSE_REAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_DERIVATIVE_NEG) THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_NEG] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LIFT_EQ] THEN GEN_TAC THEN CONV_TAC REAL_RING);;

(* The chart and the coefficient maps of its derivative, as terms for the    *)
(* tactics below (the statements have them written out).                     *)
let crs_flat_chart_tm =
 `\x:real^4.
    pastecart
     (vector[x$4 * inv(x$1 * x$4 - x$2 * x$3);
             --(x$2 * inv(x$1 * x$4 - x$2 * x$3));
             --(x$3 * inv(x$1 * x$4 - x$2 * x$3));
             x$1 * inv(x$1 * x$4 - x$2 * x$3)]:real^4)
     (lift(--log(x$1 * x$4 - x$2 * x$3)))`;;

let crs_flat_cf_tm =
 `\(i:num) (z:real^(4,1)finite_sum).
    if i = 1 then
      pastecart
       (vector[--((fstcart z)$1 * (fstcart z)$1);
               --((fstcart z)$1 * (fstcart z)$2);
               --((fstcart z)$3 * (fstcart z)$1);
               --((fstcart z)$3 * (fstcart z)$2)]:real^4)
       (lift(--((fstcart z)$1)))
    else if i = 2 then
      pastecart
       (vector[--((fstcart z)$1 * (fstcart z)$3);
               --((fstcart z)$1 * (fstcart z)$4);
               --((fstcart z)$3 * (fstcart z)$3);
               --((fstcart z)$3 * (fstcart z)$4)]:real^4)
       (lift(--((fstcart z)$3)))
    else if i = 3 then
      pastecart
       (vector[--((fstcart z)$2 * (fstcart z)$1);
               --((fstcart z)$2 * (fstcart z)$2);
               --((fstcart z)$4 * (fstcart z)$1);
               --((fstcart z)$4 * (fstcart z)$2)]:real^4)
       (lift(--((fstcart z)$2)))
    else
      pastecart
       (vector[--((fstcart z)$2 * (fstcart z)$3);
               --((fstcart z)$2 * (fstcart z)$4);
               --((fstcart z)$4 * (fstcart z)$3);
               --((fstcart z)$4 * (fstcart z)$4)]:real^4)
       (lift(--((fstcart z)$4)))`;;

(* The chart is differentiable where the determinant is positive, and its    *)
(* partial derivatives are the coefficient maps at its values.               *)
let CRS_FLAT_CHART_DERIVATIVE = prove
 (`!a:real^4.
     &0 < a$1 * a$4 - a$2 * a$3
     ==> ?jf'. ((\x:real^4.
                   pastecart
                    (vector[x$4 * inv(x$1 * x$4 - x$2 * x$3);
                            --(x$2 * inv(x$1 * x$4 - x$2 * x$3));
                            --(x$3 * inv(x$1 * x$4 - x$2 * x$3));
                            x$1 * inv(x$1 * x$4 - x$2 * x$3)]:real^4)
                    (lift(--log(x$1 * x$4 - x$2 * x$3))))
                has_derivative jf') (at a) /\
               !i. 1 <= i /\ i <= dimindex(:4)
                   ==> jf'(basis i) =
                     (\(i:num) (z:real^(4,1)finite_sum).
                         if i = 1 then
                           pastecart
                            (vector[--((fstcart z)$1 * (fstcart z)$1);
                                    --((fstcart z)$1 * (fstcart z)$2);
                                    --((fstcart z)$3 * (fstcart z)$1);
                                    --((fstcart z)$3 * (fstcart z)$2)]:real^4)
                            (lift(--((fstcart z)$1)))
                         else if i = 2 then
                           pastecart
                            (vector[--((fstcart z)$1 * (fstcart z)$3);
                                    --((fstcart z)$1 * (fstcart z)$4);
                                    --((fstcart z)$3 * (fstcart z)$3);
                                    --((fstcart z)$3 * (fstcart z)$4)]:real^4)
                            (lift(--((fstcart z)$3)))
                         else if i = 3 then
                           pastecart
                            (vector[--((fstcart z)$2 * (fstcart z)$1);
                                    --((fstcart z)$2 * (fstcart z)$2);
                                    --((fstcart z)$4 * (fstcart z)$1);
                                    --((fstcart z)$4 * (fstcart z)$2)]:real^4)
                            (lift(--((fstcart z)$2)))
                         else
                           pastecart
                            (vector[--((fstcart z)$2 * (fstcart z)$3);
                                    --((fstcart z)$2 * (fstcart z)$4);
                                    --((fstcart z)$4 * (fstcart z)$3);
                                    --((fstcart z)$4 * (fstcart z)$4)]:real^4)
                            (lift(--((fstcart z)$4))))
                       i
                       ((\x:real^4.
                           pastecart
                            (vector[x$4 * inv(x$1 * x$4 - x$2 * x$3);
                                    --(x$2 * inv(x$1 * x$4 - x$2 * x$3));
                                    --(x$3 * inv(x$1 * x$4 - x$2 * x$3));
                                    x$1 * inv(x$1 * x$4 - x$2 * x$3)]:real^4)
                            (lift(--log(x$1 * x$4 - x$2 * x$3))))
                        a)`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `\v:real^4.
       pastecart
        (vector[v$4 * inv((a:real^4)$1 * a$4 - a$2 * a$3) -
                a$4 * inv((a$1 * a$4 - a$2 * a$3) pow 2) *
                (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3);
                --(v$2 * inv(a$1 * a$4 - a$2 * a$3) -
                   a$2 * inv((a$1 * a$4 - a$2 * a$3) pow 2) *
                   (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3));
                --(v$3 * inv(a$1 * a$4 - a$2 * a$3) -
                   a$3 * inv((a$1 * a$4 - a$2 * a$3) pow 2) *
                   (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3));
                v$1 * inv(a$1 * a$4 - a$2 * a$3) -
                a$1 * inv((a$1 * a$4 - a$2 * a$3) pow 2) *
                (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3)]:real^4)
        (lift(--(inv(a$1 * a$4 - a$2 * a$3) *
                 (a$4 * v$1 + a$1 * v$4 - a$3 * v$2 - a$2 * v$3))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[HAS_DERIVATIVE_PASTECART_EQ] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_NEG] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC HAS_DERIVATIVE_NEG) THEN
      MATCH_MP_TAC CRS_FLAT_CHART_QUOT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC CRS_FLAT_CHART_LOG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4] THEN
  REWRITE_TAC[ARITH_EQ; FSTCART_PASTECART; VECTOR_4; PASTECART_INJ;
              LIFT_EQ] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; BASIS_COMPONENT;
           ARITH] THEN
  REWRITE_TAC[REAL_INV_POW] THEN
  SUBGOAL_THEN
   `((a:real^4)$1 * a$4 - a$2 * a$3) * inv(a$1 * a$4 - a$2 * a$3) = &1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`inv((a:real^4)$1 * a$4 - a$2 * a$3)`,`t:real`) THEN
  GEN_TAC THEN CONV_TAC REAL_RING);;

(* The coefficient maps are smooth.                                          *)
let CRS_FLAT_CF_SMOOTH = prove
 (`!i. 1 <= i /\ i <= dimindex(:4)
       ==> smooth_on (:real^(4,1)finite_sum)
            ((\(i:num) (z:real^(4,1)finite_sum).
                if i = 1 then
                  pastecart
                   (vector[--((fstcart z)$1 * (fstcart z)$1);
                           --((fstcart z)$1 * (fstcart z)$2);
                           --((fstcart z)$3 * (fstcart z)$1);
                           --((fstcart z)$3 * (fstcart z)$2)]:real^4)
                   (lift(--((fstcart z)$1)))
                else if i = 2 then
                  pastecart
                   (vector[--((fstcart z)$1 * (fstcart z)$3);
                           --((fstcart z)$1 * (fstcart z)$4);
                           --((fstcart z)$3 * (fstcart z)$3);
                           --((fstcart z)$3 * (fstcart z)$4)]:real^4)
                   (lift(--((fstcart z)$3)))
                else if i = 3 then
                  pastecart
                   (vector[--((fstcart z)$2 * (fstcart z)$1);
                           --((fstcart z)$2 * (fstcart z)$2);
                           --((fstcart z)$4 * (fstcart z)$1);
                           --((fstcart z)$4 * (fstcart z)$2)]:real^4)
                   (lift(--((fstcart z)$2)))
                else
                  pastecart
                   (vector[--((fstcart z)$2 * (fstcart z)$3);
                           --((fstcart z)$2 * (fstcart z)$4);
                           --((fstcart z)$4 * (fstcart z)$3);
                           --((fstcart z)$4 * (fstcart z)$4)]:real^4)
                   (lift(--((fstcart z)$4))))
             i)`,
  REWRITE_TAC[DIMINDEX_4; FORALL_4; ARITH_EQ] THEN
  MAP_EVERY (fun n -> ASSUME_TAC(ISPEC n
    (INST_TYPE [`:4`,`:M`; `:1`,`:N`]
       SMOOTH_ON_LIFT_FSTCART_COMPONENT_UNIV)))
   [`1`; `2`; `3`; `4`] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_ON_PASTECART_UNIV THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC SMOOTH_ON_VECTOR_4_UNIV THEN REPEAT CONJ_TAC;
     ALL_TAC]) THEN
  SMOOTH_ON_LIFT_UNIV_TAC);;

(* ------------------------------------------------------------------------- *)
(* V.2. The flat of a function on GL2(R): x |-> cnj(f(x^-1)) * |det x|^(-md) *)
(* (0 at the singular matrices). For a smooth compactly supported f that     *)
(* vanishes on det <= 0 it is smooth with compact support again.             *)
(* ------------------------------------------------------------------------- *)

(* The outer function of the chart: smooth on the whole space.               *)
let CRS_FLAT_H_SMOOTH = prove
 (`!(md:real) (gf:real^4->complex).
     smooth_on (:real^4) gf
     ==> smooth_on (:real^(4,1)finite_sum)
           (\z. Cx(exp(md * drop(sndcart z))) * cnj(gf(fstcart z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(4,1)finite_sum.
        Cx(exp(md * drop(sndcart z))) *
        cnj((gf:real^4->complex)(fstcart z))) =
    (\z. drop(lift(exp(md * drop(sndcart z)))) %
         (\z. cnj(gf(vec 0 + fstcart z))) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL; VECTOR_ADD_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_LIFT_EXP_UNIV THEN
    MATCH_MP_TAC SMOOTH_ON_LIFT_MUL_UNIV THEN
    REWRITE_TAC[SMOOTH_ON_LIFT_CONST_UNIV; LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART];
    MP_TAC(BETA_RULE(ISPECL
     [`\z:real^(4,1)finite_sum. (gf:real^4->complex)(vec 0 + fstcart z)`;
      `cnj`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LINEAR_CNJ] THEN
    MATCH_MP_TAC SMOOTH_ON_COMPOSE_AFFINE_UNIV THEN
    ASM_REWRITE_TAC[LINEAR_FSTCART]]);;

(* The flat in the coordinates of real^4, where the determinant is positive. *)
let CRS_FLAT_COORDS = prove
 (`!(md:real) (f:real^2^2->complex) (x:real^4).
     &0 < x$1 * x$4 - x$2 * x$3
     ==> (if det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0
          then Cx(&0)
          else cnj(f(matrix_inv(ring_mat2 (x$1) (x$2) (x$3) (x$4)))) *
               Cx(abs(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2)) rpow
                  (--md))) =
         Cx(exp(md * --log(x$1 * x$4 - x$2 * x$3))) *
         cnj(f(ring_mat2 (x$4 * inv(x$1 * x$4 - x$2 * x$3))
                         (--(x$2 * inv(x$1 * x$4 - x$2 * x$3)))
                         (--(x$3 * inv(x$1 * x$4 - x$2 * x$3)))
                         (x$1 * inv(x$1 * x$4 - x$2 * x$3))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; MATRIX_INV_RING_MAT2;
               REAL_ARITH `&0 < d ==> abs d = d`] THEN
  ASM_REWRITE_TAC[rpow] THEN
  SUBGOAL_THEN
   `--md * log((x:real^4)$1 * x$4 - x$2 * x$3) =
    md * --log(x$1 * x$4 - x$2 * x$3)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

(* The flat is smooth where the determinant is positive: it is the outer     *)
(* function at the chart.                                                    *)
let CRS_FLAT_SMOOTH_POS = prove
 (`!(md:real) (f:real^2^2->complex).
     smooth_compact_gl2r f
     ==> smooth_on {x:real^4 | &0 < x$1 * x$4 - x$2 * x$3}
           (\x. if det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0
                then Cx(&0)
                else cnj(f(matrix_inv(ring_mat2 (x$1) (x$2) (x$3) (x$4)))) *
                     Cx(abs(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2))
                        rpow (--md)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  ABBREV_TAC
   `gf = \u:real^4. (f:real^2^2->complex)
                      (ring_mat2 (u$1) (u$2) (u$3) (u$4))` THEN
  let htm =
   `\z:real^(4,1)finite_sum.
       Cx(exp(md * drop(sndcart z))) *
       cnj((gf:real^4->complex)(fstcart z))` in
  let ftm = mk_abs(`a:real^4`,
              mk_comb(htm,mk_comb(crs_flat_chart_tm,`a:real^4`))) in
  MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN EXISTS_TAC ftm THEN
  CONJ_TAC THENL [ACCEPT_TAC CR_ABEL_OPEN_DET_POS; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^4` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CRS_FLAT_COORDS] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    EXPAND_TAC "gf" THEN REWRITE_TAC[VECTOR_4];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{x:real^4 | &0 < x$1 * x$4 - x$2 * x$3}`; crs_flat_chart_tm;
    crs_flat_cf_tm; htm] SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC CR_ABEL_OPEN_DET_POS;
    X_GEN_TAC `a:real^4` THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[IN_ELIM_THM])) THEN
    MATCH_ACCEPT_TAC CRS_FLAT_CHART_DERIVATIVE;
    MATCH_ACCEPT_TAC CRS_FLAT_CF_SMOOTH;
    MATCH_MP_TAC CRS_FLAT_H_SMOOTH THEN ASM_REWRITE_TAC[]]);;

(* The inverse matrix in the coordinates of real^4, as a term for the        *)
(* tactics below; its determinant is the inverse of the determinant, and it  *)
(* is an involution.                                                         *)
let crs_flat_inv_tm =
 `\u:real^4. vector[u$4 * inv(u$1 * u$4 - u$2 * u$3);
                   --(u$2 * inv(u$1 * u$4 - u$2 * u$3));
                   --(u$3 * inv(u$1 * u$4 - u$2 * u$3));
                   u$1 * inv(u$1 * u$4 - u$2 * u$3)]:real^4`;;

let CRS_FLAT_INVERSE_DET = prove
 (`!u:real^4.
     ~(u$1 * u$4 - u$2 * u$3 = &0)
     ==> (u$4 * inv(u$1 * u$4 - u$2 * u$3)) *
         (u$1 * inv(u$1 * u$4 - u$2 * u$3)) -
         --(u$2 * inv(u$1 * u$4 - u$2 * u$3)) *
         --(u$3 * inv(u$1 * u$4 - u$2 * u$3)) =
         inv(u$1 * u$4 - u$2 * u$3)`,
  GEN_TAC THEN CONV_TAC REAL_FIELD);;

let CRS_FLAT_INVERSE_INVOLUTION = prove
 (`!x:real^4.
     ~(x$1 * x$4 - x$2 * x$3 = &0)
     ==> (\u:real^4. vector[u$4 * inv(u$1 * u$4 - u$2 * u$3);
                            --(u$2 * inv(u$1 * u$4 - u$2 * u$3));
                            --(u$3 * inv(u$1 * u$4 - u$2 * u$3));
                            u$1 * inv(u$1 * u$4 - u$2 * u$3)]:real^4)
         ((\u:real^4. vector[u$4 * inv(u$1 * u$4 - u$2 * u$3);
                             --(u$2 * inv(u$1 * u$4 - u$2 * u$3));
                             --(u$3 * inv(u$1 * u$4 - u$2 * u$3));
                             u$1 * inv(u$1 * u$4 - u$2 * u$3)]:real^4)
          x) = x`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VECTOR_4] THEN
  ASM_SIMP_TAC[CRS_FLAT_INVERSE_DET; REAL_INV_INV] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* The flat in coordinates vanishes off a compact subset of det > 0: the     *)
(* image under the inverse of the part of the support of f in det >= 0.      *)
let CRS_FLAT_SUPPORT = prove
 (`!(md:real) (f:real^2^2->complex).
     smooth_compact_gl2r f /\ (!x:real^2^2. det x <= &0 ==> f x = Cx(&0))
     ==> ?k. compact k /\
             k SUBSET {x:real^4 | &0 < x$1 * x$4 - x$2 * x$3} /\
             !x:real^4.
               ~(x IN k)
               ==> (if det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0
                 then Cx(&0)
                 else cnj(f(matrix_inv(ring_mat2 (x$1) (x$2) (x$3) (x$4)))) *
                      Cx(abs(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2))
                         rpow (--md))) =
                   Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [smooth_compact_gl2r]) THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:real^4->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "inside") (LABEL_TAC "outside")))) THEN
  ABBREV_TAC
   `k1 = (kf:real^4->bool) INTER {u:real^4 | &0 <= u$1 * u$4 - u$2 * u$3}` THEN
  SUBGOAL_THEN `compact(k1:real^4->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k1" THEN MATCH_MP_TAC COMPACT_INTER_CLOSED THEN
    ASM_REWRITE_TAC[CR_ABEL_CLOSED_DET_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:real^4. u IN k1 ==> &0 < u$1 * u$4 - u$2 * u$3`
  (LABEL_TAC "pos") THENL
   [EXPAND_TAC "k1" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `u:real^4` THEN STRIP_TAC THEN
    REMOVE_THEN "inside" (MP_TAC o SPEC `u:real^4`) THEN
    ASM_REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC (mk_comb(mk_icomb(`IMAGE:(A->B)->(A->bool)->B->bool`,
                               crs_flat_inv_tm),`k1:real^4->bool`)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `u:real^4` THEN DISCH_TAC THEN
    MP_TAC(SPEC `u:real^4` CRS_FLAT_CHART_DERIVATIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `jf':real^4->real^(4,1)finite_sum`
      (ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN
     (mk_eq(crs_flat_inv_tm,
            mk_icomb(mk_icomb(`(o):(B->C)->(A->B)->A->C`,
              `fstcart:real^(4,1)finite_sum->real^4`),crs_flat_chart_tm)))
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART] THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `jf':real^4->real^(4,1)finite_sum` THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_4] THEN
    X_GEN_TAC `u:real^4` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (u:real^4)$1 * u$4 - u$2 * u$3` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CRS_FLAT_INVERSE_DET; REAL_LT_IMP_NZ; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^4` THEN DISCH_TAC THEN
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MATRIX_INV_RING_MAT2] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0] THEN DISJ1_TAC THEN
  ASM_CASES_TAC `&0 < (x:real^4)$1 * x$4 - x$2 * x$3` THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "det"))
          (concl th))) THEN
    REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[CRS_FLAT_INVERSE_DET] THEN
    REWRITE_TAC[REAL_ARITH `x <= &0 <=> ~(&0 < x)`; REAL_LT_INV_EQ] THEN
    ASM_REWRITE_TAC[]] THEN
  let wx = `vector[(x:real^4)$4 * inv(x$1 * x$4 - x$2 * x$3);
               --(x$2 * inv(x$1 * x$4 - x$2 * x$3));
               --(x$3 * inv(x$1 * x$4 - x$2 * x$3));
               x$1 * inv(x$1 * x$4 - x$2 * x$3)]:real^4` in
  SUBGOAL_THEN (mk_neg(mk_comb(mk_icomb(`(IN):A->(A->bool)->bool`,wx),
                               `kf:real^4->bool`)))
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
          (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC wx THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(SPEC `x:real^4` CRS_FLAT_INVERSE_INVOLUTION) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "k1" THEN
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_4] THEN
      ASM_SIMP_TAC[CRS_FLAT_INVERSE_DET; REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REMOVE_THEN "outside" (MP_TAC o SPEC wx) THEN
  ASM_REWRITE_TAC[VECTOR_4]);;

(* The flat of a smooth compactly supported function on GL2(R) that          *)
(* vanishes where the determinant is not positive is smooth with compact     *)
(* support.                                                                  *)
let CRS_FLAT_SMOOTH_COMPACT_R = prove
 (`!(md:real) (f:real^2^2->complex).
     smooth_compact_gl2r f /\ (!x:real^2^2. det x <= &0 ==> f x = Cx(&0))
     ==> smooth_compact_gl2r
           (\x. if det x = &0 then Cx(&0)
                else cnj(f(matrix_inv x)) * Cx(abs(det x) rpow (--md)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`md:real`; `f:real^2^2->complex`] CRS_FLAT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kp:real^4->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`md:real`; `f:real^2^2->complex`] CRS_FLAT_SMOOTH_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[smooth_compact_gl2r] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`{x:real^4 | &0 < x$1 * x$4 - x$2 * x$3}`; `kp:real^4->bool`] THEN
    ASM_REWRITE_TAC[CR_ABEL_OPEN_DET_POS; COMPLEX_VEC_0];
    EXISTS_TAC `kp:real^4->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^4` THEN DISCH_TAC THEN
    REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    UNDISCH_TAC
     `(kp:real^4->bool) SUBSET
      {x:real^4 | &0 < x$1 * x$4 - x$2 * x$3}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* V.3. The flat on GL2(R) keeps the bi-weight, and its split transform at   *)
(* (a1,a2) is (a1 a2)^(1 - md) times the conjugate of the split transform at *)
(* the inverses.                                                             *)
(* ------------------------------------------------------------------------- *)

let CRS_DET_ROT = prove
 (`!t. det(ring_mat2 (cos t) (sin t) (--(sin t)) (cos t):real^2^2) = &1`,
  GEN_TAC THEN REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let CRS_FLAT_WEIGHT_R = prove
 (`!(md:real) (m:num) (f:real^2^2->complex).
     so2_bi_weight m f
     ==> so2_bi_weight m
           (\x. if det x = &0 then Cx(&0)
                else cnj(f(matrix_inv x)) * Cx(abs(det x) rpow (--md)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[so2_bi_weight] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `x:real^2^2`] THEN
  SUBGOAL_THEN
   `det(ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** (x:real^2^2) **
        ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) = det x`
  SUBST1_TAC THENL
   [REWRITE_TAC[DET_MUL; CRS_DET_ROT; REAL_MUL_LID; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC `det(x:real^2^2) = &0` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
               (x:real^2^2) **
               ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
    ring_mat2 (cos(--t)) (sin(--t)) (--(sin(--t))) (cos(--t)) **
    matrix_inv x **
    ring_mat2 (cos(--s)) (sin(--s)) (--(sin(--s))) (cos(--s))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `invertible(x:real^2^2)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INVERTIBLE_DET_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATRIX_INV_MUL; CR_CONV_ROT; INVERTIBLE_MATRIX_MUL] THEN
    REWRITE_TAC[MATRIX_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CEXP; CNJ_II; CNJ_CX; GSYM COMPLEX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

(* The flat on the upper triangular matrices with positive diagonal.         *)
let CRS_FLAT_SLICE_R = prove
 (`!(md:real) (f:real^2^2->complex) (a1:real) (a2:real) (u:real).
     &0 < a1 /\ &0 < a2
     ==> (if det(ring_mat2 a1 u (&0) a2:real^2^2) = &0 then Cx(&0)
          else cnj(f(matrix_inv(ring_mat2 a1 u (&0) a2))) *
               Cx(abs(det(ring_mat2 a1 u (&0) a2:real^2^2)) rpow (--md))) =
         Cx((a1 * a2) rpow (--md)) *
         cnj(f(ring_mat2 (inv a1) (--inv(a1 * a2) * u) (&0) (inv a2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&0 < a1 * a2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_ARITH `&0 < d ==> abs d = d`] THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 a1 u (&0) a2:real^2^2) =
    ring_mat2 (inv a1) (--inv(a1 * a2) * u) (&0) (inv a2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    REWRITE_TAC[RING_MAT2_MUL_REAL; CR_CONV_MAT_1; RING_MAT2_EQ] THEN
    UNDISCH_TAC `&0 < a1` THEN UNDISCH_TAC `&0 < a2` THEN
    CONV_TAC REAL_FIELD;
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* The split transform of the flat.                                          *)
let CRS_FLAT_SPLIT_R = prove
 (`!(md:real) (m:num) (f:real^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < a1 /\ &0 < a2
     ==> split_transform
           (\x. if det x = &0 then Cx(&0)
                else cnj(f(matrix_inv x)) * Cx(abs(det x) rpow (--md)))
           a1 a2 =
         Cx((a1 * a2) rpow (&1 - md)) *
         cnj(split_transform f (inv a1) (inv a2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`md:real`; `m:num`; `f:real^2^2->complex`]
    CRS_FLAT_WEIGHT_R) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SO2_BI_WEIGHT_CONJ_INVARIANT) THEN
  SUBGOAL_THEN `so2_conj_invariant (f:real^2^2->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN EXISTS_TAC `m:num` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a1 * a2 /\ &0 < inv a1 /\ &0 < inv a2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT; REAL_LT_IMP_NZ;
               REAL_LT_MUL] THEN
  ASM_SIMP_TAC[CRS_FLAT_SLICE_R] THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `inv a1:real`; `inv a2:real`]
    CR_ABEL_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
  ABBREV_TAC
   `tot = integral (:real^1)
            (\u:real^1. (f:real^2^2->complex)
                          (ring_mat2 (inv a1) (drop u) (&0) (inv a2)))` THEN
  DISCH_THEN(MP_TAC o ISPEC `cnj` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[LINEAR_CNJ] THEN
  DISCH_THEN(MP_TAC o SPECL [`--inv(a1 * a2)`; `vec 0:real^1`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY_UNIV)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_NEG_EQ_0; REAL_INV_EQ_0] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx((a1 * a2) rpow (--md))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[o_THM; DIMINDEX_1; REAL_POW_1; VECTOR_ADD_RID; DROP_CMUL] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `inv(abs(--inv(a1 * a2))) = a1 * a2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_INV; REAL_INV_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < d ==> abs d = d`];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[rpow] THEN
  REWRITE_TAC[REAL_ARITH `(&1 - md) * l = --md * l + l`; REAL_EXP_ADD] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* V.4. The flat on GL2(C): c |-> cnj(ph(c^-1)) |det c|^(-2 md). It keeps    *)
(* the bi-invariance under U(2), and its twisted split transform at (a1,a2)  *)
(* is (a1 a2)^(1 - md) times the conjugate of the twisted split transform at *)
(* the inverses.                                                             *)
(* ------------------------------------------------------------------------- *)

let CRS_RPOW_SHIFT = prove
 (`!(d:real) (md:real). &0 < d ==> d rpow (--md) * d = d rpow (&1 - md)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rpow] THEN
  REWRITE_TAC[REAL_ARITH `(&1 - md) * l = --md * l + l`; REAL_EXP_ADD] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

let CRS_ROW_ISOMETRY_DET_NZ = prove
 (`!k:complex^2^2.
     complex_row_isometry k ==> ~(ring_matrix_det complex_ring k = Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[complex_row_isometry] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN REAL_ARITH_TAC);;

(* The inverse of a product of three invertible complex matrices.            *)
let CRS_GL2C_INV_MUL3 = prove
 (`!(k1:complex^2^2) (x:complex^2^2) (k2:complex^2^2).
     ~(ring_matrix_det complex_ring k1 = Cx(&0)) /\
     ~(ring_matrix_det complex_ring x = Cx(&0)) /\
     ~(ring_matrix_det complex_ring k2 = Cx(&0))
     ==> ring_matrix_inv complex_ring
           (ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring k1 x) k2) =
         ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring k2)
                                         (ring_matrix_inv complex_ring x))
           (ring_matrix_inv complex_ring k1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CR_CONV_GL2C_IN_CARRIER] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC]);;

(* The flat of a function that is bi-invariant under U(2) is bi-invariant.   *)
let CRS_FLAT_U2_C = prove
 (`!(md:real) (ph:complex^2^2->complex).
     cbd_real_u2_bi_invariant ph
     ==> cbd_real_u2_bi_invariant
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(ph(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant] THEN
  DISCH_THEN(LABEL_TAC "inv") THEN
  MAP_EVERY X_GEN_TAC
   [`k1:complex^2^2`; `k2:complex^2^2`; `x:complex^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(ring_matrix_det complex_ring
          (ring_matrix_mul complex_ring
             (ring_matrix_mul complex_ring (k1:complex^2^2) x)
             (k2:complex^2^2))) =
    norm(ring_matrix_det complex_ring (x:complex^2^2))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_NORM_DET_U2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring
      (ring_matrix_mul complex_ring
         (ring_matrix_mul complex_ring (k1:complex^2^2) x)
         (k2:complex^2^2)) = Cx(&0) <=>
    ring_matrix_det complex_ring (x:complex^2^2) = Cx(&0)`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_matrix_det complex_ring (x:complex^2^2) = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`k1:complex^2^2`; `x:complex^2^2`; `k2:complex^2^2`]
    CRS_GL2C_INV_MUL3) THEN
  ASM_SIMP_TAC[CRS_ROW_ISOMETRY_DET_NZ] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "inv" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_INV]);;

(* The flat on the upper triangular matrices with positive diagonal.         *)
let CRS_FLAT_SLICE_C = prove
 (`!(md:real) (ph:complex^2^2->complex) (d1:real) (d2:real) (v:complex).
     &0 < d1 /\ &0 < d2
     ==> (if ring_matrix_det complex_ring
               (ring_mat2 (Cx d1) v (Cx(&0)) (Cx d2)) = Cx(&0)
          then Cx(&0)
          else cnj(ph(ring_matrix_inv complex_ring
                        (ring_mat2 (Cx d1) v (Cx(&0)) (Cx d2)))) *
               Cx((norm(ring_matrix_det complex_ring
                          (ring_mat2 (Cx d1) v (Cx(&0)) (Cx d2))) pow 2)
                  rpow (--md))) =
         Cx(((d1 * d2) pow 2) rpow (--md)) *
         cnj(ph(ring_mat2 (Cx(inv d1)) (Cx(--inv(d1 * d2)) * v) (Cx(&0))
                          (Cx(inv d2))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < d1 * d2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
              COMPLEX_SUB_RZERO; GSYM CX_MUL; CX_INJ; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_ARITH `&0 < d ==> abs d = d`] THEN
  SUBGOAL_THEN
   `ring_matrix_inv complex_ring (ring_mat2 (Cx d1) v (Cx(&0)) (Cx d2)) =
    ring_mat2 (Cx(inv d1)) (Cx(--inv(d1 * d2)) * v) (Cx(&0)) (Cx(inv d2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_INV_MAT2; RING_MAT2_EQ; CX_INV; CX_MUL;
                CX_NEG] THEN
    SUBGOAL_THEN `~(Cx d1 = Cx(&0)) /\ ~(Cx d2 = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    SPEC_TAC(`Cx d2`,`q:complex`) THEN SPEC_TAC(`Cx d1`,`p:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* The twisted split transform of the flat.                                  *)
let CRS_FLAT_TWISTED_SPLIT_C = prove
 (`!(md:real) (ph:complex^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     &0 < a1 /\ &0 < a2
     ==> twisted_split_transform
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(ph(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md)))
           a1 a2 =
         Cx((a1 * a2) rpow (&1 - md)) *
         cnj(twisted_split_transform ph (inv a1) (inv a2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`md:real`; `ph:complex^2^2->complex`] CRS_FLAT_U2_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < sqrt a1 /\ &0 < sqrt a2 /\ &0 < inv a1 /\ &0 < inv a2 /\
    &0 < a1 * a2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_INV_EQ; REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt a1 * sqrt a2) pow 2 = a1 * a2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_CONV_TWISTED_SPLIT_U2] THEN
  ASM_SIMP_TAC[CRS_FLAT_SLICE_C] THEN ASM_REWRITE_TAC[SQRT_INV] THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `inv(sqrt a1)`; `inv(sqrt a2)`]
    CR_CONV_TWISTED_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
  ABBREV_TAC
   `tot = integral (:complex)
            (\v:complex. (ph:complex^2^2->complex)
               (ring_mat2 (Cx(inv(sqrt a1))) v (Cx(&0))
                          (Cx(inv(sqrt a2)))))` THEN
  DISCH_THEN(MP_TAC o ISPEC `cnj` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[LINEAR_CNJ] THEN
  DISCH_THEN(MP_TAC o SPECL [`--inv(sqrt a1 * sqrt a2)`; `vec 0:complex`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY_UNIV)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_NEG_EQ_0; REAL_INV_EQ_0; REAL_ENTIRE] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx((a1 * a2) rpow (--md))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[o_THM; DIMINDEX_2; VECTOR_ADD_RID; COMPLEX_CMUL] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `inv(abs(--inv(sqrt a1 * sqrt a2)) pow 2) = a1 * a2`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW2_ABS; REAL_POW_NEG; ARITH_EVEN; REAL_POW_INV;
                    REAL_INV_INV];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CRS_RPOW_SHIFT THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* V.5. The base change transfer commutes with the flats: by the uniqueness  *)
(* in the class (CR_BC_UNIQUE).                                              *)
(* ------------------------------------------------------------------------- *)

let CRS_BC_FLAT = prove
 (`!(md:real) (m:num) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c
       (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
            else cnj(ph(ring_matrix_inv complex_ring c)) *
                 Cx((norm(ring_matrix_det complex_ring c) pow 2)
                    rpow (--md)))
     ==> cbd_real_bc m
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(ph(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md))) =
         (\x. if det x = &0 then Cx(&0)
              else cnj(cbd_real_bc m ph (matrix_inv x)) *
                   Cx(abs(det x) rpow (--md)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN STRIP_TAC THEN
  MATCH_MP_TAC CR_BC_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CRS_FLAT_SMOOTH_COMPACT_R THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC CRS_FLAT_WEIGHT_R THEN ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `x:real^2^2` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0] THEN DISJ1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[DET_MATRIX_INV; REAL_ARITH `x <= &0 <=> ~(&0 < x)`;
                REAL_LT_INV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`md:real`; `m:num`; `cbd_real_bc m ph`; `a1:real`;
                  `a2:real`] CRS_FLAT_SPLIT_R) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`md:real`; `ph:complex^2^2->complex`; `a1:real`;
                  `a2:real`] CRS_FLAT_TWISTED_SPLIT_C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`inv a1:real`; `inv a2:real`]) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_DIV; CNJ_CX] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* V.6. The flats on GL2 of the infinite adeles: the norm of the determinant *)
(* at the one complex place of l and at the one real place of k, and the     *)
(* inclusion of GL2(C) at the complex place.                                 *)
(* ------------------------------------------------------------------------- *)

(* At the complex place: the product over the two embeddings is the square   *)
(* of the absolute value of the determinant.                                 *)
let CRS_NORM_DET_COMPLEX = prove
 (`!(l:B ring) (w:B->real) (c:complex^2^2).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> product (complex_embeddings l)
           (\em. norm(((arch_inf_gl_incl_at l w c)$1$1) em *
                     ((arch_inf_gl_incl_at l w c)$2$2) em -
                     ((arch_inf_gl_incl_at l w c)$1$2) em *
                     ((arch_inf_gl_incl_at l w c)$2$1) em)) =
         norm(ring_matrix_det complex_ring c) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CR_ARCH_INF_GL_INCL_AT_COMPLEX th]) THEN
  SPEC_TAC(`c:complex^2^2`,`cm:complex^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[PRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RESTRICTION] THEN
  REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ; REAL_MUL_RID;
              REAL_POW_2]);;

(* At the real place: the absolute value of the determinant.                 *)
let CRS_NORM_DET_REAL = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\
     ring_matrix (infinite_adele_ring k) x
     ==> product (complex_embeddings k)
           (\em. norm((x$1$1) em * (x$2$2) em - (x$1$2) em * (x$2$1) em)) =
         abs(det(ring_matrix_map
                  (\z. Re(z(infinite_place_embedding k v))) x:real^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_EMBEDDINGS_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_COMPONENT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[PRODUCT_SING] THEN
  ABBREV_TAC `g0 = infinite_place_embedding (k:A ring) v` THEN
  SUBGOAL_THEN
   `!i j. Cx(Re(((x:((A->complex)->complex)^2^2)$i$j) (g0:A->complex))) =
          (x$i$j) g0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL] THEN
    MATCH_MP_TAC INFINITE_ADELE_REAL_AT_REAL_EMBEDDING THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND; DET_2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_CX; CX_SUB; CX_MUL] THEN ASM_REWRITE_TAC[]);;

(* The inclusion of GL2(C) at the complex place: membership, inverses and    *)
(* the two norms of the determinant.                                         *)
let CRS_INCL_COMPLEX_FACTS = prove
 (`!(l:B ring) (w:B->real) (c:complex^2^2).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {} /\
     ~(ring_matrix_det complex_ring c = Cx(&0))
     ==> arch_inf_gl_incl_at l w c IN
         group_carrier(general_linear_group(infinite_adele_ring l)) /\
         ~(ring_matrix_det complex_ring (ring_matrix_inv complex_ring c) =
           Cx(&0)) /\
         group_inv (general_linear_group(infinite_adele_ring l))
                   (arch_inf_gl_incl_at l w c) =
         arch_inf_gl_incl_at l w (ring_matrix_inv complex_ring c) /\
         infinite_idele_norm l
           (ring_matrix_det (infinite_adele_ring l)
              (arch_inf_gl_incl_at l w c)) =
         norm(ring_matrix_det complex_ring c) pow 2 /\
         idele_norm l
           (ring_matrix_det (adele_ring l)
              (arch_gl_embedding l (arch_inf_gl_incl_at l w c))) =
         norm(ring_matrix_det complex_ring c) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_matrix_det complex_ring
        (ring_matrix_inv complex_ring (c:complex^2^2)) = Cx(&0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(ring_matrix_det complex_ring (c:complex^2^2) = Cx(&0))` THEN
    REWRITE_TAC
     [GSYM CR_CONV_GL2C_IN_CARRIER;
      GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    REWRITE_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2")) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_isomorphisms] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(LABEL_TAC "hinv" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REMOVE_THEN "f2" (MP_TAC o SPEC `c:complex^2^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (l:B ring)) (arch_inf_gl_incl_at l w c)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_DET_ARCH_GL_EMBEDDING;
               INFINITE_IDELE_NORM_DET_MAT2; CRS_NORM_DET_COMPLEX] THEN
  REMOVE_THEN "f1" (MP_TAC o SPEC
   `group_inv (general_linear_group(infinite_adele_ring (l:B ring)))
              (arch_inf_gl_incl_at l w c)`) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  REMOVE_THEN "hinv" (MP_TAC o SPEC `arch_inf_gl_incl_at (l:B ring) w c`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2));;

(* The cut-off on GL2(C) of the adelic flat is the flat of the cut-off.      *)
let CRS_FLAT_CUT = prove
 (`!(l:B ring) (w:B->real) (md:real)
    (pa:((B->complex)->complex)^2^2->complex) (ph:complex^2^2->complex).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {} /\
     (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                      else pa(arch_inf_gl_incl_at l w c)) = ph
     ==> (\c:complex^2^2.
            if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
            else if arch_inf_gl_incl_at l w c IN
                    group_carrier(general_linear_group(infinite_adele_ring l))
                 then cnj(pa(group_inv
                           (general_linear_group(infinite_adele_ring l))
                           (arch_inf_gl_incl_at l w c))) *
                      Cx(infinite_idele_norm l
                           (ring_matrix_det (infinite_adele_ring l)
                              (arch_inf_gl_incl_at l w c)) rpow (--md))
                 else Cx(&0)) =
         (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
              else cnj(ph(ring_matrix_inv complex_ring c)) *
                   Cx((norm(ring_matrix_det complex_ring c) pow 2)
                      rpow (--md)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:complex^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`; `c:complex^2^2`]
    CRS_INCL_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The flat of the cut-off of a test factor of l is smooth with compact      *)
(* support: it is the cut-off of the flat of the test factor in the form of  *)
(* FLT/spectralleaves.ml, which is a test factor.                            *)
let CRS_FLAT_CUT_SMOOTH = prove
 (`!(l:B ring) (w:B->real) (md:real)
    (pa:((B->complex)->complex)^2^2->complex) (ph:complex^2^2->complex).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {} /\ is_arch_test_factor l pa /\
     (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                      else pa(arch_inf_gl_incl_at l w c)) = ph
     ==> smooth_compact_gl2c
          (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
               else cnj(ph(ring_matrix_inv complex_ring c)) *
                    Cx((norm(ring_matrix_det complex_ring c) pow 2)
                       rpow (--md)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `md:real`;
                 `pa:((B->complex)->complex)^2^2->complex`]
    ARCH_TEST_FACTOR_CONJ_INV_IDELE_NORM_RPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`;
    `\y:((B->complex)->complex)^2^2.
        cnj((pa:((B->complex)->complex)^2^2->complex)
              (ring_matrix_inv (infinite_adele_ring (l:B ring)) y)) *
        Cx(idele_norm l (ring_matrix_det (adele_ring l)
                           (arch_gl_embedding l y)) rpow --md)`]
    CR_ARCH_TEST_FACTOR_COMPLEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:complex^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`; `c:complex^2^2`]
    CRS_INCL_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* V.7. The real partner commutes with the flats.                            *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_PARTNER_FLAT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (md:real) pa.
   cbd_cyclic_extension (k,l) h sg /\ (?v. infinite_places k = {v} /\ v IN
       real_infinite_places k) /\
   real_infinite_places l = {} /\
   pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa
   ==> !x. x IN group_carrier (general_linear_group(infinite_adele_ring
       k):(((A->complex)->complex)^2^2)group)
           ==> cbd_real_arch_partner (k,l) h sg (\y. if y IN group_carrier
               (general_linear_group(infinite_adele_ring
               l):(((B->complex)->complex)^2^2)group)
             then cnj((pa)(group_inv (general_linear_group(infinite_adele_ring
                 l):(((B->complex)->complex)^2^2)group) y)) *
                  Cx(infinite_idele_norm l (ring_matrix_det
                      (infinite_adele_ring l) y) rpow (--(md)))
             else Cx(&0)) x =
               (\y. if y IN group_carrier
                   (general_linear_group(infinite_adele_ring
                   k):(((A->complex)->complex)^2^2)group)
             then cnj((cbd_real_arch_partner (k,l) h sg pa)(group_inv
                 (general_linear_group(infinite_adele_ring
                 k):(((A->complex)->complex)^2^2)group) y)) *
                  Cx(infinite_idele_norm k (ring_matrix_det
                      (infinite_adele_ring k) y) rpow (--(md)))
             else Cx(&0)) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CRS_PARTNER_DATA_TAC THEN
  SUBGOAL_THEN `is_arch_test_factor (l:B ring) pa` ASSUME_TAC THENL
   [MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN EXISTS_TAC `w0:B->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
  (* the real side: inverse, determinant and norm in the coordinates *)
  SUBGOAL_THEN
   `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
              (x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v0:A->real`] CR_ARCH_COORD_REAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x:((A->complex)->complex)^2^2` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `x:((A->complex)->complex)^2^2`
             (CONJUNCT2(CONJUNCT2 th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v0:A->real`;
                 `x:((A->complex)->complex)^2^2`] CRS_NORM_DET_REAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)^2^2`]
    INFINITE_IDELE_NORM_DET_MAT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ASSUME_TAC(TRANS th1 th2))) THEN
  ASM_REWRITE_TAC[CR_ARCH_BC] THEN
  (* the complex side: the cut-off of the flat is the flat of the cut-off *)
  CRS_LOCAL_DATA_TAC `pa:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`l:B ring`; `w0:B->real`; `md:real`;
                 `pa:((B->complex)->complex)^2^2->complex`;
                 `ph:complex^2^2->complex`] CRS_FLAT_CUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w0:B->real`; `md:real`;
                 `pa:((B->complex)->complex)^2^2->complex`;
                 `ph:complex^2^2->complex`] CRS_FLAT_CUT_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the transfer commutes with the flats, for both weights *)
  MP_TAC(ISPECL [`md:real`; `0`; `ph:complex^2^2->complex`] CRS_BC_FLAT) THEN
  MP_TAC(ISPECL [`md:real`; `1`; `ph:complex^2^2->complex`] CRS_BC_FLAT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Part VI. Linearity of the real partner over finite sums:                  *)
(* CR_ARCH_PARTNER_VSUM.                                                     *)
(* ========================================================================= *)

(* The zero function is a bi-invariant test factor.                          *)
let CRS_ZERO_TEST_FACTOR = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> is_arch_test_factor l (\x. Cx(&0)) /\
         arch_bi_invariant l (\x. Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `\c:complex^2^2. Cx(&0)`;
    `\x:((B->complex)->complex)^2^2. Cx(&0)`]
   CR_ARCH_TEST_FACTOR_OF_GL2C) THEN
  ASM_REWRITE_TAC[CRS_SMOOTH_COMPACT_GL2C_ZERO; cbd_real_u2_bi_invariant]);;

(* The real partner is linear over finite sums of bi-invariant elements of   *)
(* the algebra of l, with complex coefficients.                              *)
let CR_ARCH_PARTNER_VSUM = prove
 (`!(k:A ring) (l:B ring) h sg (s:C->bool) (c:C->complex)
   (pa:C->((B->complex)->complex)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     extension_degree (k,l) h = 2 /\ real_infinite_places l = {} /\
     FINITE s /\
     (!i. i IN s
          ==> pa i IN cbd_arch_algebra l (cbd_ktypes l) /\
              arch_bi_invariant l (pa i))
     ==> cbd_real_arch_partner (k,l) h sg (\y. vsum s (\i. c i * pa i y)) =
         (\x. vsum s (\i. c i * cbd_real_arch_partner (k,l) h sg (pa i) x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CRS_PARTNER_DATA_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w0:B->real`] CRS_ZERO_TEST_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!t:C->bool.
      FINITE t
      ==> t SUBSET s
          ==> is_arch_test_factor (l:B ring)
                (\y. vsum t (\i. (c:C->complex) i * pa i y)) /\
              arch_bi_invariant l (\y. vsum t (\i. c i * pa i y)) /\
              (!m. m = 0 \/ m = 1
                   ==> cbd_real_arch_bc (k:A ring) l v0 w0 kap m
                         (\y. vsum t (\i. c i * pa i y)) =
                       (\x. vsum t
                              (\i. c i *
                                   cbd_real_arch_bc k l v0 w0 kap m
                                     (pa i) x)))`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; EMPTY_SUBSET] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      USE_THEN "linear" (MP_TAC o SPECL
       [`m:num`; `\x:((B->complex)->complex)^2^2. Cx(&0)`;
        `\x:((B->complex)->complex)^2^2. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:C`; `t:C->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REMOVE_THEN "ih" (fun th ->
      FIRST_ASSUM(fun a ->
        let th' = MATCH_MP th a in
        CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "iheq")) th')) THEN
    SUBGOAL_THEN
     `is_arch_test_factor (l:B ring)
        ((pa:C->((B->complex)->complex)^2^2->complex) i) /\
      arch_bi_invariant l (pa i)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN EXISTS_TAC `w0:B->real` THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    SUBGOAL_THEN
     `(\y:((B->complex)->complex)^2^2.
         (c:C->complex) i * pa i y + vsum t (\i. c i * pa i y)) =
      (\y. c i * (pa:C->((B->complex)->complex)^2^2->complex) i y +
           Cx(&1) * (\y. vsum t (\i. c i * pa i y)) y)`
    SUBST1_TAC THENL [REWRITE_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `w0:B->real`;
      `(pa:C->((B->complex)->complex)^2^2->complex) i`;
      `\y:((B->complex)->complex)^2^2.
          vsum t (\i. (c:C->complex) i * pa i y)`;
      `(c:C->complex) i`; `Cx(&1)`]
     CR_ARCH_TEST_FACTOR_LINEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "linear" (MP_TAC o SPECL
     [`m:num`; `(pa:C->((B->complex)->complex)^2^2->complex) i`;
      `\y:((B->complex)->complex)^2^2.
          vsum t (\i. (c:C->complex) i * pa i y)`;
      `(c:C->complex) i`; `Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "iheq" (MP_TAC o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:C->bool`) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "partner" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[REWRITE_RULE[ARITH_EQ] (SPEC `0` th);
                REWRITE_RULE[ARITH_EQ] (SPEC `1` th)]) THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[VSUM_ADD]);;

the_interface := cbd_real_partner_saved_interface;;
type_invention_error := cbd_real_partner_saved_tie;;
