(* ========================================================================= *)
(* Leaves of the cuspidal spectrum: a cusp form that vanishes on a set       *)
(* covering adelic GL2 modulo the centre vanishes on all of adelic GL2;      *)
(* every point of adelic GL2 has a neighbourhood covered by finitely many    *)
(* right translates of one centre-cut Siegel set; and finite test factors    *)
(* are closed under b |-> cnj(ff(inverse b)) * |det b|^(-s) (local constancy *)
(* and compact support pass through inversion, and the idele norm of the     *)
(* determinant is locally constant on the finite adelic GL2); the            *)
(* archimedean twin: archimedean test factors are closed under the same map. *)
(*                                                                           *)
(* One new definition: arch_gl_embedding, the inclusion of GL2 of the        *)
(* infinite adeles into adelic GL2 (identity at the finite adeles), in       *)
(* the style of finite_gl_embedding of FLT/adelicgl2.ml.                     *)
(* No overloads, no infix or priority changes.                               *)
(*                                                                           *)
(* Definition:                                                               *)
(*   arch_gl_embedding                                                       *)
(* Theorems:                                                                 *)
(*   CUSP_FORM_EQ_ZERO_COVERS_MOD_CENTRE                                     *)
(*   CENTRE_CUT_SIEGEL_SET_TRANSLATES_NHDS                                   *)
(*   FIN_TEST_FACTOR_CONJ_INV_IDELE_NORM_RPOW                                *)
(*   ARCH_TEST_FACTOR_CONJ_INV_IDELE_NORM_RPOW                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "Multivariate/measure.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/lsxi.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/ideles.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/archsmooth.ml";;

(* ------------------------------------------------------------------------- *)
(* The inclusion of GL2 of the infinite adeles into adelic GL2.              *)
(* ------------------------------------------------------------------------- *)

let arch_gl_embedding = new_definition
 `arch_gl_embedding (k:A ring)
     (y:((A->complex)->complex)^N^N) =
        (lambda i j. y$i$j,
                     (if i = j then ring_1 (finite_adele_ring (ring_of_integers
        k))
                      else ring_0 (finite_adele_ring (ring_of_integers k))))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N`;;

(* ------------------------------------------------------------------------- *)
(* Finite test factors are closed under                                      *)
(* b |-> cnj(ff(inverse b)) * Cx(|det(finite_gl_embedding b)| rpow --s).     *)
(* ------------------------------------------------------------------------- *)

(* Archimedean test factors are closed under b |-> cnj(fa(inverse b)) *      *)
(* |det b|^(-s) (the twin of the finite statement above): the                *)
(* generated algebra of continuous functions smooth along lines, built       *)
(* from |det|^(-s) and the inverse entries, carries the derivatives,         *)
(* and compact support passes through inversion.                             *)

let ARCH_TEST_FACTOR_CONJ_INV_IDELE_NORM_RPOW =
  let cmul539 = prove
 (`!top1 (f:A->complex) (h:A->complex).
        continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
        ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
  (* FLT/infinite_adele_mixed.ml *)
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) in
  let glinv539 = prove
 (`!(r:A ring) (y:A^N^N).
        y IN group_carrier(general_linear_group r)
        ==> ring_matrix_inv r y IN group_carrier(general_linear_group r)`,
  (* FLT/localgl2.ml *)
  ACCEPT_TAC GENERAL_LINEAR_GROUP_RING_MATRIX_INV) in
  let dcls539 = prove
 (`!(top:A topology) (G1:(A->complex)->bool) (d:(A->complex)->bool).
  d = INTERS {tt | (\x:A. Cx(&0)) IN tt /\ (!g. g IN G1 ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\
  (!f g. f IN tt /\ (!x. x IN topspace top ==> g x = f x) ==> g IN tt)}
  ==> (\x:A. Cx(&0)) IN d /\ (!g. g IN G1 ==> g IN d) /\
  (!f g. f IN d /\ g IN d ==> (\x. f x + g x) IN d) /\
  (!f g. f IN d /\ (!x. x IN topspace top ==> g x = f x) ==> g IN d)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTERS;
      IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN(fun c -> ACCEPT_TAC(el 0 (CONJUNCTS c)));
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `tt:(A->complex)->bool` THEN
          DISCH_THEN(fun c -> MATCH_MP_TAC(el 1 (CONJUNCTS c))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 2 (CONJUNCTS c)) THEN CONJ_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c);
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 3 (CONJUNCTS c)) THEN EXISTS_TAC
          `f:A->complex` THEN
        CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c;
            FIRST_ASSUM ACCEPT_TAC])]) in
  let hvd537 = prove
 (`!(f:real^1->complex) f' a. (f has_vector_derivative f') (at a)
       ==> f differentiable (at a) /\ vector_derivative f (at a) = f'`,
  MESON_TAC[VECTOR_DERIVATIVE_AT; differentiable; has_vector_derivative]) in
  let entd535 = prove
 (`!(l:B ring) (y:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2) i
     j (e:B->complex).
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN (complex_embeddings (l:B
         ring))
     ==> ((\t:real^1. (((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
         (\e. ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
             ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e) has_vector_derivative
                ((u:((B->complex)->complex)^2^2) $i$j) e)
         (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
  MP_TAC(ISPECL [`\t:real^1. ((y:((B->complex)->complex)^2^2) $i$j) e`; `vec
      0:complex`;
                 `\t:real^1. drop t % ((u:((B->complex)->complex)^2^2) $i$j) e`;
                `((u:((B->complex)->complex)^2^2) $i$j) e`;
                 `at (lift(&0))`] HAS_VECTOR_DERIVATIVE_ADD) THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN ANTS_TAC THENL
   [REWRITE_TAC[has_vector_derivative] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR
       THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; VECTOR_ADD_RDISTRIB;
        VECTOR_MUL_ASSOC];
    REWRITE_TAC[COMPLEX_CMUL]]) in
  let entc535 = prove
 (`!(l:B ring) i j (e:B->complex).
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN (complex_embeddings (l:B
         ring))
     ==> (!u:((B->complex)->complex)^2^2. (!i j. u$i$j IN
         ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
               ==> (\t:real^1. (\m:((B->complex)->complex)^2^2. (m$i$j)
                (e:B->complex)) ((lambda i j. RESTRICTION (complex_embeddings
                (l:B ring)) (\e. ((y:((B->complex)->complex)^2^2) $i$j) e +
                Cx(drop t) * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (\m:((B->complex)->complex)^2^2. (m$i$j) (e:B->complex))
                ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:((B->complex)->complex)^2^2`
      THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `\x:real^1. drop x % ((u:((B->complex)->complex)^2^2) $i$j) e`
        THEN
    REWRITE_TAC[GSYM has_vector_derivative] THEN MATCH_MP_TAC entd535 THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
        (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
            ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e) (at (lift(&0)))) =
                  (\y:((B->complex)->complex)^2^2.
                ((u:((B->complex)->complex)^2^2) $i$j) e)` SUBST1_TAC THENL
     [ABS_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[entd535];
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]]]) in
  let negcar535 = prove
 (`!(l:B ring) (p:((B->complex)->complex)^2^2).
     (!i j. p$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) ==> !i j.
         (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
             --(((p:((B->complex)->complex)^2^2) $i$j) g)))
                :((B->complex)->complex)^2^2)) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  SUBGOAL_THEN `?i1. 1 <= i1 /\ i1 <= dimindex(:2) /\
      !z:((B->complex)->complex)^2^2. z$i = z$i1`
  STRIP_ASSUME_TAC THENL [MATCH_ACCEPT_TAC FINITE_INDEX_INRANGE; ALL_TAC] THEN
  SUBGOAL_THEN `?j1. 1 <= j1 /\ j1 <= dimindex(:2) /\
      !z:((B->complex)->complex)^2. z$j = z$j1`
  STRIP_ASSUME_TAC THENL [MATCH_ACCEPT_TAC FINITE_INDEX_INRANGE; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i1:num`; `j1:num`]) THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_NEG]) in
  let invch535 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2).
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
     (!u:((B->complex)->complex)^2^2. (!i j. u$i$j IN
         ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
               ==> (\t:real^1. q ((lambda i j. RESTRICTION (complex_embeddings
                (l:B ring)) (\e. ((y:((B->complex)->complex)^2^2) $i$j) e +
                Cx(drop t) * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> ((\t:real^1. q(ring_matrix_inv (infinite_adele_ring (l:B ring))
         ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2))) has_vector_derivative
          vector_derivative (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
              ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                (((ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) :((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop t) * ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) (at
                (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] GL_INFINITE_ADELE_INVERSE_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `bd:real`
    (X_CHOOSE_THEN `R:real->((B->complex)->complex)^2^2` STRIP_ASSUME_TAC)))
        THEN
  SUBGOAL_THEN `!i j. (((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
      (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
          (ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_inv
              (infinite_adele_ring (l:B ring)) (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC negcar535 THEN
    SIMP_TAC[RING_MATRIX_COMPONENT_IN_CARRIER; RING_MATRIX_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
      RESTRICTION (complex_embeddings (l:B ring)) (\g. (((ring_matrix_inv
          (infinite_adele_ring (l:B ring)) (x:((B->complex)->complex)^2^2))
              :((B->complex)->complex)^2^2) $i$j) g + Cx(drop t) * ((((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) g + Cx(drop t pow 2) *
                (((R:real->((B->complex)->complex)^2^2) (drop t)) $i$j) g))
                :((B->complex)->complex)^2^2)` THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real^1` THEN
    REWRITE_TAC[LIFT_NUM; DIST_0; NORM_REAL; GSYM drop] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop s`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN CONV_TAC
        COMPLEX_RING;
    MATCH_MP_TAC ARCH_LINE_DERIV_CURVE_CHAIN THEN
    MAP_EVERY EXISTS_TAC [`d:real`; `bd:real`] THEN
    ASM_SIMP_TAC[glinv539] THEN ASM_MESON_TAC[]]) in
  let invent535 = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2) i
     j (e:B->complex).
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
             (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN (complex_embeddings (l:B
         ring))
     ==> ((\t:real^1. ((ring_matrix_inv (infinite_adele_ring (l:B ring))
         ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $i$j) e) has_vector_derivative
                (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2) $i$j) e)
         (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(\m:((B->complex)->complex)^2^2. (m$i$j)
      (e:B->complex))`; `x:((B->complex)->complex)^2^2`;
          `u:((B->complex)->complex)^2^2`] invch535) THEN
  ASM_SIMP_TAC[entc535] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[entd535]) in
  let ginvd536 = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2) i
     j (e:B->complex).
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
             (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN (complex_embeddings (l:B
         ring))
     ==> (\t:real^1. ((ring_matrix_inv (infinite_adele_ring (l:B ring)) ((lambda
         i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $i$j) e) differentiable (at
                (lift(&0))) /\
         vector_derivative (\t:real^1. ((ring_matrix_inv (infinite_adele_ring
             (l:B ring)) ((lambda i j. RESTRICTION (complex_embeddings (l:B
                ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop
                t) * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $i$j) e) (at (lift(&0))) =
                (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2) $i$j) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC hvd537 THEN MATCH_MP_TAC
      invent535 THEN ASM_REWRITE_TAC[]) in
  let vnent537 =
  let rcomp = MESON[RING_MATRIX_COMPONENT_IN_CARRIER]
    `!r (m:A^N^M) i j. ring_matrix r m ==> m$i$j IN ring_carrier r` in
  let rs2 = prove
   (`!r (f:num->A). f 1 IN ring_carrier r /\ f 2 IN ring_carrier r
       ==> ring_sum r (1..2) f = ring_add r (f 1) (f 2)`,
    (* Library/matrix_groups.ml *)
    ACCEPT_TAC RING_SUM_1_2) in
  prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2) i
     j (e:B->complex).
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN complex_embeddings (l:B ring)
     ==> (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
         --((((ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_mul
             (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2) $i$j) e =
         --((((ring_matrix_inv (infinite_adele_ring (l:B ring))
             (x:((B->complex)->complex)^2^2)) $i$1) e *
                ((u:((B->complex)->complex)^2^2) $1$1) e + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $i$2) e *
                ((u:((B->complex)->complex)^2^2) $2$1) e) * ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $1$j) e + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $i$1) e *
                ((u:((B->complex)->complex)^2^2) $1$2) e + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $i$2) e *
                ((u:((B->complex)->complex)^2^2) $2$2) e) * ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $2$j) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[INFINITE_ADELE_MATRIX_ENTRY]
      THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2] THEN
  W(fun (_,w) -> MP_TAC(ISPEC `infinite_adele_ring (l:B ring)` rs2)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL; rcomp; RING_MATRIX_MUL;
      RING_MATRIX_INV]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  W(fun (_,w) -> MP_TAC(ISPEC `infinite_adele_ring (l:B ring)` rs2)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL; rcomp; RING_MATRIX_MUL;
      RING_MATRIX_INV]) THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION]) in
  let ginvS537 = prove
 (`!(l:B ring) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (u:((B->complex)->complex)^2^2) i j (e:B->complex).
     number_field l /\
     (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
     (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring)))
             ==> g x = f x) ==> g IN S) /\
     (!a b. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2
            ==> (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e) IN S) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN complex_embeddings (l:B ring)
     ==> (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
         ((ring_matrix_inv (infinite_adele_ring (l:B ring)) ((lambda i j.
             RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $i$j) e) (at (lift(&0)))) IN S`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> match CONJUNCTS th with
   [nf; cc; ca; cm; ag; ge; uc; i1; i2; j1; j2; ec] ->
    MATCH_MP_TAC ag THEN EXISTS_TAC `\x:((B->complex)->complex)^2^2. Cx(-- &1) *
        ((((ring_matrix_inv (infinite_adele_ring (l:B ring))
            (x:((B->complex)->complex)^2^2)) $i$1) e *
                ((u:((B->complex)->complex)^2^2) $1$1) e + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $i$2) e *
                ((u:((B->complex)->complex)^2^2) $2$1) e) * ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $1$j) e + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $i$1) e *
                ((u:((B->complex)->complex)^2^2) $1$2) e + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $i$2) e *
                ((u:((B->complex)->complex)^2^2) $2$2) e) * ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $2$j) e)` THEN
    CONJ_TAC THENL
     [REPEAT(FIRST[MATCH_ACCEPT_TAC cc; (MATCH_MP_TAC ge THEN REWRITE_TAC[i1;
         i2; j1; j2; ARITH] THEN NO_TAC);
                   MATCH_MP_TAC ca THEN CONJ_TAC; MATCH_MP_TAC cm THEN
                CONJ_TAC]);
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN X_GEN_TAC
          `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
          `u:((B->complex)->complex)^2^2`; `i:num`; `j:num`; `e:B->complex`]
              ginvd536) THEN
      ASM_REWRITE_TAC[nf; uc; i1; i2; j1; j2; ec] THEN DISCH_THEN(SUBST1_TAC o
          CONJUNCT2) THEN
      MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
          `u:((B->complex)->complex)^2^2`; `i:num`; `j:num`; `e:B->complex`]
              vnent537) THEN
      ASM_REWRITE_TAC[uc; i1; i2; j1; j2; ec] THEN DISCH_THEN SUBST1_TAC THEN
          CONV_TAC COMPLEX_RING]
   | _ -> failwith "ginvS537: hyps")) in
  let vnS539 = prove
 (`!(l:B ring) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (u:((B->complex)->complex)^2^2) i j (e:B->complex).
  number_field l /\ (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\ (!f g. f
      IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\ (!f. f IN S ==> (\x.
      cnj(f x)) IN S) /\
  (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
      (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))) ==>
          g x = f x) ==> g IN S) /\
  (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings (l:B
      ring) ==>
     (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv (infinite_adele_ring
         (l:B ring)) y) $a$b) e) IN S) /\
  (!i j. (u:((B->complex)->complex)^2^2) $i$j IN
      ring_carrier(infinite_adele_ring (l:B ring))) /\ 1 <= i /\ i <= 2 /\ 1 <=
          j /\ j <= 2 /\ e IN complex_embeddings (l:B ring)
  ==> (\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
      (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
          (infinite_adele_ring (l:B ring)) (ring_matrix_mul (infinite_adele_ring
              (l:B ring)) (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $i$j) e) IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
      ((ring_matrix_inv (infinite_adele_ring (l:B ring)) ((lambda i j.
          RESTRICTION (complex_embeddings (l:B ring)) (\e.
              ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $i$j) e) (at (lift(&0)))) IN S`
                ASSUME_TAC THENL
   [MATCH_MP_TAC ginvS537 THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC]
       THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN EXISTS_TAC
      `\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
          ((ring_matrix_inv (infinite_adele_ring (l:B ring)) ((lambda i j.
              RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $i$j) e) (at (lift(&0)))`) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`; `i:num`; `j:num`; `e:B->complex`]
          ginvd536) THEN
  ASM_SIMP_TAC[]) in
  let aS539 = prove
 (`!(l:B ring) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (u:((B->complex)->complex)^2^2) (k:(B->complex)#num#num#num).
  number_field l /\ (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\ (!f g. f
      IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\ (!f. f IN S ==> (\x.
      cnj(f x)) IN S) /\
  (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
      (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))) ==>
          g x = f x) ==> g IN S) /\
  (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings (l:B
      ring) ==>
     (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv (infinite_adele_ring
         (l:B ring)) y) $a$b) e) IN S) /\
  (!i j. (u:((B->complex)->complex)^2^2) $i$j IN
      ring_carrier(infinite_adele_ring (l:B ring))) /\ k IN (complex_embeddings
          (l:B ring) CROSS ((1..2) CROSS ((1..2) CROSS (1..2))))
  ==> (\x:((B->complex)->complex)^2^2. Cx((\k:(B->complex)#num#num#num. if
      SND(SND(SND k)) = 1 then Re(((((lambda i j. RESTRICTION
          (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
              (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else Im(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k)) IN S`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s
      t)
    (zip ["nf"; "sc"; "sa"; "sm"; "sj"; "se"; "si"; "uc"; "kin"] (CONJUNCTS
        th))) THEN
  SUBGOAL_THEN `?(e:B->complex) (a:num) (b:num) (c:num). k = (e,a,b,c)`
      STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  USE_THEN "kin" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_CROSS; IN_NUMSEG]) THEN
  BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN `(\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
      (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
          (infinite_adele_ring (l:B ring)) (ring_matrix_mul (infinite_adele_ring
              (l:B ring)) (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e) IN S`
                ASSUME_TAC THENL
   [MATCH_MP_TAC vnS539 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `c = 1` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "se" MATCH_MP_TAC THEN EXISTS_TAC `\x:((B->complex)->complex)^2^2.
       inv(Cx(&4)) * (((((lambda i j. RESTRICTION (complex_embeddings (l:B
           ring)) (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
               (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e +
                cnj(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e))` THEN
                CONJ_TAC THENL
     [USE_THEN "sm" (MATCH_MP_TAC o BETA_RULE o SPECL
         [`\x:((B->complex)->complex)^2^2. inv(Cx(&4))`;
             `\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e +
                cnj(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e)`]) THEN
                CONJ_TAC THENL
       [USE_THEN "sc" (ACCEPT_TAC o SPEC `inv(Cx(&4))`);
        USE_THEN "sa" (MATCH_MP_TAC o BETA_RULE o SPECL
            [`\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e`;
                `\x:((B->complex)->complex)^2^2. cnj(((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e)`]) THEN
                CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; USE_THEN "sj" (MATCH_MP_TAC o BETA_RULE o SPEC
             `\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e`) THEN
                ASM_REWRITE_TAC[]]];
      REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[CX_DIV; CX_RE_CNJ] THEN
          CONV_TAC COMPLEX_FIELD];
    USE_THEN "se" MATCH_MP_TAC THEN EXISTS_TAC `\x:((B->complex)->complex)^2^2.
        (--ii * inv(Cx(&4))) * (((((lambda i j. RESTRICTION (complex_embeddings
            (l:B ring)) (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B
                ring)) (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e + Cx(-- &1) *
                cnj(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e))` THEN
                CONJ_TAC THENL
     [USE_THEN "sm" (MATCH_MP_TAC o BETA_RULE o SPECL
         [`\x:((B->complex)->complex)^2^2. --ii * inv(Cx(&4))`;
             `\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e + Cx(-- &1) *
                cnj(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e)`]) THEN
                CONJ_TAC THENL
       [USE_THEN "sc" (ACCEPT_TAC o SPEC `--ii * inv(Cx(&4))`);
        USE_THEN "sa" (MATCH_MP_TAC o BETA_RULE o SPECL
            [`\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e`;
                `\x:((B->complex)->complex)^2^2. Cx(-- &1) * cnj(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e)`]) THEN
                CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          USE_THEN "sm" (MATCH_MP_TAC o BETA_RULE o SPECL
              [`\x:((B->complex)->complex)^2^2. Cx(-- &1)`;
                `\x:((B->complex)->complex)^2^2. cnj(((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e)`]) THEN
                CONJ_TAC THENL
           [USE_THEN "sc" (ACCEPT_TAC o SPEC `Cx(-- &1)`);
            USE_THEN "sj" (MATCH_MP_TAC o BETA_RULE o SPEC
                `\x:((B->complex)->complex)^2^2. ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $a$b) e`) THEN
                ASM_REWRITE_TAC[]]]];
      REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[CX_DIV; CX_IM_CNJ] THEN
          CONV_TAC COMPLEX_FIELD]]) in
  let carsum535 = prove
 (`!(l:B ring) (K:C->bool) (a:C->real) (b:C->((B->complex)->complex)^2^2).
     FINITE K /\
     (!k i j. k IN K ==> ((b:C->((B->complex)->complex)^2^2) k) $i$j IN
         ring_carrier(infinite_adele_ring l))
     ==> !i j. RESTRICTION (complex_embeddings l)
                (\g. vsum K (\k. Cx(a k) * (((b:C->((B->complex)->complex)^2^2)
                k) $i$j) g))
               IN ring_carrier(infinite_adele_ring l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_VSUM; CNJ_MUL; CNJ_CX]
      THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:C`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]) in
  let carW535 = prove
 (`!(l:B ring) (K:C->bool) (a:C->real) (b:C->((B->complex)->complex)^2^2).
     FINITE K /\
     (!k i j. k IN K ==> ((b:C->((B->complex)->complex)^2^2) k) $i$j IN
         ring_carrier(infinite_adele_ring (l:B ring)))
     ==> !i j. (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
         vsum (K) (\k. Cx((a:C->real) k) * (((b:C->((B->complex)->complex)^2^2)
             k) $i$j) g))) :((B->complex)->complex)^2^2)) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  SUBGOAL_THEN `?ii. 1 <= ii /\ ii <= dimindex(:2) /\
      !z:((B->complex)->complex)^2^2. z$i = z$ii`
  STRIP_ASSUME_TAC THENL [MATCH_ACCEPT_TAC FINITE_INDEX_INRANGE; ALL_TAC] THEN
  SUBGOAL_THEN `?jj. 1 <= jj /\ jj <= dimindex(:2) /\
      !z:((B->complex)->complex)^2. z$j = z$jj`
  STRIP_ASSUME_TAC THENL [MATCH_ACCEPT_TAC FINITE_INDEX_INRANGE; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
  MP_TAC(ISPECL [`l:B ring`; `K:C->bool`; `a:C->real`;
      `b:C->((B->complex)->complex)^2^2`] carsum535) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let vcross531 = prove
 (`!(s:A->bool) (t:C->bool) (f:A#C->real^N).
     FINITE s /\ FINITE t
     ==> vsum (s CROSS t) f = vsum s (\x. vsum t (\y. f(x,y)))`,
  (* Multivariate/vectors.ml *)
  ACCEPT_TAC VSUM_CROSS) in
  let ident531 =
  let entsub = prove
   (`!(k:B ring) z w.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. z g - w g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_SUB]) in
  prove
 (`!(l:B ring) (h:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2) i
     j (g:B->complex).
     number_field l /\
     (!i j. h$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\ (!i j.
         w$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings (l:B ring)
     ==> (w$i$j) g + vsum (complex_embeddings (l:B ring) CROSS ((1..2) CROSS
         ((1..2) CROSS (1..2))))
                       (\k. Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k))
                = 1 then Re(((h:((B->complex)->complex)^2^2) $FST(SND k)
                $FST(SND(SND k))) (FST k) - ((w:((B->complex)->complex)^2^2)
                $FST(SND k) $FST(SND(SND k))) (FST k)) / &2 else
                Im(((h:((B->complex)->complex)^2^2) $FST(SND k) $FST(SND(SND
                k))) (FST k) - ((w:((B->complex)->complex)^2^2) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k) *
                (((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) $i$j) g) = (h$i$j) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
    `RESTRICTION (complex_embeddings l)
       (\g:B->complex. ((h:((B->complex)->complex)^2^2) $i$j) g -
           ((w:((B->complex)->complex)^2^2) $i$j) g)`]
    INFINITE_ADELE_REAL_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC entsub THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `g:B->complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `w + s:complex = h <=> s = h - w`] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[vcross531; FINITE_COMPLEX_EMBEDDINGS; FINITE_CROSS;
               FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)]) THEN
  (SUBGOAL_THEN `j = 1 \/ j = 2` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)]) THEN
  REWRITE_TAC[VSUM_2; FST; SND; ARITH_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[RESTRICTION; COMPLEX_VEC_0; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_RID; COMPLEX_ADD_LID; ARITH_EQ]) in
  let mvt530 = prove
 (`!(f:real^1->complex) (D:real->complex) B c.
     (!s. abs s <= abs c ==> (f has_vector_derivative D s) (at (lift s))) /\
     (!s. abs s <= abs c ==> norm(D s) <= B)
     ==> norm(f(lift c) - f(lift(&0))) <= B * abs c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. a <= b /\ abs a <= abs c /\ abs b <= abs c
          ==> norm((f:real^1->complex)(lift b) - f(lift a)) <= B * (b - a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `a:real = b` THENL
     [ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_SUB_REFL; REAL_MUL_RZERO;
                      REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:real^1->complex`;
                   `\t:real^1. \h:real^1. drop h % (D:real->complex)(drop t)`;
                   `lift a`; `lift b`] MVT_GENERAL) THEN
    BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
        REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        REWRITE_TAC[differentiable] THEN
        EXISTS_TAC `\h:real^1. drop h % (D:real->complex) s` THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x <= (y:real) ==> y <= z ==> x <= z`)) THEN
    REWRITE_TAC[GSYM LIFT_SUB; LIFT_DROP; NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= (c:real)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`&0:real`; `c:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (c:real) ==> abs c = c`; REAL_SUB_RZERO];
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `&0:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `~(&0 <= (c:real)) ==> abs c = --c`; REAL_SUB_LZERO]
        THEN
    REWRITE_TAC[NORM_SUB]]) in
  let car534 = prove
 (`!(l:B ring) (v:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2)
    (t:real) (s:real).
     (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
     (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
     ==> !i j. RESTRICTION (complex_embeddings l)
                (\g. Cx t * (w$i$j) g + Cx s * (v$i$j) g)
               IN ring_carrier(infinite_adele_ring l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD; CNJ_MUL; CNJ_CX])
      in
  let cinv_near529 = prove
 (`!a b c d:complex e.
     ~(a * d - b * c = Cx(&0)) /\ &0 < e
     ==> ?k. &0 < k /\
             !a' b' c' d'.
               norm(a' - a) < k /\ norm(b' - b) < k /\
               norm(c' - c) < k /\ norm(d' - d) < k
               ==> ~(a' * d' - b' * c' = Cx(&0)) /\
                   !w w'. norm(w' - w) < k /\
                          norm w <= norm a + norm b + norm c + norm d
                          ==> norm(w' / (a' * d' - b' * c') -
                                   w / (a * d - b * c)) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = norm(a * d - b * c:complex)` THEN
  ABBREV_TAC `s = norm(a:complex) + norm(b:complex) + norm(c:complex) +
                  norm(d:complex)` THEN
  SUBGOAL_THEN `&0 < (n:real)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (s:real)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE))
     [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (n:real) + s * (s + &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?k. &0 < k /\ k <= &1 /\ k * (&4 * ((s:real) + &2)) <= n /\
                    k * (&4 * (n + s * (s + &2))) <= e * n * n`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min (&1) (min (n / (&4 * (s + &2)))
                     (e * n * n / (&4 * (n + s * (s + &2)))))` THEN
    SUBGOAL_THEN `&0 < &4 * (s + &2) /\ &0 < &4 * ((n:real) + s * (s + &2))`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_LT_MIN; REAL_LT_01; REAL_LT_DIV;
                 REAL_LT_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `k:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a':complex`; `b':complex`; `c':complex`; `d':complex`]
      THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `norm((a' * d' - b' * c') - (a * d - b * c):complex) <= k * (s + &2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(a' * d' - b' * c') - (a * d - b * c):complex =
      ((a' - a) * d' + a * (d' - d)) - ((b' - b) * c' + b * (c' - c))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(a' - a:complex) * norm(d':complex) +
                norm(a:complex) * norm(d' - d:complex) +
                norm(b' - b:complex) * norm(c':complex) +
                norm(b:complex) * norm(c' - c:complex)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
    SUBGOAL_THEN `norm(d':complex) <= norm(d:complex) + &1 /\
                  norm(c':complex) <= norm(c:complex) + &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(NORM_ARITH
       `norm(x' - x:complex) < k /\ k <= &1 ==> norm x' <= norm x + &1`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(a' - a:complex) * norm(d':complex) <= k * (norm(d:complex) + &1) /\
      norm(a:complex) * norm(d' - d:complex) <= norm a * k /\
      norm(b' - b:complex) * norm(c':complex) <= k * (norm(c:complex) + &1) /\
      norm(b:complex) * norm(c' - c:complex) <= norm b * k`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; REAL_LT_IMP_LE];
      EXPAND_TAC "s" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * n / &4 <= norm(a' * d' - b' * c':complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a' * d' - b' * c':complex`; `a * d - b * c:complex`]
      (NORM_ARITH `!x y:complex. norm y - norm(x - y) <= norm x`)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:complex`; `w':complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `w' / (a' * d' - b' * c') - w / (a * d - b * c):complex =
    ((w' - w) * (a * d - b * c) -
     w * ((a' * d' - b' * c') - (a * d - b * c))) /
    ((a' * d' - b' * c') * (a * d - b * c))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(a' * d' - b' * c' = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(a * d - b * c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(a' * d' - b' * c':complex)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; REAL_LT_LDIV_EQ;
               REAL_LT_MUL] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(k:real) * (n + s * (s + &2))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(w' - w) * (a * d - b * c):complex`;
                   `w * ((a' * d' - b' * c') - (a * d - b * c)):complex`]
      (NORM_ARITH `!p q:complex. norm(p - q) <= norm p + norm q`)) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> x <= y ==> x <= z`) THEN
    SUBGOAL_THEN
     `norm(w' - w:complex) * n <= k * n /\
      norm(w:complex) *
      norm((a' * d' - b' * c') - (a * d - b * c):complex) <=
      s * (k * (s + &2))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; REAL_LT_IMP_LE];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e * (&3 * n / &4) * n <= e * norm(a' * d' - b' * c':complex) * n`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (e:real) * n * n` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC) in
  let gl_sub529 = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) b i j w.
     number_field l /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
     open_in (infinite_adele_topology l) w /\
     (if b then ring_matrix_inv (infinite_adele_ring l) x else x)$i$j IN w
     ==> ?e. &0 < e /\
             !y:((B->complex)->complex)^2^2. y IN
                 group_carrier(general_linear_group(infinite_adele_ring l)) /\
                 (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                          g IN complex_embeddings l
                          ==> norm((y$i$j) g - (x$i$j) g) < e /\
                              norm(((ring_matrix_inv (infinite_adele_ring l) y)
                                    $i$j) g -
                                   ((ring_matrix_inv (infinite_adele_ring l) x)
                                    $i$j) g) < e)
                 ==> (if b then ring_matrix_inv (infinite_adele_ring l) y
                      else y)$i$j IN w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:((B->complex)->complex)->bool`;
                 `(if b then ring_matrix_inv (infinite_adele_ring l) x
                   else x:((B->complex)->complex)^2^2)$i$j`]
    INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN
    ASM_MESON_TAC[RING_MATRIX_COMPONENT_IN_CARRIER; RING_MATRIX_INV;
        IN_GENERAL_LINEAR_GROUP];
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[]]) in
  let gl_box529 = prove
 (`!(l:B ring) (U:(((B->complex)->complex)^2^2)->bool)
    (x:((B->complex)->complex)^2^2).
     number_field l /\
     open_in (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)) U /\
     x IN U
     ==> ?e. &0 < e /\
             !y:((B->complex)->complex)^2^2.
                 y IN
                 group_carrier(general_linear_group(infinite_adele_ring l)) /\
                 (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                          g IN complex_embeddings l
                          ==> norm((y$i$j) g - (x$i$j) g) < e /\
                              norm(((ring_matrix_inv (infinite_adele_ring l) y)
                                    $i$j) g -
                                   ((ring_matrix_inv (infinite_adele_ring l) x)
                                    $i$j) g) < e)
                 ==> y IN U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  REWRITE_TAC[general_linear_topology; OPEN_IN_SUBBASE] THEN
  SPEC_TAC(`U:(((B->complex)->complex)^2^2)->bool`,
           `U:(((B->complex)->complex)^2^2)->bool`) THEN
  REWRITE_TAC[FORALL_UNION_OF; ARBITRARY] THEN
  X_GEN_TAC `tt:((((B->complex)->complex)^2^2)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_UNIONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(((B->complex)->complex)^2^2)->bool`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[]
   `!P:real->((B->complex)->complex)^2^2->bool.
      (?e. &0 < e /\ !y. P e y ==> y IN (c:(((B->complex)->complex)^2^2)->bool))
          /\
      c IN tt
        ==> (?e. &0 < e /\ !y. P e y ==> ?t. t IN tt /\ y IN t)`) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN c` THEN
  SUBGOAL_THEN
   `((FINITE INTERSECTION_OF
      {{g:((B->complex)->complex)^2^2 |
         (if b then ring_matrix_inv (infinite_adele_ring l) g else g)$i$j
         IN u} |
       b,i,j,u | 1 <= i /\ i <= dimindex(:2) /\
                 1 <= j /\ j <= dimindex(:2) /\
                 open_in (infinite_adele_topology l) u})
     relative_to group_carrier(general_linear_group(infinite_adele_ring l)))
    c`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`c:(((B->complex)->complex)^2^2)->bool`,
           `c:(((B->complex)->complex)^2^2)->bool`) THEN
  REWRITE_TAC[FORALL_RELATIVE_TO; FORALL_INTERSECTION_OF] THEN
  X_GEN_TAC `ww:((((B->complex)->complex)^2^2)->bool)->bool` THEN
  STRIP_TAC THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ww:((((B->complex)->complex)^2^2)->bool)->bool`;
    `\(c:(((B->complex)->complex)^2^2)->bool) (t:real).
       !y:((B->complex)->complex)^2^2.
         y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
         (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                  g IN complex_embeddings l
                  ==> norm((y$i$j) g -
                           ((x:((B->complex)->complex)^2^2)$i$j) g) < t /\
                      norm(((ring_matrix_inv (infinite_adele_ring l) y)
                            $i$j) g -
                           ((ring_matrix_inv (infinite_adele_ring l) x)
                            $i$j) g) < t)
         ==> y IN c`] FINITE_UNIFORM_EPSILON) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN ANTS_TAC THENL
   [X_GEN_TAC `c1:(((B->complex)->complex)^2^2)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c1:(((B->complex)->complex)^2^2)->bool` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `i:num`
      (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN
        `u:((B->complex)->complex)->bool` STRIP_ASSUME_TAC)))) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN INTERS ww` THEN
    REWRITE_TAC[IN_INTERS] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{g:((B->complex)->complex)^2^2 |
       (if b then ring_matrix_inv (infinite_adele_ring l) g else g)$i$j
       IN u}`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`; `b:bool`;
                   `i:num`; `j:num`; `u:((B->complex)->complex)->bool`]
      gl_sub529) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i':num`; `j':num`; `g:B->complex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `e / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_INTERS] THEN
  X_GEN_TAC `c1:(((B->complex)->complex)^2^2)->bool` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c1:(((B->complex)->complex)^2^2)->bool`;
                                `e / &2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM ACCEPT_TAC) in
  let gl_near529 =
  let ent = prove
   (`!(k:B ring) z w.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. z g + w g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD]) in
  let ylam =
   `(lambda i j. RESTRICTION (complex_embeddings (l:B ring))
       (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
            ((z:((B->complex)->complex)^2^2)$i$j) g))
    :((B->complex)->complex)^2^2` in
  let xs = map (fun s -> parse_term ("((x:((B->complex)->complex)^2^2)$" ^ s ^
                                     ") (g:B->complex)"))
               ["1$1"; "1$2"; "2$1"; "2$2"] in
  let fin_tac =
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN REWRITE_TAC[GSYM complex_div] THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`;
                COMPLEX_RING `--(a + b) - --a:complex = --b`] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH; NORM_NEG];
      USE_THEN "cg" (MATCH_MP_TAC o CONJUNCT2 o
        C MP (ASSUME `(g:B->complex) IN complex_embeddings (l:B ring)`) o
        SPEC `g:B->complex`) THEN
      REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`;
                  COMPLEX_RING `--(a + b) - --a:complex = --b`; NORM_NEG] THEN
      ASM_SIMP_TAC[ARITH] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE)) xs THEN
      REAL_ARITH_TAC] in
  prove
 (`!(l:B ring) (U:(((B->complex)->complex)^2^2)->bool)
    (x:((B->complex)->complex)^2^2).
     number_field l /\
     open_in (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)) U /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     x IN U
     ==> ?d. &0 < d /\
             !z:((B->complex)->complex)^2^2.
                (!i j. z$i$j IN ring_carrier(infinite_adele_ring l)) /\
                (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                         g IN complex_embeddings l
                         ==> norm((z$i$j) g) < d)
                ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                        (\g. (x$i$j) g + (z$i$j) g))
                     :((B->complex)->complex)^2^2) IN U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `U:(((B->complex)->complex)^2^2)->bool`;
                 `x:((B->complex)->complex)^2^2`] gl_box529) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box"))) THEN
  MP_TAC(ISPECL
   [`complex_embeddings (l:B ring)`;
    `\(g:B->complex) (t:real).
       !a' b' c' d'.
         norm(a' - ((x:((B->complex)->complex)^2^2)$1$1) g) < abs t /\
         norm(b' - (x$1$2) g) < abs t /\
         norm(c' - (x$2$1) g) < abs t /\ norm(d' - (x$2$2) g) < abs t
         ==> ~(a' * d' - b' * c' = Cx(&0)) /\
             !w w'. norm(w' - w) < abs t /\
                    norm w <= norm((x$1$1) g) + norm((x$1$2) g) +
                              norm((x$2$1) g) + norm((x$2$2) g)
                    ==> norm(w' / (a' * d' - b' * c') -
                             w / ((x$1$1) g * (x$2$2) g -
                                  (x$1$2) g * (x$2$1) g)) < e`]
   FINITE_UNIFORM_EPSILON) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                   `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (xs @ [`e:real`]) cinv_near529) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`a1:complex`; `b1:complex`; `c1:complex`; `d1:complex`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`a1:complex`; `b1:complex`; `c1:complex`; `d1:complex`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w:complex`; `w1:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unif"))) THEN
  EXISTS_TAC `min (k / &2) e` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC;
                  ALL_TAC] THEN
  X_GEN_TAC `z:((B->complex)->complex)^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zb0")) THEN
  SUBGOAL_THEN
   `!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
            g IN complex_embeddings (l:B ring)
            ==> norm(((z:((B->complex)->complex)^2^2)$i$j) g) < k / &2 /\
                norm((z$i$j) g) < e`
  (LABEL_TAC "zb") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "zb0" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (l:B ring)
        ==> ~((((x:((B->complex)->complex)^2^2)$1$1) g +
               ((z:((B->complex)->complex)^2^2)$1$1) g) *
              ((x$2$2) g + (z$2$2) g) -
              ((x$1$2) g + (z$1$2) g) * ((x$2$1) g + (z$2$1) g) = Cx(&0)) /\
            !w w'. norm(w' - w) < k / &2 /\
                   norm w <= norm((x$1$1) g) + norm((x$1$2) g) +
                             norm((x$2$1) g) + norm((x$2$2) g)
                   ==> norm(w' / (((x$1$1) g + (z$1$1) g) *
                                  ((x$2$2) g + (z$2$2) g) -
                                  ((x$1$2) g + (z$1$2) g) *
                                  ((x$2$1) g + (z$2$1) g)) -
                            w / ((x$1$1) g * (x$2$2) g -
                                 (x$1$2) g * (x$2$1) g)) < e`
  (LABEL_TAC "cg") THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    USE_THEN "unif" (MP_TAC o SPECL [`g:B->complex`; `k / &2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(k / &2) = k / &2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     (map (fun s -> parse_term
       ("((x:((B->complex)->complex)^2^2)$" ^ s ^ ") (g:B->complex) + " ^
        "((z:((B->complex)->complex)^2^2)$" ^ s ^ ") (g:B->complex)"))
      ["1$1"; "1$2"; "2$1"; "2$2"])) THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. RESTRICTION (complex_embeddings l)
       (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
            ((z:((B->complex)->complex)^2^2)$i$j) g))
     :((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (infinite_adele_ring l)
       ((lambda i j. RESTRICTION (complex_embeddings l)
          (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
               ((z:((B->complex)->complex)^2^2)$i$j) g))
        :((B->complex)->complex)^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(x:((B->complex)->complex)^2^2)$i$j`;
                     `(z:((B->complex)->complex)^2^2)$i$j`] ent) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE; RING_MATRIX_DET] THEN
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; ring_sub; INFINITE_ADELE_RING;
                 RESTRICTION; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    USE_THEN "cg" (MP_TAC o CONJUNCT1 o
      C MP (ASSUME `(g:B->complex) IN complex_embeddings (l:B ring)`) o
      SPEC `g:B->complex`) THEN
    REWRITE_TAC[complex_sub];
    ALL_TAC] THEN
  USE_THEN "box" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `g:B->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`l:B ring`; ylam; `g:B->complex`]
      GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                 `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RESTRICTION] THEN
  REPEAT DISCH_TAC THEN fin_tac) in
  let near534 = prove
 (`!(l:B ring) (U:(((B->complex)->complex)^2^2)->bool)
    (x:((B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2)
    (w:((B->complex)->complex)^2^2).
     number_field l /\
     open_in (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)) U /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     x IN U /\
     (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
     (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
     ==> ?d. &0 < d /\
             !t s. abs t < d /\ abs s <= abs t
                   ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                          (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                                   (\e. (x$i$j) e + Cx t * (w$i$j) e))
                                 :((B->complex)->complex)^2^2)$i$j) e +
                               Cx s * (v$i$j) e))
                        :((B->complex)->complex)^2^2) IN U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `U:(((B->complex)->complex)^2^2)->bool`;
                 `x:((B->complex)->complex)^2^2`] gl_near529) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`complex_embeddings (l:B ring)`;
    `\(g:B->complex) (t:real). !i j s. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
        abs s <= abs t
        ==> norm(Cx t * ((w:((B->complex)->complex)^2^2)$i$j) g +
                 Cx s * ((v:((B->complex)->complex)^2^2)$i$j) g) < d0`]
   FINITE_UNIFORM_EPSILON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    ABBREV_TAC
     `bb = &1 + (norm(((w:((B->complex)->complex)^2^2)$1$1) g) +
                 norm((w$1$2) g) + norm((w$2$1) g) + norm((w$2$2) g)) +
                (norm(((v:((B->complex)->complex)^2^2)$1$1) g) +
                 norm((v$1$2) g) + norm((v$2$1) g) + norm((v$2$2) g))` THEN
    SUBGOAL_THEN `&1 <= (bb:real)` ASSUME_TAC THENL
     [EXPAND_TAC "bb" THEN MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2) $1$1)
         g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$1$2) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$2$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$2$2) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$1$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$1$2) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$2$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$2$2) g` NORM_POS_LE) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `(d0:real) / bb` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `s:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `norm(((w:((B->complex)->complex)^2^2)$i$j) g) +
      norm(((v:((B->complex)->complex)^2^2)$i$j) g) <= bb`
    ASSUME_TAC THENL
     [EXPAND_TAC "bb" THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$1$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$1$2) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$2$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((w:((B->complex)->complex)^2^2)$2$2) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$1$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$1$2) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$2$1) g` NORM_POS_LE) THEN
      MP_TAC(ISPEC `((v:((B->complex)->complex)^2^2)$2$2) g` NORM_POS_LE) THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `abs (t:real) * bb` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs t * norm(((w:((B->complex)->complex)^2^2)$i$j) g) +
                  abs s * norm(((v:((B->complex)->complex)^2^2)$i$j) g)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(NORM_ARITH `norm(a:complex) <= x /\ norm(b:complex) <= y
                                 ==> norm(a + b) <= x + y`) THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_LE_REFL];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs t * (norm(((w:((B->complex)->complex)^2^2)$i$j) g) +
                           norm(((v:((B->complex)->complex)^2^2)$i$j) g))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_LE_LADD] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ; REAL_ARITH `&1 <= (bb:real) ==> &0 <
          bb`]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `s:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. RESTRICTION (complex_embeddings l)
       (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                (\e. ((x:((B->complex)->complex)^2^2)$i$j) e +
                     Cx t * ((w:((B->complex)->complex)^2^2)$i$j) e))
              :((B->complex)->complex)^2^2)$i$j) e +
            Cx s * ((v:((B->complex)->complex)^2^2)$i$j) e))
     :((B->complex)->complex)^2^2) =
    (lambda i j. RESTRICTION (complex_embeddings l)
       (\g. (x$i$j) g +
            (((lambda i j. RESTRICTION (complex_embeddings l)
                 (\g. Cx t * (w$i$j) g + Cx s * (v$i$j) g))
              :((B->complex)->complex)^2^2)$i$j) g))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `!i j. RESTRICTION (complex_embeddings l)
       (\g. Cx t * ((w:((B->complex)->complex)^2^2)$i$j) g +
            Cx s * ((v:((B->complex)->complex)^2^2)$i$j) g)
       IN ring_carrier(infinite_adele_ring l)` MP_TAC THENL
     [MATCH_MP_TAC car534 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CART_EQ] THEN
    SMT_TAC[FINITE_INDEX_INRANGE_2; LAMBDA_BETA; DIMINDEX_2];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->complex`) THEN ASM_SIMP_TAC[]]) in
  let shift530 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
    (p:((B->complex)->complex)^2^2) (m:((B->complex)->complex)^2^2) s0.
     (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
        (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                 (\e. (p$i$j) e + Cx s0 * (m$i$j) e))
               :((B->complex)->complex)^2^2)$i$j) e +
             Cx(drop t) * (m$i$j) e)):((B->complex)->complex)^2^2))
       differentiable (at (lift(&0)))
     ==> ((\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
             (\e. (p$i$j) e + Cx(drop t) * (m$i$j) e))
            :((B->complex)->complex)^2^2)) has_vector_derivative
          vector_derivative
           (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
              (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                       (\e. (p$i$j) e + Cx s0 * (m$i$j) e))
                     :((B->complex)->complex)^2^2)$i$j) e +
                   Cx(drop t) * (m$i$j) e)):((B->complex)->complex)^2^2))
           (at (lift(&0))))
         (at (lift s0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!t. ((lambda i j. RESTRICTION (complex_embeddings l)
          (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
                        Cx s0 * ((m:((B->complex)->complex)^2^2)$i$j) e))
                 :((B->complex)->complex)^2^2)$i$j) e +
               Cx t * (m$i$j) e)):((B->complex)->complex)^2^2) =
        (lambda i j. RESTRICTION (complex_embeddings (l:B ring))
          (\e. (p$i$j) e + Cx(s0 + t) * (m$i$j) e))`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; CX_ADD] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g = \t:real^1. (q:((B->complex)->complex)^2^2->complex)
          ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
             (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
                  Cx(s0 + drop t) * ((m:((B->complex)->complex)^2^2)$i$j) e))
           :((B->complex)->complex)^2^2)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (q:((B->complex)->complex)^2^2->complex)
       ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
          (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
               Cx(drop t) * ((m:((B->complex)->complex)^2^2)$i$j) e))
        :((B->complex)->complex)^2^2)) =
    (g:real^1->complex) o (\t. t - lift s0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[DROP_SUB; LIFT_DROP; REAL_ARITH `(s0:real) + (t - s0) = t`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. t - lift s0`; `g:real^1->complex`;
                 `vec 1:real^1`;
                 `vector_derivative (g:real^1->complex) (at (lift(&0)))`;
                 `lift s0`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID; VECTOR_SUB_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM VECTOR_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST];
    REWRITE_TAC[GSYM LIFT_NUM; GSYM VECTOR_DERIVATIVE_WORKS] THEN
    ASM_REWRITE_TAC[]]) in
  let mvtb534 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (x:((B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2)
         (w:((B->complex)->complex)^2^2) e.
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
     (!(y:((B->complex)->complex)^2^2). y IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
        ==> (\r:real^1. q ((lambda i j. RESTRICTION (complex_embeddings l) (\e.
            ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
     continuous_map ((general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l)),euclidean)
             (\(y:((B->complex)->complex)^2^2). vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) /\
     (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
     (!i j. w$i$j IN ring_carrier(infinite_adele_ring l)) /\ &0 < e
     ==> ?d. &0 < d /\
             !t. abs t < d
                 ==> norm(q ((lambda i j. RESTRICTION (complex_embeddings l)
                (\e. (((lambda i j. RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) - q ((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(t) * ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) - Cx t * vector_derivative
                (\r:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
                j. RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) <= e * abs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?U. open_in (general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology l)) U /\ x IN U /\
           (!(y:((B->complex)->complex)^2^2). y IN U ==> y IN
               group_carrier(general_linear_group(infinite_adele_ring (l:B
                ring)))) /\
        (!(y:((B->complex)->complex)^2^2). y IN U ==> norm(vector_derivative
            (\r:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) -
                vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) < e)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `{(y:((B->complex)->complex)^2^2) | y IN topspace
       (general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology l)) /\ vector_derivative (\r:real^1.
               (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) IN
                ball(vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))),e)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:(complex)topology` THEN
      ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL];
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; CENTRE_IN_BALL]
          THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      REWRITE_TAC[IN_ELIM_THM; IN_BALL; dist] THEN SMT_TAC[NORM_SUB]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `U:(((B->complex)->complex)^2^2)->bool`;
      `(x:((B->complex)->complex)^2^2)`; `(v:((B->complex)->complex)^2^2)`;
          `(w:((B->complex)->complex)^2^2)`] near534) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\r:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
      j. RESTRICTION (complex_embeddings l) (\e. (((lambda i j. RESTRICTION
          (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e +
              Cx(t) * ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) - Cx(drop r) * vector_derivative
                (\r:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
                j. RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))`;
                 `\s:real. vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e. (((lambda i j.
                RESTRICTION (complex_embeddings l) (\e. (((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(s) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) -
                vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))`; `e:real`;
                `t:real`] mvt530) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN BETA_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC shift530 THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=)
            `U:(((B->complex)->complex)^2^2)->bool`)) (concl th) && is_forall
                (concl th) && not (can (find_term ((=) `e:real`)) (concl th))))
                THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[has_vector_derivative; COMPLEX_CMUL] THEN
        MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]
            THEN
        CONV_TAC COMPLEX_RING];
      REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; DROP_VEC] THEN
  SUBGOAL_THEN `((lambda i j. RESTRICTION (complex_embeddings l) (\e. (((lambda
      i j. RESTRICTION (complex_embeddings l) (\e.
          ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
              ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(&0) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) = ((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(t) * ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)` SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
  MATCH_MP_TAC(NORM_ARITH `a - c - b = (a - b - c:complex)
                           ==> norm(a - c - b) <= k ==> norm(a - b - c) <= k`)
                THEN
  CONV_TAC COMPLEX_RING) in
  let add534 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (x:((B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2)
         (w:((B->complex)->complex)^2^2).
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
     (!(y:((B->complex)->complex)^2^2). y IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
        ==> (\r:real^1. q ((lambda i j. RESTRICTION (complex_embeddings l) (\e.
            ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
     continuous_map ((general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l)),euclidean)
             (\(y:((B->complex)->complex)^2^2). vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) /\
     (\r:real^1. q ((lambda i j. RESTRICTION (complex_embeddings l) (\e.
         ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
             ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))) /\
     (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
     (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
     ==> ((\t:real^1. q ((lambda i j. RESTRICTION (complex_embeddings l) (\e.
         ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * ((v$i$j) e +
             (w$i$j) e))) :((B->complex)->complex)^2^2)) has_vector_derivative
          (vector_derivative (\r:real^1.
              (q:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop r) * ((v:((B->complex)->complex)^2^2) $i$j)
                e)) :((B->complex)->complex)^2^2)) (at (lift(&0))) +
                vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))) (at
                (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t:real^1. ((lambda i j. RESTRICTION (complex_embeddings l) (\e.
      ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * ((v$i$j) e +
          (w$i$j) e))) :((B->complex)->complex)^2^2) = ((lambda i j. RESTRICTION
              (complex_embeddings l) (\e. (((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop t) * ((w:((B->complex)->complex)^2^2) $i$j)
                e)) :((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
      j. RESTRICTION (complex_embeddings l) (\e. (((lambda i j. RESTRICTION
          (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e +
              Cx(drop t) * ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) = (\t:real^1. (q ((lambda i j.
                RESTRICTION (complex_embeddings l) (\e. (((lambda i j.
                RESTRICTION (complex_embeddings l) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) - q ((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop t) * ((w:((B->complex)->complex)^2^2) $i$j)
                e)) :((B->complex)->complex)^2^2)) + q ((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop t) * ((w:((B->complex)->complex)^2^2) $i$j)
                e)) :((B->complex)->complex)^2^2))`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> not (is_forall (concl th)) &&
      can (find_term (fun t -> try fst(dest_const t) = "differentiable" with _
          -> false)) (concl th))) THEN
    REWRITE_TAC[VECTOR_DERIVATIVE_WORKS] THEN DISCH_THEN ACCEPT_TAC] THEN
  REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; ALL_TAC]
       THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`;
      `(x:((B->complex)->complex)^2^2)`; `(v:((B->complex)->complex)^2^2)`;
          `(w:((B->complex)->complex)^2^2)`; `e:real`] mvtb534) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[FORALL_LIFT] THEN
  X_GEN_TAC `t:real` THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT; LIFT_DROP; REAL_SUB_RZERO] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((lambda i j. RESTRICTION (complex_embeddings l) (\e. (((lambda
      i j. RESTRICTION (complex_embeddings l) (\e.
          ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(&0) *
              ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) $i$j) e + Cx(&0) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) = ((lambda i j. RESTRICTION
                (complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)
                $i$j) e + Cx(&0) * ((w:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)` SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_SUB_RZERO; COMPLEX_CMUL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let hom534 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (x:((B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2) (c:real).
     (\r:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
         RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0)))
     ==> ((\t:real^1. q ((lambda i j. RESTRICTION (complex_embeddings (l:B
         ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * (Cx
             c * ((v:((B->complex)->complex)^2^2) $i$j) e)))
                :((B->complex)->complex)^2^2)) has_vector_derivative (Cx c *
                vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))))
         (at (lift(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VECTOR_DERIVATIVE_WORKS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
      j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
          ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * (Cx c *
              ((v:((B->complex)->complex)^2^2) $i$j) e)))
                :((B->complex)->complex)^2^2)) = (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) o (\t:real^1. c % t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE; DROP_CMUL; CX_MUL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx c * vector_derivative (\r:real^1.
      (q:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
          (complex_embeddings (l:B ring)) (\e. ((x:((B->complex)->complex)^2^2)
              $i$j) e + Cx(drop r) * ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) = drop(c % vec
                1:real^1) % vector_derivative (\r:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop r) *
                ((v:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))` SUBST1_TAC THENL
   [REWRITE_TAC[DROP_CMUL; DROP_VEC; REAL_MUL_RID; COMPLEX_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN
       REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID];
    REWRITE_TAC[LIFT_NUM; VECTOR_MUL_RZERO] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LIFT_NUM]) THEN ASM_REWRITE_TAC[]]) in
  let lin535 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (x:((B->complex)->complex)^2^2) (K:C->bool) (a:C->real)
         (b:C->((B->complex)->complex)^2^2).
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
     (!u:((B->complex)->complex)^2^2. (!i j. u$i$j IN
         ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
               ==> (\t:real^1. q ((lambda i j. RESTRICTION (complex_embeddings
                (l:B ring)) (\e. ((y:((B->complex)->complex)^2^2) $i$j) e +
                Cx(drop t) * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))) /\
     FINITE K /\ (!k i j. k IN K ==> ((b:C->((B->complex)->complex)^2^2) k) $i$j
         IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> vector_derivative (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
         ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * ((((lambda
                i j. RESTRICTION (complex_embeddings (l:B ring)) (\g. vsum (K)
                (\k. Cx((a:C->real) k) * (((b:C->((B->complex)->complex)^2^2) k)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) = vsum K (\k.
                Cx(a k) * vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (((b:C->((B->complex)->complex)^2^2)
                k:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") MP_TAC))) THEN
  SPEC_TAC(`K:C->bool`,`K:C->bool`) THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN CONV_TAC(RAND_CONV(REWRITE_CONV[VSUM_CLAUSES])) THEN
    SUBGOAL_THEN `(\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda
        i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
            ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * ((((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\g. vsum ({})
                (\k. Cx((a:C->real) k) * (((b:C->((B->complex)->complex)^2^2) k)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) = (\t:real^1. q ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop (lift(&0))) *
                ((((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
                vsum ({}) (\k. Cx((a:C->real) k) *
                (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
                :((B->complex)->complex)^2^2) :((B->complex)->complex)^2^2)
                $i$j) e)) :((B->complex)->complex)^2^2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN REWRITE_TAC[] THEN
         AP_TERM_TAC THEN
      REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION; VSUM_CLAUSES;
          FINITE_EMPTY;
                   NOT_IN_EMPTY; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[VECTOR_DERIVATIVE_CONST_AT]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k0:C`; `K:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN DISCH_TAC
      THEN
  SUBGOAL_THEN `vsum (k0 INSERT K) (\k. Cx((a:C->real) k) * vector_derivative
      (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
          RESTRICTION (complex_embeddings (l:B ring)) (\e.
              ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (((b:C->((B->complex)->complex)^2^2)
                k:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) = Cx(a k0) *
                vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (((b:C->((B->complex)->complex)^2^2)
                k0:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) + vsum K (\k.
                Cx(a k) * vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (((b:C->((B->complex)->complex)^2^2)
                k:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[VSUM_CLAUSES]; ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IN_INSERT]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `!i j. (((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
      (\g. vsum ({k0}) (\k. Cx((a:C->real) k) *
          (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
              :((B->complex)->complex)^2^2)) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC carW535 THEN REWRITE_TAC[FINITE_SING; IN_SING] THEN
    ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
      (\g. vsum (K) (\k. Cx((a:C->real) k) *
          (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
              :((B->complex)->complex)^2^2)) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC carW535 THEN ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (((b:C->((B->complex)->complex)^2^2) k0) $i$j) IN
      ring_carrier(infinite_adele_ring (l:B ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `vector_derivative (\t:real^1.
      (q:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
          (complex_embeddings (l:B ring)) (\e. ((x:((B->complex)->complex)^2^2)
              $i$j) e + Cx(drop t) * ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. vsum ({k0}) (\k.
                Cx((a:C->real) k) * (((b:C->((B->complex)->complex)^2^2) k)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) = Cx((a:C->real)
                k0) * vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (((b:C->((B->complex)->complex)^2^2)
                k0:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))` (SUBST1_TAC o
                SYM) THENL
   [MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    SUBGOAL_THEN `(\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda
        i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
            ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * ((((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\g. vsum ({k0})
                (\k. Cx((a:C->real) k) * (((b:C->((B->complex)->complex)^2^2) k)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) = (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (Cx((a:C->real) k0) * (((b:C->((B->complex)->complex)^2^2) k0)
                $i$j) e))) :((B->complex)->complex)^2^2))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN REWRITE_TAC[] THEN
         AP_TERM_TAC THEN
      REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION; VSUM_CLAUSES;
          FINITE_EMPTY;
                   NOT_IN_EMPTY; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
                ALL_TAC] THEN
    MATCH_MP_TAC hom534 THEN
    USE_THEN "c1" (MP_TAC o SPEC `((b:C->((B->complex)->complex)^2^2) k0)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((B->complex)->complex)^2^2` o CONJUNCT1) THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  SUBGOAL_THEN `(\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
      j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
          ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) * ((((lambda i
              j. RESTRICTION (complex_embeddings (l:B ring)) (\g. vsum (k0
                INSERT K) (\k. Cx((a:C->real) k) *
                (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
                :((B->complex)->complex)^2^2) :((B->complex)->complex)^2^2)
                $i$j) e)) :((B->complex)->complex)^2^2)) = (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\g.
                vsum ({k0}) (\k. Cx((a:C->real) k) *
                (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
                :((B->complex)->complex)^2^2) $i$j) e + (((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g. vsum (K) (\k.
                Cx((a:C->real) k) * (((b:C->((B->complex)->complex)^2^2) k)
                $i$j) g))) :((B->complex)->complex)^2^2) $i$j) e)))
                :((B->complex)->complex)^2^2))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN REWRITE_TAC[] THEN
       AP_TERM_TAC THEN
      REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION; VSUM_CLAUSES;
          FINITE_EMPTY;
                   NOT_IN_EMPTY; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
                ALL_TAC] THEN
  MATCH_MP_TAC add534 THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "c1" (MP_TAC o SPEC `((lambda i j. RESTRICTION (complex_embeddings
      (l:B ring)) (\g. vsum ({k0}) (\k. Cx((a:C->real) k) *
          (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
              :((B->complex)->complex)^2^2)`) THEN ASM_REWRITE_TAC[] THEN
                STRIP_TAC THEN
  USE_THEN "c1" (MP_TAC o SPEC `((lambda i j. RESTRICTION (complex_embeddings
      (l:B ring)) (\g. vsum (K) (\k. Cx((a:C->real) k) *
          (((b:C->((B->complex)->complex)^2^2) k) $i$j) g)))
              :((B->complex)->complex)^2^2)`) THEN ASM_REWRITE_TAC[] THEN
                STRIP_TAC THEN
  ASM_SIMP_TAC[]) in
  let mcar531 =
  let za = prove
   (`!k:B ring. RESTRICTION (complex_embeddings k) (\g:B->complex. Cx(&0))
                IN ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX]) in
  prove
 (`!(l:B ring) (k:(B->complex)#num#num#num) i j.
     number_field l /\ FST k IN complex_embeddings (l:B ring)
     ==> (((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k) /\ j =
         FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then (RESTRICTION
             (complex_embeddings l) (\g:B->complex. (if (FST k) = g then Cx(&1)
                else Cx(&0)) + (if RESTRICTION (ring_carrier l) (cnj o (FST k))
                = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) $i$j) IN
                ring_carrier(infinite_adele_ring (l:B ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `RESTRICTION (complex_embeddings l) (\g:B->complex. Cx(&0))`]
                INFINITE_ADELE_REAL_SPAN) THEN
  ASM_REWRITE_TAC[za] THEN
  DISCH_THEN(MP_TAC o SPEC `FST(k:(B->complex)#num#num#num)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:((B->complex)->complex)^2`,`:A`;
                                   `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:(B->complex)->complex`,`:A`;
                                   `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[za]) in
  let dspan535 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (z:((B->complex)->complex)^2^2) (h:((B->complex)->complex)^2^2).
     number_field l /\ z IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
     (!u:((B->complex)->complex)^2^2. (!i j. u$i$j IN
         ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
               ==> (\t:real^1. q ((lambda i j. RESTRICTION (complex_embeddings
                (l:B ring)) (\e. ((y:((B->complex)->complex)^2^2) $i$j) e +
                Cx(drop t) * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))) /\
     (!i j. h$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> vector_derivative (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
         ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((z:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((h:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) = vsum
                (complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((1..2) CROSS
                (1..2)))) (\k. Cx((\k:(B->complex)#num#num#num. if SND(SND(SND
                k)) = 1 then Re(((h:((B->complex)->complex)^2^2) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else
                Im(((h:((B->complex)->complex)^2^2) $FST(SND k) $FST(SND(SND
                k))) (FST k)) / &2) k) * vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((z:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) :((B->complex)->complex)^2^2)
                $i$j) e)) :((B->complex)->complex)^2^2)) (at (lift(&0))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k:(B->complex)#num#num#num. k IN complex_embeddings (l:B ring)
      CROSS ((1..2) CROSS ((1..2) CROSS (1..2))) ==> FST k IN complex_embeddings
          l` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN
      (complex_embeddings (l:B ring))
     ==> vsum (complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((1..2) CROSS
         (1..2)))) (\k. Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1
             then Re(((h:((B->complex)->complex)^2^2) $FST(SND k) $FST(SND(SND
                k))) (FST k)) / &2 else Im(((h:((B->complex)->complex)^2^2)
                $FST(SND k) $FST(SND(SND k))) (FST k)) / &2) k) *
                ((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2)) k) $i$j) g) =
                ((h:((B->complex)->complex)^2^2) $i$j) g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:((B->complex)->complex)^2^2`; `((lambda i j.
        RESTRICTION (complex_embeddings (l:B ring)) (\g. vsum ({}) (\k.
            Cx((a0:C->real) k) * (((b0:C->((B->complex)->complex)^2^2) k) $i$j)
                g))) :((B->complex)->complex)^2^2)`; `i:num`; `j:num`;
                `g:B->complex`] ident531) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC carW535 THEN REWRITE_TAC[FINITE_EMPTY;
         NOT_IN_EMPTY];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION; VSUM_CLAUSES;
        COMPLEX_VEC_0;
                 COMPLEX_ADD_LID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION; VSUM_CLAUSES;
        COMPLEX_VEC_0;
                 COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `vector_derivative (\t:real^1.
      (q:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
          (complex_embeddings (l:B ring)) (\e. ((z:((B->complex)->complex)^2^2)
              $i$j) e + Cx(drop t) * ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. vsum ((complex_embeddings
                (l:B ring) CROSS ((1..2) CROSS ((1..2) CROSS (1..2))))) (\k.
                Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1 then
                Re(((h:((B->complex)->complex)^2^2) $FST(SND k) $FST(SND(SND
                k))) (FST k)) / &2 else Im(((h:((B->complex)->complex)^2^2)
                $FST(SND k) $FST(SND(SND k))) (FST k)) / &2) k) *
                (((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) $i$j) g)))
                :((B->complex)->complex)^2^2) :((B->complex)->complex)^2^2)
                $i$j) e)) :((B->complex)->complex)^2^2)) (at (lift(&0)))` THEN
                CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION];
    MATCH_MP_TAC lin535 THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(BETA_RULE mcar531) THEN ASM_SIMP_TAC[]])
        in
  let dvsum536 = prove
 (`!(d:(A->complex)->bool).
     (\x. Cx(&0)) IN d /\ (!f g. f IN d /\ g IN d ==> (\x. f x + g x) IN d)
     ==> !(fk:C->A->complex) (kk:C->bool). FINITE kk /\ (!k. k IN kk ==> fk k IN
         d)
         ==> (\y. vsum kk (\k. fk k y)) IN d`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add")) THEN
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX])
      in
  let invc539 = prove
 (`!(l:B ring). continuous_map
     (general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l)
        :(((B->complex)->complex)^2^2)topology,
      general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l)
        :(((B->complex)->complex)^2^2)topology)
     (\y:((B->complex)->complex)^2^2. ring_matrix_inv (infinite_adele_ring (l:B
         ring)) y)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (infinite_adele_ring (l:B ring))
       :(((B->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (l:B ring))
        (infinite_adele_topology l)
        :(((B->complex)->complex)^2^2)topology`;
    `general_linear_topology (infinite_adele_ring (l:B ring))
        (infinite_adele_topology l)
        :(((B->complex)->complex)^2^2)topology`;
    `\y:((B->complex)->complex)^2^2. y`] CONTINUOUS_MAP_GROUP_INV) THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID; GENERAL_LINEAR_GROUP] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(ISPEC `l:B ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring];
    REWRITE_TAC[ETA_AX]]) in
  let cnjd535 = prove
 (`!(f:real^1->complex) (f':complex) (a:real^1).
     (f has_vector_derivative f') (at a)
     ==> ((\t:real^1. cnj(f t)) has_vector_derivative cnj f') (at a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:real^1. drop x % cnj(f':complex)) = cnj o (\x:real^1. drop x
      % f')`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_CMUL; CNJ_MUL; CNJ_CX]; ALL_TAC] THEN
  SUBGOAL_THEN `(\t:real^1. cnj((f:real^1->complex) t)) = cnj o f` SUBST1_TAC
      THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_CNJ]) in
  let lam0535 = prove
 (`!(l:B ring) (y:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2).
     y IN group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
         ==> ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop (lift(&0))) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. (y:((B->complex)->complex)^2^2) $i$j IN
      ring_carrier(infinite_adele_ring (l:B ring))` MP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_COMPONENT_IN_CARRIER THEN
    ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL; IN_UNIV] THEN DISCH_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; LIFT_DROP; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID] THEN
  X_GEN_TAC `e:B->complex` THEN COND_CASES_TAC THEN ASM_MESON_TAC[]) in
  let term535 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
     (c:((B->complex)->complex)^2^2->complex) (x:((B->complex)->complex)^2^2)
         (u:((B->complex)->complex)^2^2).
     number_field l /\ x IN
         group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) /\
     (!u:((B->complex)->complex)^2^2. (!i j. u$i$j IN
         ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
               ==> (\t:real^1. q ((lambda i j. RESTRICTION (complex_embeddings
                (l:B ring)) (\e. ((y:((B->complex)->complex)^2^2) $i$j) e +
                Cx(drop t) * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     (\t:real^1. c ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
         (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
             ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0)))
     ==> ((\t:real^1. c ((lambda i j. RESTRICTION (complex_embeddings (l:B
         ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
             ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) * cnj(q (ring_matrix_inv
                (infinite_adele_ring (l:B ring)) ((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) has_vector_derivative
          (c x * cnj(vector_derivative (\t:real^1.
              (q:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e. (((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) :((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop t) * ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) +
                vector_derivative (\t:real^1.
                (c:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) * cnj(q
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))))) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                 `\t:real^1. (c:((B->complex)->complex)^2^2->complex) ((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)`;
                 `\t:real^1. cnj((q:((B->complex)->complex)^2^2->complex)
                (ring_matrix_inv (infinite_adele_ring (l:B ring)) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))`;
                 `vector_derivative (\t:real^1.
                (c:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))`;
                `cnj(vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                (((ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) :((B->complex)->complex)^2^2)
                $i$j) e + Cx(drop t) * ((((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)
                :((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))))`; `lift(&0)`]
                HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS];
      MATCH_MP_TAC cnjd535 THEN MATCH_MP_TAC invch535 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[lam0535]) in
  let dgG539 = prove
 (`!(l:B ring) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (d0:(((B->complex)->complex)^2^2->complex)->bool)
         (d:(((B->complex)->complex)^2^2->complex)->bool)
             (c:((B->complex)->complex)^2^2->complex)
                (q:((B->complex)->complex)^2^2->complex).
  number_field l /\ (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\ (!f g. f
      IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\ (!f. f IN S ==> (\x.
      cnj(f x)) IN S) /\
  (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
      (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))) ==>
          g x = f x) ==> g IN S) /\
  (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings (l:B
      ring) ==>
     (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv (infinite_adele_ring
         (l:B ring)) y) $a$b) e) IN S) /\
  (!ff:((B->complex)->complex)^2^2->complex. ff IN S ==>
      continuous_map(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology (l:B ring))
              :(((B->complex)->complex)^2^2)topology,euclidean) ff /\
     (!u:((B->complex)->complex)^2^2. (!i j. (u:((B->complex)->complex)^2^2)
         $i$j IN ring_carrier(infinite_adele_ring (l:B ring))) ==>
             (!x:((B->complex)->complex)^2^2. x IN
                topspace(general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology) ==>
        (\t:real^1. ff ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
            (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
        (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1. ff
            ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) IN S)) /\
  (!ff:((B->complex)->complex)^2^2->complex. ff IN d0 ==>
      continuous_map(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology (l:B ring))
              :(((B->complex)->complex)^2^2)topology,euclidean) ff /\
     (!u:((B->complex)->complex)^2^2. (!i j. (u:((B->complex)->complex)^2^2)
         $i$j IN ring_carrier(infinite_adele_ring (l:B ring))) ==>
             (!x:((B->complex)->complex)^2^2. x IN
                topspace(general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology) ==>
        (\t:real^1. ff ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
            (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
        (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1. ff
            ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) IN d0)) /\
  (\x:((B->complex)->complex)^2^2. Cx(&0)) IN d /\ (!f g. f IN d /\ g IN d ==>
      (\x. f x + g x) IN d) /\
  (!f g. f IN d /\ (!x. x IN topspace(general_linear_topology
      (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))) ==>
          g x = f x) ==> g IN d) /\
  (!c q. c IN S /\ q IN d0 ==> (\y:((B->complex)->complex)^2^2.
      (c:((B->complex)->complex)^2^2->complex) y *
          cnj((q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
              (infinite_adele_ring (l:B ring)) y))) IN d) /\ c IN S /\ q IN d0
  ==> continuous_map(general_linear_topology (infinite_adele_ring (l:B ring))
      (infinite_adele_topology (l:B ring))
          :(((B->complex)->complex)^2^2)topology,euclidean)
              (\y:((B->complex)->complex)^2^2.
                (c:((B->complex)->complex)^2^2->complex) y *
                cnj((q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y))) /\
  (!u:((B->complex)->complex)^2^2. (!i j. (u:((B->complex)->complex)^2^2) $i$j
      IN ring_carrier(infinite_adele_ring (l:B ring))) ==>
          (!x:((B->complex)->complex)^2^2. x IN topspace(general_linear_topology
              (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B
                ring)) :(((B->complex)->complex)^2^2)topology) ==> (\t:real^1.
                (c:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) *
                cnj((q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
                (infinite_adele_ring (l:B ring)) ((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) differentiable (at (lift(&0))))
                /\
     (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
         (c:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
             (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) *
                cnj((q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
                (infinite_adele_ring (l:B ring)) ((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) (at (lift(&0)))) IN d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s
      t)
    (zip ["nf"; "sc"; "sa"; "sm"; "sj"; "se"; "si"; "sP"; "dP"; "d0z"; "dadd";
        "dag"; "dgen"; "cS"; "qd"] (CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC cmul539 THEN CONJ_TAC THENL
     [USE_THEN "sP" (MP_TAC o SPEC `c:((B->complex)->complex)^2^2->complex`)
         THEN USE_THEN "cS" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN
      SUBGOAL_THEN `(\y:((B->complex)->complex)^2^2.
          (q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
              (infinite_adele_ring (l:B ring)) y)) = q o (\y. ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y)` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
          `general_linear_topology (infinite_adele_ring (l:B ring))
              (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology` THEN
                REWRITE_TAC[invc539] THEN
      USE_THEN "dP" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`)
          THEN USE_THEN "qd" (fun th -> SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!u:((B->complex)->complex)^2^2. (!i j.
      (u:((B->complex)->complex)^2^2) $i$j IN ring_carrier(infinite_adele_ring
          (l:B ring))) ==> (!y:((B->complex)->complex)^2^2. y IN
              group_carrier(general_linear_group(infinite_adele_ring (l:B
                ring))) ==> (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
                ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
   continuous_map ((general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology (l:B ring))),euclidean)
           (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
               (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((y:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))))` ASSUME_TAC
                THENL
   [X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN USE_THEN "dP"
       (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
    USE_THEN "qd" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(MP_TAC o SPEC
        `u:((B->complex)->complex)^2^2` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN STRIP_TAC THEN
        CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dP" (MP_TAC o SPEC `\x:((B->complex)->complex)^2^2.
          vector_derivative (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
              ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o
          CONJUNCT1)]];
    ALL_TAC] THEN X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!x:((B->complex)->complex)^2^2. x IN
      group_carrier(general_linear_group(infinite_adele_ring (l:B ring))) ==>
          (\t:real^1. (c:((B->complex)->complex)^2^2->complex) ((lambda i j.
              RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
    (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
        (c:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
            (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) IN S`
                STRIP_ASSUME_TAC THENL
   [USE_THEN "sP" (MP_TAC o SPEC `c:((B->complex)->complex)^2^2->complex`) THEN
       USE_THEN "cS" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `u:((B->complex)->complex)^2^2` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN X_GEN_TAC
       `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`;
        `c:((B->complex)->complex)^2^2->complex`;
            `x:((B->complex)->complex)^2^2`; `u:((B->complex)->complex)^2^2`]
                term535) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN SMT_TAC[hvd537];
    ALL_TAC] THEN
  USE_THEN "dag" MATCH_MP_TAC THEN EXISTS_TAC `\x:((B->complex)->complex)^2^2.
      vsum (complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((1..2) CROSS
          (1..2)))) (\k. ((c:((B->complex)->complex)^2^2->complex) x *
              Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1 then
                Re(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else Im(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k)) * cnj(vector_derivative
                (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                (((ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) $i$j) e + Cx(drop t) *
                (((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) :((B->complex)->complex)^2^2))
                $i$j) e)) :((B->complex)->complex)^2^2)) (at (lift(&0))))) +
                vector_derivative (\t:real^1.
                (c:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) *
                cnj((q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)))` THEN CONJ_TAC THENL
   [CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
    USE_THEN "dadd" (MATCH_MP_TAC o BETA_RULE o SPECL
        [`\x:((B->complex)->complex)^2^2. vsum (complex_embeddings (l:B ring)
            CROSS ((1..2) CROSS ((1..2) CROSS (1..2)))) (\k.
                ((c:((B->complex)->complex)^2^2->complex) x *
                Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1 then
                Re(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else Im(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k)) * cnj(vector_derivative
                (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                (((ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) $i$j) e + Cx(drop t) *
                (((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) :((B->complex)->complex)^2^2))
                $i$j) e)) :((B->complex)->complex)^2^2)) (at (lift(&0)))))`;
                `\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (c:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0))) *
                cnj((q:((B->complex)->complex)^2^2->complex) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)))`]) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `(d:(((B->complex)->complex)^2^2->complex)->bool)` (INST_TYPE
         [`:(B->complex)#num#num#num`, `:C`] dvsum536)) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [USE_THEN "d0z" ACCEPT_TAC; USE_THEN "dadd"
          ACCEPT_TAC]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o ISPECL [`\(k:(B->complex)#num#num#num)
          (x:((B->complex)->complex)^2^2).
              ((c:((B->complex)->complex)^2^2->complex) x *
                Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1 then
                Re(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else Im(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k)) * cnj(vector_derivative
                (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                (((ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) $i$j) e + Cx(drop t) *
                (((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) :((B->complex)->complex)^2^2))
                $i$j) e)) :((B->complex)->complex)^2^2)) (at (lift(&0))))`;
                `(complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((1..2)
                CROSS (1..2))))`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG;
           FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
        X_GEN_TAC `k:(B->complex)#num#num#num` THEN DISCH_TAC THEN
        USE_THEN "dgen" (MP_TAC o BETA_RULE o ISPECL
            [`\x:((B->complex)->complex)^2^2.
                (c:((B->complex)->complex)^2^2->complex) x *
                Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1 then
                Re(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else Im(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k)`;
                `\z:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((z:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                (((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                (RESTRICTION (complex_embeddings l) (\g:B->complex. (if (FST k)
                = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (ring_carrier l)
                (cnj o (FST k)) = g then Cx(&1) else Cx(&0)))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. ii * ((if (FST k) = g
                then Cx(&1) else Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj
                o (FST k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION
                (complex_embeddings l) (\g:B->complex. Cx(&0))))
                :((B->complex)->complex)^2^2) k) :((B->complex)->complex)^2^2))
                $i$j) e)) :((B->complex)->complex)^2^2)) (at (lift(&0)))`]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "sm" (MATCH_MP_TAC o BETA_RULE o SPECL
               [`c:((B->complex)->complex)^2^2->complex`;
                `\x:((B->complex)->complex)^2^2.
                Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k)) = 1 then
                Re(((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
                (\g. --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2 else Im(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\g.
                --((((ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_mul (infinite_adele_ring (l:B ring))
                (ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)) $FST(SND k)
                $FST(SND(SND k))) (FST k)) / &2) k)`]) THEN
            CONJ_TAC THENL [USE_THEN "cS" ACCEPT_TAC; ALL_TAC] THEN
            MP_TAC(ISPECL [`l:B ring`;
                `S:(((B->complex)->complex)^2^2->complex)->bool`;
                `u:((B->complex)->complex)^2^2`; `k:(B->complex)#num#num#num`]
                aS539) THEN
            ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)
                THEN ASM_MESON_TAC[];
                            CONV_TAC(REDEPTH_CONV BETA_CONV) THEN DISCH_THEN
                ACCEPT_TAC];
            USE_THEN "dP" (MP_TAC o SPEC
                `q:((B->complex)->complex)^2^2->complex`) THEN USE_THEN "qd"
                (fun th -> REWRITE_TAC[th]) THEN
            DISCH_THEN(MP_TAC o SPEC `(((\k:(B->complex)#num#num#num. (lambda i
                j. if i = FST(SND k) /\ j = FST(SND(SND k)) then (if SND(SND(SND
                k)) = 1 then (RESTRICTION (complex_embeddings l) (\g:B->complex.
                (if (FST k) = g then Cx(&1) else Cx(&0)) + (if RESTRICTION
                (ring_carrier l) (cnj o (FST k)) = g then Cx(&1) else Cx(&0))))
                else (RESTRICTION (complex_embeddings l) (\g:B->complex. ii *
                ((if (FST k) = g then Cx(&1) else Cx(&0)) - (if RESTRICTION
                (ring_carrier l) (cnj o (FST k)) = g then Cx(&1) else
                Cx(&0)))))) else (RESTRICTION (complex_embeddings l)
                (\g:B->complex. Cx(&0)))) :((B->complex)->complex)^2^2) k)
                :((B->complex)->complex)^2^2)` o CONJUNCT2) THEN ANTS_TAC THENL
             [CONV_TAC(REDEPTH_CONV BETA_CONV) THEN REPEAT GEN_TAC THEN
                MATCH_MP_TAC(BETA_RULE mcar531) THEN
               CONJ_TAC THENL [USE_THEN "nf" ACCEPT_TAC; UNDISCH_TAC `k IN
                (complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((1..2) CROSS
                (1..2))))` THEN
               SPEC_TAC(`k:(B->complex)#num#num#num`,
                `k:(B->complex)#num#num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM;
                IN_CROSS] THEN SIMP_TAC[]];
              CONV_TAC(REDEPTH_CONV BETA_CONV) THEN SIMP_TAC[]]];
          CONV_TAC(REDEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC];
        CONV_TAC(REDEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC];
      USE_THEN "dgen" (MP_TAC o BETA_RULE o ISPECL
          [`\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
              (c:((B->complex)->complex)^2^2->complex) ((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))`;
                `q:((B->complex)->complex)^2^2->complex`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          CONV_TAC(REDEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC]];
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN X_GEN_TAC
        `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
            CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
    MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`;
        `c:((B->complex)->complex)^2^2->complex`;
            `x:((B->complex)->complex)^2^2`; `u:((B->complex)->complex)^2^2`]
                term535) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP VECTOR_DERIVATIVE_AT th]) THEN
    MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`;
        `(ring_matrix_inv (infinite_adele_ring (l:B ring))
            (x:((B->complex)->complex)^2^2))`; `((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\g. --((((ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_mul
                (infinite_adele_ring (l:B ring)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))
                (u:((B->complex)->complex)^2^2)) (ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2))) :((B->complex)->complex)^2^2)
                $i$j) g))) :((B->complex)->complex)^2^2)`] dspan535) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC glinv539 THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC negcar535 THEN SIMP_TAC[RING_MATRIX_COMPONENT_IN_CARRIER;
            RING_MATRIX_MUL]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC(REDEPTH_CONV BETA_CONV)
        THEN
    SUBGOAL_THEN `FINITE (complex_embeddings (l:B ring) CROSS ((1..2) CROSS
        ((1..2) CROSS (1..2))))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS];
         ALL_TAC] THEN
    ASM_SIMP_TAC[CNJ_VSUM] THEN
    ASM_SIMP_TAC[CNJ_MUL; CNJ_CX; GSYM VSUM_COMPLEX_LMUL; COMPLEX_MUL_ASSOC]])
        in
  let dline536 =
  let hvd = prove
   (`!(f:real^1->complex) f' a. (f has_vector_derivative f') (at a)
       ==> f differentiable (at a) /\ vector_derivative f (at a) = f'`,
    MESON_TAC[VECTOR_DERIVATIVE_AT; differentiable; has_vector_derivative]) in
  prove
 (`(!f g:real^1->complex.
      f differentiable (at (lift(&0))) /\ g differentiable (at (lift(&0)))
      ==> (\t. f t + g t) differentiable (at (lift(&0))) /\
          vector_derivative (\t. f t + g t) (at (lift(&0))) =
          vector_derivative f (at (lift(&0))) + vector_derivative g (at
              (lift(&0)))) /\
   (!f g:real^1->complex.
      f differentiable (at (lift(&0))) /\ g differentiable (at (lift(&0)))
      ==> (\t. f t * g t) differentiable (at (lift(&0))) /\
          vector_derivative (\t. f t * g t) (at (lift(&0))) =
          f(lift(&0)) * vector_derivative g (at (lift(&0))) +
          vector_derivative f (at (lift(&0))) * g(lift(&0))) /\
   (!f:real^1->complex.
      f differentiable (at (lift(&0)))
      ==> (\t. cnj(f t)) differentiable (at (lift(&0))) /\
          vector_derivative (\t. cnj(f t)) (at (lift(&0))) =
          cnj(vector_derivative f (at (lift(&0))))) /\
   (!(f:real^1->complex) (g:real^1->complex) (d:real).
      &0 < d /\ (!t. abs(drop t) < d ==> g t = f t) /\ f differentiable (at
          (lift(&0)))
      ==> g differentiable (at (lift(&0))) /\
          vector_derivative g (at (lift(&0))) = vector_derivative f (at
              (lift(&0))))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC hvd THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[GSYM
       VECTOR_DERIVATIVE_WORKS];
    MP_TAC(ISPECL [`( * ) :complex->complex->complex`; `f:real^1->complex`;
        `g:real^1->complex`;
                   `vector_derivative (f:real^1->complex) (at (lift(&0)))`;
                   `vector_derivative (g:real^1->complex) (at (lift(&0)))`;
                `lift(&0)`]
                  HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; GSYM VECTOR_DERIVATIVE_WORKS];
    MATCH_MP_TAC cnjd535 THEN ASM_REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`f:real^1->complex`; `d:real`] THEN
    ASM_REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS; DIST_REAL; GSYM drop;
        LIFT_DROP; DROP_SUB] THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN ASM_MESON_TAC[]]) in
  let dgen536 = prove
 (`!(top:A topology) (lnf:A->V->real->A) (U:V->bool) (G1:(A->complex)->bool)
     (d:(A->complex)->bool).
  d = INTERS {tt | (\x:A. Cx(&0)) IN tt /\ (!g. g IN G1 ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\
  (!f g. f IN tt /\ (!x. x IN topspace top ==> g x = f x) ==> g IN tt)} /\
  (!x u. x IN topspace top /\ U u ==> lnf x u (&0) = x) /\
  (!x u. x IN topspace top /\ U u ==> ?r. &0 < r /\ !t. abs t < r ==> lnf x u t
      IN topspace top) /\
  (!g. g IN G1 ==> continuous_map(top:A topology,euclidean) (g:A->complex) /\
      (!u:V. (U:V->bool) u ==> (!x:A. x IN topspace top ==> (\t:real^1.
          (g:A->complex) ((lnf:A->V->real->A) x u (drop t))) differentiable (at
              (lift(&0)))) /\ (\x:A. vector_derivative (\t:real^1.
                (g:A->complex) ((lnf:A->V->real->A) x u (drop t))) (at
                (lift(&0)))) IN (d:(A->complex)->bool)))
  ==> !ff. ff IN d ==> continuous_map(top:A topology,euclidean) (ff:A->complex)
      /\ (!u:V. (U:V->bool) u ==> (!x:A. x IN topspace top ==> (\t:real^1.
          (ff:A->complex) ((lnf:A->V->real->A) x u (drop t))) differentiable (at
              (lift(&0)))) /\ (\x:A. vector_derivative (\t:real^1.
                (ff:A->complex) ((lnf:A->V->real->A) x u (drop t))) (at
                (lift(&0)))) IN (d:(A->complex)->bool))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sdef")
    (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
        (LABEL_TAC "h3")))) THEN
  SUBGOAL_THEN `(\x:A. Cx(&0)) IN d /\ (!g. g IN G1 ==> g IN d) /\
  (!f g. f IN d /\ g IN d ==> (\x. f x + g x) IN d) /\
  (!f g. f IN d /\ (!x. x IN topspace top ==> g x = f x) ==> g IN d)`
  (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t) (zip ["c0";"cg";"ca";"ce"]
      (CONJUNCTS th))) THENL
   [USE_THEN "sdef" SUBST1_TAC THEN REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
       REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN(fun c -> ACCEPT_TAC(el 0 (CONJUNCTS c)));
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `tt:(A->complex)->bool` THEN
          DISCH_THEN(fun c -> MATCH_MP_TAC(el 1 (CONJUNCTS c))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 2 (CONJUNCTS c)) THEN CONJ_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c);
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 3 (CONJUNCTS c)) THEN EXISTS_TAC
          `f:A->complex` THEN
        CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c;
            FIRST_ASSUM ACCEPT_TAC])];
    ALL_TAC] THEN
  REMOVE_THEN "sdef" (fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o
      RAND_CONV) [th]) THEN
  REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN X_GEN_TAC `ff:A->complex` THEN
  DISCH_THEN(MP_TAC o SPEC `{h:A->complex | h IN d /\ continuous_map(top:A
      topology,euclidean) (h:A->complex) /\ (!u:V. (U:V->bool) u ==> (!x:A. x IN
          topspace top ==> (\t:real^1. (h:A->complex) ((lnf:A->V->real->A) x u
              (drop t))) differentiable (at (lift(&0)))) /\ (\x:A.
                vector_derivative (\t:real^1. (h:A->complex)
                ((lnf:A->V->real->A) x u (drop t))) (at (lift(&0)))) IN
                (d:(A->complex)->bool))}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
      DIFFERENTIABLE_CONST; VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0]; ALL_TAC]
          THEN
  REPEAT CONJ_TAC THENL
   [
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "h3" (fun th -> ASM_SIMP_TAC[th])];
    MAP_EVERY X_GEN_TAC [`f:A->complex`; `g:A->complex`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
            ASSUME_TAC (LABEL_TAC "df")))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
          "dg")))) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_VECTOR_ADD] THEN
    X_GEN_TAC `u:V` THEN DISCH_TAC THEN
    REMOVE_THEN "df" (MP_TAC o SPEC `u:V`) THEN REMOVE_THEN "dg" (MP_TAC o SPEC
        `u:V`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg1") (LABEL_TAC "dg2")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "df1") (LABEL_TAC "df2")) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`;
          `\t:real^1. (g:A->complex)(lnf (x:A) (u:V) (drop t))`] (el 0
              (CONJUNCTS dline536))) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `\x:A.
          vector_derivative (\t:real^1. (f:A->complex)(lnf x (u:V) (drop t)))
              (at (lift(&0))) + vector_derivative (\t:real^1. (g:A->complex)(lnf
                x u (drop t))) (at (lift(&0)))` THEN CONJ_TAC THENL
       [USE_THEN "ca" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`;
            `\t:real^1. (g:A->complex)(lnf (x:A) (u:V) (drop t))`] (el 0
                (CONJUNCTS dline536))) THEN
        ASM_SIMP_TAC[LIFT_DROP]]];
    MAP_EVERY X_GEN_TAC [`f:A->complex`; `g:A->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        ASSUME_TAC (LABEL_TAC "df")))
      (LABEL_TAC "eq")) THEN
    CONJ_TAC THENL [USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `f:A->complex`
        THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "eq" ACCEPT_TAC];
          ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC
        `f:A->complex` THEN
      CONJ_TAC THENL [USE_THEN "eq" (fun th -> SIMP_TAC[th]); FIRST_ASSUM
          ACCEPT_TAC]; ALL_TAC] THEN
    X_GEN_TAC `u:V` THEN DISCH_TAC THEN REMOVE_THEN "df" (MP_TAC o SPEC `u:V`)
        THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "df1") (LABEL_TAC "df2")) THEN
    SUBGOAL_THEN `!x:A. x IN topspace top ==> (\t:real^1. (g:A->complex)(lnf x
        (u:V) (drop t))) differentiable (at (lift(&0))) /\
       vector_derivative (\t:real^1. (g:A->complex)(lnf x (u:V) (drop t))) (at
           (lift(&0))) = vector_derivative (\t:real^1. (f:A->complex)(lnf x
               (u:V) (drop t))) (at (lift(&0)))` (LABEL_TAC "gx") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "h2" (MP_TAC o SPECL [`x:A`; `u:V`]) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS dline536)) THEN EXISTS_TAC `r:real` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `\x:A. vector_derivative
        (\t:real^1. (f:A->complex)(lnf x (u:V) (drop t))) (at (lift(&0)))` THEN
            ASM_SIMP_TAC[]]) in
  let hlin536 = prove
 (`!(l:B ring). number_field l ==>
   (!(x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2). x IN
       topspace(general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology l)) /\ (!i j.
               (u:((B->complex)->complex)^2^2) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))) ==> ((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx (&0) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) = x) /\
   (!(x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2). x IN
       topspace(general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology l)) /\ (!i j.
               (u:((B->complex)->complex)^2^2) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))) ==>
      ?r. &0 < r /\ !t. abs t < r ==> ((lambda i j. RESTRICTION
          (complex_embeddings (l:B ring)) (\e. ((x:((B->complex)->complex)^2^2)
              $i$j) e + Cx t * ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2) IN
                topspace(general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
       `u:((B->complex)->complex)^2^2`] lam0535) THEN
           ASM_REWRITE_TAC[LIFT_DROP];
    MP_TAC(ISPECL [`l:B ring`; `topspace((general_linear_topology
        (infinite_adele_ring (l:B ring)) (infinite_adele_topology l))
            :(((B->complex)->complex)^2^2)topology)`;
                `x:((B->complex)->complex)^2^2`;
                `u:((B->complex)->complex)^2^2`;
                `u:((B->complex)->complex)^2^2`] near534) THEN
    ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `r:real`
        THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `&0:real`]) THEN
        ASM_REWRITE_TAC[REAL_ABS_0; REAL_ABS_POS] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FUN_EQ_THM; RESTRICTION] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO;
        COMPLEX_ADD_RID]]) in
  let ginvc536 = prove
 (`!(l:B ring) i j (e:B->complex).
     number_field l /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN
         complex_embeddings l
     ==> continuous_map (general_linear_topology (infinite_adele_ring (l:B
         ring)) (infinite_adele_topology l)
             :(((B->complex)->complex)^2^2)topology, euclidean)
                (\y:((B->complex)->complex)^2^2. (y$i$j) e) /\
         continuous_map (general_linear_topology (infinite_adele_ring (l:B
             ring)) (infinite_adele_topology l)
                :(((B->complex)->complex)^2^2)topology, euclidean)
           (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
               (infinite_adele_ring (l:B ring)) y) $i$j) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring (l:B ring)`; `infinite_adele_topology (l:B
      ring)`; `i:num`; `j:num`]
    (INST_TYPE [`:2`, `:N`; `:(B->complex)->complex`, `:A`]
        CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE; DIMINDEX_2] THEN
      STRIP_TAC THENL
   [
    SUBGOAL_THEN `(\y:((B->complex)->complex)^2^2. (y$i$j) (e:B->complex)) =
        (\z:(B->complex)->complex. z e) o (\y:((B->complex)->complex)^2^2.
            y$i$j)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `infinite_adele_topology
        (l:B ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL];
    SUBGOAL_THEN `(\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
        (infinite_adele_ring (l:B ring)) y) $i$j) (e:B->complex)) =
            (\z:(B->complex)->complex. z e) o (\y:((B->complex)->complex)^2^2.
                (ring_matrix_inv (infinite_adele_ring (l:B ring)) y) $i$j)`
                SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `infinite_adele_topology
        (l:B ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL]]) in
  let scls536 = prove
 (`!(top:A topology) (G0:(A->complex)->bool) (S:(A->complex)->bool).
  S = INTERS {tt | (!c. (\x:A. c) IN tt) /\ (!g. g IN G0 ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x * g x) IN tt) /\
  (!f. f IN tt ==> (\x. cnj(f x)) IN tt) /\
  (!f g. f IN tt /\ (!x. x IN topspace top ==> g x = f x) ==> g IN tt)}
  ==> (!c. (\x:A. c) IN S) /\ (!g. g IN G0 ==> g IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
  (!f. f IN S ==> (\x. cnj(f x)) IN S) /\
  (!f g. f IN S /\ (!x. x IN topspace top ==> g x = f x) ==> g IN S)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTERS;
      IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(fun c -> MATCH_ACCEPT_TAC(el 0 (CONJUNCTS
         c)));
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `tt:(A->complex)->bool` THEN
          DISCH_THEN(fun c -> MATCH_MP_TAC(el 1 (CONJUNCTS c))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 2 (CONJUNCTS c)) THEN CONJ_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c);
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 3 (CONJUNCTS c)) THEN CONJ_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c);
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 4 (CONJUNCTS c)) THEN FIRST_X_ASSUM
          MATCH_MP_TAC THEN ACCEPT_TAC c);
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 5 (CONJUNCTS c)) THEN EXISTS_TAC
          `f:A->complex` THEN
        CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c;
            FIRST_ASSUM ACCEPT_TAC])]) in
  let sgen536 = prove
 (`!(top:A topology) (lnf:A->V->real->A) (U:V->bool) (G0:(A->complex)->bool)
     (S:(A->complex)->bool).
  S = INTERS {tt | (!c. (\x:A. c) IN tt) /\ (!g. g IN G0 ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x * g x) IN tt) /\
  (!f. f IN tt ==> (\x. cnj(f x)) IN tt) /\
  (!f g. f IN tt /\ (!x. x IN topspace top ==> g x = f x) ==> g IN tt)} /\
  (!x u. x IN topspace top /\ U u ==> lnf x u (&0) = x) /\
  (!x u. x IN topspace top /\ U u ==> ?d. &0 < d /\ !t. abs t < d ==> lnf x u t
      IN topspace top) /\
  (!g. g IN G0 ==> continuous_map(top:A topology,euclidean) (g:A->complex) /\
      (!u:V. (U:V->bool) u ==> (!x:A. x IN topspace top ==> (\t:real^1.
          (g:A->complex) ((lnf:A->V->real->A) x u (drop t))) differentiable (at
              (lift(&0)))) /\ (\x:A. vector_derivative (\t:real^1.
                (g:A->complex) ((lnf:A->V->real->A) x u (drop t))) (at
                (lift(&0)))) IN (S:(A->complex)->bool)))
  ==> !ff. ff IN S ==> continuous_map(top:A topology,euclidean) (ff:A->complex)
      /\ (!u:V. (U:V->bool) u ==> (!x:A. x IN topspace top ==> (\t:real^1.
          (ff:A->complex) ((lnf:A->V->real->A) x u (drop t))) differentiable (at
              (lift(&0)))) /\ (\x:A. vector_derivative (\t:real^1.
                (ff:A->complex) ((lnf:A->V->real->A) x u (drop t))) (at
                (lift(&0)))) IN (S:(A->complex)->bool))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sdef")
    (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
        (LABEL_TAC "h3")))) THEN
  SUBGOAL_THEN `(!c. (\x:A. c) IN S) /\ (!g. g IN G0 ==> g IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
  (!f. f IN S ==> (\x. cnj(f x)) IN S) /\
  (!f g. f IN S /\ (!x. x IN topspace top ==> g x = f x) ==> g IN S)`
  (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t) (zip
      ["cc";"cg";"ca";"cm";"cj";"ce"] (CONJUNCTS th))) THENL
   [USE_THEN "sdef" SUBST1_TAC THEN REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(fun c -> MATCH_ACCEPT_TAC(el 0 (CONJUNCTS
         c)));
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `tt:(A->complex)->bool` THEN
          DISCH_THEN(fun c -> MATCH_MP_TAC(el 1 (CONJUNCTS c))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 2 (CONJUNCTS c)) THEN CONJ_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c);
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 3 (CONJUNCTS c)) THEN CONJ_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c);
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 4 (CONJUNCTS c)) THEN FIRST_X_ASSUM
          MATCH_MP_TAC THEN ACCEPT_TAC c);
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC
          `tt:(A->complex)->bool` THEN
      DISCH_THEN(fun c -> MATCH_MP_TAC(el 5 (CONJUNCTS c)) THEN EXISTS_TAC
          `f:A->complex` THEN
        CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC c;
            FIRST_ASSUM ACCEPT_TAC])]; ALL_TAC] THEN
  REMOVE_THEN "sdef" (fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o
      RAND_CONV) [th]) THEN
  REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN X_GEN_TAC `ff:A->complex` THEN
  DISCH_THEN(MP_TAC o SPEC `{h:A->complex | h IN S /\ continuous_map(top:A
      topology,euclidean) (h:A->complex) /\ (!u:V. (U:V->bool) u ==> (!x:A. x IN
          topspace top ==> (\t:real^1. (h:A->complex) ((lnf:A->V->real->A) x u
              (drop t))) differentiable (at (lift(&0)))) /\ (\x:A.
                vector_derivative (\t:real^1. (h:A->complex)
                ((lnf:A->V->real->A) x u (drop t))) (at (lift(&0)))) IN
                (S:(A->complex)->bool))}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
       IN_UNIV;
      DIFFERENTIABLE_CONST; VECTOR_DERIVATIVE_CONST_AT];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "h3" (fun th -> ASM_SIMP_TAC[th])];
    MAP_EVERY X_GEN_TAC [`f:A->complex`; `g:A->complex`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
            ASSUME_TAC (LABEL_TAC "df")))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
          "dg")))) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_VECTOR_ADD] THEN
    X_GEN_TAC `u:V` THEN DISCH_TAC THEN
    REMOVE_THEN "df" (MP_TAC o SPEC `u:V`) THEN REMOVE_THEN "dg" (MP_TAC o SPEC
        `u:V`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg1") (LABEL_TAC "dg2")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "df1") (LABEL_TAC "df2")) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`;
          `\t:real^1. (g:A->complex)(lnf (x:A) (u:V) (drop t))`] (el 0
              (CONJUNCTS dline536))) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `\x:A.
          vector_derivative (\t:real^1. (f:A->complex)(lnf x (u:V) (drop t)))
              (at (lift(&0))) + vector_derivative (\t:real^1. (g:A->complex)(lnf
                x u (drop t))) (at (lift(&0)))` THEN CONJ_TAC THENL
       [USE_THEN "ca" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`;
            `\t:real^1. (g:A->complex)(lnf (x:A) (u:V) (drop t))`] (el 0
                (CONJUNCTS dline536))) THEN
        ASM_SIMP_TAC[LIFT_DROP]]];
    MAP_EVERY X_GEN_TAC [`f:A->complex`; `g:A->complex`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
            ASSUME_TAC (LABEL_TAC "df")))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
          "dg")))) THEN
    ASM_SIMP_TAC[cmul539] THEN
    X_GEN_TAC `u:V` THEN DISCH_TAC THEN
    REMOVE_THEN "df" (MP_TAC o SPEC `u:V`) THEN REMOVE_THEN "dg" (MP_TAC o SPEC
        `u:V`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg1") (LABEL_TAC "dg2")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "df1") (LABEL_TAC "df2")) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`;
          `\t:real^1. (g:A->complex)(lnf (x:A) (u:V) (drop t))`] (el 1
              (CONJUNCTS dline536))) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `\x:A.
          (f:A->complex) x * vector_derivative (\t:real^1. (g:A->complex)(lnf x
              (u:V) (drop t))) (at (lift(&0))) + vector_derivative (\t:real^1.
                f(lnf x u (drop t))) (at (lift(&0))) * g x` THEN CONJ_TAC THENL
       [USE_THEN "ca" MATCH_MP_TAC THEN CONJ_TAC THEN USE_THEN "cm" MATCH_MP_TAC
           THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`;
            `\t:real^1. (g:A->complex)(lnf (x:A) (u:V) (drop t))`] (el 1
                (CONJUNCTS dline536))) THEN
        ASM_SIMP_TAC[LIFT_DROP]]];
    X_GEN_TAC `f:A->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
        "df"))) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CNJ_EUCLIDEAN] THEN
    X_GEN_TAC `u:V` THEN DISCH_TAC THEN REMOVE_THEN "df" (MP_TAC o SPEC `u:V`)
        THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "df1") (LABEL_TAC "df2")) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`] (el
          2 (CONJUNCTS dline536))) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN USE_THEN "ce" MATCH_MP_TAC THEN
      EXISTS_TAC `\x:A. cnj(vector_derivative (\t:real^1. (f:A->complex)(lnf x
          (u:V) (drop t))) (at (lift(&0))))` THEN
      CONJ_TAC THENL
       [USE_THEN "cj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\t:real^1. (f:A->complex)(lnf (x:A) (u:V) (drop t))`]
            (el 2 (CONJUNCTS dline536))) THEN ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`f:A->complex`; `g:A->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        ASSUME_TAC (LABEL_TAC "df")))
      (LABEL_TAC "eq")) THEN
    CONJ_TAC THENL [USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `f:A->complex`
        THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "eq" ACCEPT_TAC];
          ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC
        `f:A->complex` THEN
      CONJ_TAC THENL [USE_THEN "eq" (fun th -> SIMP_TAC[th]); FIRST_ASSUM
          ACCEPT_TAC]; ALL_TAC] THEN
    X_GEN_TAC `u:V` THEN DISCH_TAC THEN REMOVE_THEN "df" (MP_TAC o SPEC `u:V`)
        THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "df1") (LABEL_TAC "df2")) THEN
    SUBGOAL_THEN `!x:A. x IN topspace top ==> (\t:real^1. (g:A->complex)(lnf x
        (u:V) (drop t))) differentiable (at (lift(&0))) /\
       vector_derivative (\t:real^1. (g:A->complex)(lnf x (u:V) (drop t))) (at
           (lift(&0))) = vector_derivative (\t:real^1. (f:A->complex)(lnf x
               (u:V) (drop t))) (at (lift(&0)))` (LABEL_TAC "gx") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "h2" (MP_TAC o SPECL [`x:A`; `u:V`]) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS dline536)) THEN EXISTS_TAC `d:real` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ce" MATCH_MP_TAC THEN EXISTS_TAC `\x:A. vector_derivative
        (\t:real^1. (f:A->complex)(lnf x (u:V) (drop t))) (at (lift(&0)))` THEN
            ASM_SIMP_TAC[]]) in
  let ccomp538 = prove
 (`!(top:A topology) (ff:A->real^N) (h:real^N->real^M) (s:real^N->bool).
     continuous_map(top,euclidean) ff /\ (!x. x IN topspace top ==> ff x IN s)
         /\ h continuous_on s
     ==> continuous_map(top,euclidean) (\x. h(ff x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. (h:real^N->real^M)(ff x)) = h o ff` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `subtopology euclidean
      (s:real^N->bool)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`h:real^N->real^M`; `s:real^N->bool`; `(:real^M)`]
        CONTINUOUS_MAP_EUCLIDEAN2) THEN
    ASM_REWRITE_TAC[SUBTOPOLOGY_UNIV; SUBSET_UNIV]]) in
  let dtc538 = prove
 (`!(l:B ring) (g:B->complex). number_field l /\ g IN complex_embeddings (l:B
     ring) ==> continuous_map(general_linear_topology (infinite_adele_ring (l:B
         ring)) (infinite_adele_topology (l:B ring))
             :(((B->complex)->complex)^2^2)topology,euclidean)
                (\y:((B->complex)->complex)^2^2.
                ((((y:((B->complex)->complex)^2^2)) $1$1) g *
                (((y:((B->complex)->complex)^2^2)) $2$2) g -
                (((y:((B->complex)->complex)^2^2)) $1$2) g *
                (((y:((B->complex)->complex)^2^2)) $2$1) g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                ==> continuous_map(general_linear_topology (infinite_adele_ring
                (l:B ring)) (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology,euclidean)
                (\y:((B->complex)->complex)^2^2. (y$i$j) (g:B->complex))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`l:B ring`; `i:num`; `j:num`;
       `g:B->complex`] ginvc536) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC cmul539 THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ARITH]) in
  let fin1537 = prove
 (`!k:A ring. number_field k
     ==> finite_idele_norm (ring_of_integers k)
         (ring_1(finite_adele_ring(ring_of_integers k))) = &1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  MATCH_MP_TAC(MESON[PRODUCT_CLAUSES] `s = {} ==> product s (f:(A->bool)->real)
      = &1`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN X_GEN_TAC `P:A->bool`
      THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      FINITE_ADELE_VALUATION_1) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN MESON_TAC[]) in
  let wnorm537 = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
     number_field k /\ (!i j. y$i$j IN ring_carrier(infinite_adele_ring k))
     ==> idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding k y)) =
         product (complex_embeddings k)
           (\g. norm((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g))`,
  REPEAT STRIP_TAC THEN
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
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_NEG_0; RING_ADD_RZERO; RING_0;
      RING_1;
               fin1537; REAL_MUL_RID; GSYM ring_sub] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; RING_1; fin1537; REAL_MUL_RID] THEN
  REWRITE_TAC[infinite_idele_norm] THEN MATCH_MP_TAC PRODUCT_EQ THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; INFINITE_ADELE_RING; RESTRICTION]) in
  let wrep537 = prove
 (`!(s:C->bool) (d:C->complex) (sgm:real).
     FINITE s /\ (!g. g IN s ==> ~(d g = Cx(&0)))
     ==> Cx((product s (\g. norm(d g))) rpow --sgm) =
         cexp(Cx(--sgm / &2) * vsum s (\g. clog(d g * cnj(d g))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < product s (\g:C. norm((d:C->complex) g))` ASSUME_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_SIMP_TAC[COMPLEX_NORM_NZ]; ALL_TAC]
       THEN
  ASM_REWRITE_TAC[rpow; CX_EXP] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[LOG_PRODUCT; COMPLEX_NORM_NZ] THEN
  SUBGOAL_THEN `vsum s (\g:C. clog((d:C->complex) g * cnj(d g))) =
                vsum s (\g. Cx(&2 * log(norm(d g))))` SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:C` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW] THEN
    SUBGOAL_THEN `&0 < norm((d:C->complex) g)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; REAL_POW_LT; LOG_POW] THEN
        REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CX; SUM_LMUL; GSYM CX_MUL] THEN AP_TERM_TAC THEN
  ABBREV_TAC `L = sum s (\g:C. log(norm((d:C->complex) g)))` THEN CONV_TAC
      REAL_FIELD) in
  let wcont538 = prove
 (`!(l:B ring) (sg:real). number_field l ==>
     continuous_map(general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology (l:B ring))
             :(((B->complex)->complex)^2^2)topology,euclidean)
                (\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
                (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B
                ring) (y))) rpow --sg))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `\y:((B->complex)->complex)^2^2. cexp(Cx(--sg / &2) * vsum
      (complex_embeddings (l:B ring)) (\g.
          clog(((((y:((B->complex)->complex)^2^2)) $1$1) g *
              (((y:((B->complex)->complex)^2^2)) $2$2) g -
                (((y:((B->complex)->complex)^2^2)) $1$2) g *
                (((y:((B->complex)->complex)^2^2)) $2$1) g) *
                cnj((((y:((B->complex)->complex)^2^2)) $1$1) g *
                (((y:((B->complex)->complex)^2^2)) $2$2) g -
                (((y:((B->complex)->complex)^2^2)) $1$2) g *
                (((y:((B->complex)->complex)^2^2)) $2$1) g))))` THEN CONJ_TAC
                THENL
   [X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN
       REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`] wnorm537) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_COMPONENT_IN_CARRIER THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
          ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`complex_embeddings (l:B ring)`; `\g:B->complex.
        ((((y:((B->complex)->complex)^2^2)) $1$1) g *
            (((y:((B->complex)->complex)^2^2)) $2$2) g -
                (((y:((B->complex)->complex)^2^2)) $1$2) g *
                (((y:((B->complex)->complex)^2^2)) $2$1) g)`; `sg:real`]
                wrep537) THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`; `g:B->complex`]
        GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MATCH_MP_TAC ccomp538 THEN EXISTS_TAC `(:complex)` THEN REWRITE_TAC[IN_UNIV;
      CONTINUOUS_ON_CEXP] THEN
  MATCH_MP_TAC cmul539 THEN REWRITE_TAC[CONTINUOUS_MAP_CONST;
      TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]
      THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ccomp538 THEN EXISTS_TAC `{z:complex | &0 < Re z}` THEN CONJ_TAC
      THENL
   [MATCH_MP_TAC cmul539 THEN CONJ_TAC THENL
     [MATCH_MP_TAC dtc538 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ccomp538 THEN EXISTS_TAC `(:complex)` THEN
          REWRITE_TAC[IN_UNIV; CONTINUOUS_ON_CNJ] THEN
      MATCH_MP_TAC dtc538 THEN ASM_REWRITE_TAC[]];
    CONJ_TAC THENL
     [X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN
         REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_CNJ; GSYM CX_POW; RE_CX] THEN
      MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[COMPLEX_NORM_NZ] THEN
      MP_TAC(ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`;
          `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      MATCH_MP_TAC CONTINUOUS_ON_CLOG THEN SIMP_TAC[IN_ELIM_THM]]]) in
  let wSk538 = prove
 (`!(l:B ring) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (u:((B->complex)->complex)^2^2).
     (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
     (!f. f IN S ==> (\x. cnj(f x)) IN S) /\
     (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings
         (l:B ring)
              ==> (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e) IN S)
     ==> !k. k IN complex_embeddings (l:B ring) ==>
         (\y:((B->complex)->complex)^2^2. cnj(((ring_matrix_inv
             (infinite_adele_ring (l:B ring)) y) $1$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $1$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$2) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$2) k) + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $1$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $1$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$2) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$2) k)) IN S`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> match CONJUNCTS th with
   [cc; ca; cm; cj; ge] ->
      X_GEN_TAC `k:B->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC ca THEN CONJ_TAC THENL [MATCH_MP_TAC cj; ALL_TAC] THEN
      REPEAT(FIRST[MATCH_ACCEPT_TAC cc; (MATCH_MP_TAC ge THEN
          ASM_REWRITE_TAC[ARITH] THEN NO_TAC);
                   MATCH_MP_TAC ca THEN CONJ_TAC; MATCH_MP_TAC cm THEN
                CONJ_TAC])
   | _ -> failwith "wSk538: hyps")) in
  let wS538 = prove
 (`!(l:B ring) (sg:real) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (u:((B->complex)->complex)^2^2).
     number_field l /\
     (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
     (!f. f IN S ==> (\x. cnj(f x)) IN S) /\
     (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings
         (l:B ring)
              ==> (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e) IN S) /\
     (\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring) (ring_matrix_det
         (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring) (y))) rpow --sg))
             IN S
     ==> (\x:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
         (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring)
             (x))) rpow --sg) * (Cx(--sg / &2) * vsum (complex_embeddings (l:B
                ring)) (\g. cnj(((ring_matrix_inv (infinite_adele_ring (l:B
                ring)) x) $1$1) g * (((u:((B->complex)->complex)^2^2)) $1$1) g +
                ((ring_matrix_inv (infinite_adele_ring (l:B ring)) x) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$2) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g) + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$2) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g)))) IN S`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> match CONJUNCTS th with
   [nf; cc; ca; cm; cj; ge; ws] ->
      MATCH_MP_TAC cm THEN CONJ_TAC THENL [MATCH_ACCEPT_TAC ws; ALL_TAC] THEN
      MATCH_MP_TAC cm THEN CONJ_TAC THENL [MATCH_ACCEPT_TAC cc; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`;
          `S:(((B->complex)->complex)^2^2->complex)->bool`;
              `u:((B->complex)->complex)^2^2`] wSk538) THEN
      ANTS_TAC THENL [ACCEPT_TAC(end_itlist CONJ [cc; ca; cm; cj; ge]);
          DISCH_TAC] THEN
      MP_TAC(ISPEC `S:(((B->complex)->complex)^2^2->complex)->bool` (INST_TYPE
          [`:B->complex`, `:C`] dvsum536)) THEN ANTS_TAC THENL
       [CONJ_TAC THENL [MATCH_ACCEPT_TAC cc; MATCH_ACCEPT_TAC ca]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o ISPECL [`\k:B->complex.
          \y:((B->complex)->complex)^2^2. cnj(((ring_matrix_inv
              (infinite_adele_ring (l:B ring)) y) $1$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $1$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$2) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$2) k) + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $1$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $1$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$1) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$1) k *
                (((u:((B->complex)->complex)^2^2)) $1$2) k + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $2$2) k *
                (((u:((B->complex)->complex)^2^2)) $2$2) k)`;
                `complex_embeddings (l:B ring)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_COMPLEX_EMBEDDINGS THEN ACCEPT_TAC nf; FIRST_ASSUM
           ACCEPT_TAC]
   | _ -> failwith "wS538: hyps")) in
  let alg538 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex) (p:complex) (q:complex)
     (r:complex) (s:complex).
     ~(a * d - b * c = Cx(&0))
     ==> inv((a * d - b * c) * cnj(a * d - b * c)) *
         ((a * d - b * c) * cnj((a * s + p * d) - (b * r + q * c)) +
          ((a * s + p * d) - (b * r + q * c)) * cnj(a * d - b * c)) =
         cnj((inv(a * d - b * c) * d) * p + (inv(a * d - b * c) * --b) * r +
             (inv(a * d - b * c) * --c) * q + (inv(a * d - b * c) * a) * s) +
         ((inv(a * d - b * c) * d) * p + (inv(a * d - b * c) * --b) * r +
          (inv(a * d - b * c) * --c) * q + (inv(a * d - b * c) * a) * s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(cnj((a:complex) * d - b * c) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CNJ_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~((a:complex) * d - b * c = Cx(&0))` THEN
  REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_INV; CNJ_NEG] THEN CONV_TAC
      COMPLEX_FIELD) in
  let pd538 = prove
 (`!(f1:real^1->complex) f2 f3 f4 f1' f2' f3' f4' a.
     (f1 has_vector_derivative f1') (at a) /\ (f2 has_vector_derivative f2') (at
         a) /\
     (f3 has_vector_derivative f3') (at a) /\ (f4 has_vector_derivative f4') (at
         a)
     ==> ((\t. f1 t * f2 t - f3 t * f4 t) has_vector_derivative
          ((f1 a * f2' + f1' * f2 a) - (f3 a * f4' + f3' * f4 a))) (at a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC
      THEN
  MP_TAC(ISPEC `( * ) :complex->complex->complex`
      HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]) in
  let wdD538 = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2)
     (g:B->complex). g IN complex_embeddings (l:B ring) ==> ((\t:real^1.
         (((((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
             ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g)) has_vector_derivative
                (((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g +
                (((u:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g) -
                ((((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g +
                (((u:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g))) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. ((((lambda i j. RESTRICTION (complex_embeddings
      (l:B ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
          ((u:((B->complex)->complex)^2^2) $i$j) e))
              :((B->complex)->complex)^2^2)) $1$1) g`; `\t:real^1. ((((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g`; `\t:real^1. ((((lambda
                i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g`; `\t:real^1. ((((lambda
                i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g`;
                `(((u:((B->complex)->complex)^2^2)) $1$1) g`;
                `(((u:((B->complex)->complex)^2^2)) $2$2) g`;
                `(((u:((B->complex)->complex)^2^2)) $1$2) g`;
                `(((u:((B->complex)->complex)^2^2)) $2$1) g`; `lift(&0)`] pd538)
                THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN MATCH_MP_TAC entd535 THEN
      ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RESTRICTION; LIFT_DROP;
      COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]) in
  let cchain537 = prove
 (`!(f:real^1->complex) (g:complex->complex) f' g' a.
     (f has_vector_derivative f') (at a) /\ (g has_complex_derivative g') (at (f
         a))
     ==> ((\t. g(f t)) has_vector_derivative (g' * f')) (at a)`,
  REWRITE_TAC[has_vector_derivative; has_complex_derivative] THEN REPEAT
      STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^1. drop x % ((g':complex) * f')) = (\x. g' * x) o (\x.
      drop x % f')`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING;
       ALL_TAC] THEN
  SUBGOAL_THEN `(\t:real^1. (g:complex->complex)(f t)) = g o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[]) in
  let qd537 = prove
 (`!(f:real^1->complex) f' a.
     (f has_vector_derivative f') (at a) /\ ~(f a = Cx(&0))
     ==> ((\t. clog(f t * cnj(f t))) has_vector_derivative
          (inv(f a * cnj(f a)) * (f a * cnj f' + f' * cnj(f a)))) (at a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC cchain537 THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`( * ):complex->complex->complex`; `f:real^1->complex`;
                   `\t:real^1. cnj((f:real^1->complex) t)`; `f':complex`; `cnj
                f'`; `a:real^1`]
                  HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_SIMP_TAC[cnjd535; BILINEAR_COMPLEX_MUL];
    BETA_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CLOG THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; IM_CX; RE_CX] THEN
    ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ]]) in
  let vvsum537 = prove
 (`!(f:A->real^1->real^N) f' s net.
     FINITE s /\ (!a. a IN s ==> ((f a) has_vector_derivative (f' a)) net)
     ==> ((\x. vsum s (\a. f a x)) has_vector_derivative (vsum s f')) net`,
  REWRITE_TAC[has_vector_derivative] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\h:real^1. drop h % vsum s (f':A->real^N)) = (\h. vsum s (\a.
      drop h % f' a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[VSUM_LMUL];
    MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[]]) in
  let wder537 = prove
 (`!(s:C->bool) (D:C->real^1->complex) D' (c:complex) a.
     FINITE s /\ (!g. g IN s ==> (D g has_vector_derivative D' g) (at a) /\ ~(D
         g a = Cx(&0)))
     ==> ((\t. cexp(c * vsum s (\g. clog(D g t * cnj(D g t)))))
         has_vector_derivative
          (cexp(c * vsum s (\g. clog(D g a * cnj(D g a)))) *
           (c * vsum s (\g. inv(D g a * cnj(D g a)) * (D g a * cnj(D' g) + D' g
               * cnj(D g a))))))
         (at a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC cchain537 THEN CONJ_TAC THENL
   [ALL_TAC; BETA_TAC THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP]] THEN
  SUBGOAL_THEN
   `((\t:real^1. vsum s (\g:C. clog((D:C->real^1->complex) g t * cnj(D g t))))
       has_vector_derivative
     vsum s (\g. inv(D g a * cnj(D g a)) * (D g a * cnj(D' g) + D' g * cnj(D g
         a)))) (at a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC vvsum537 THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:C` THEN
       DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC qd537 THEN REWRITE_TAC[ETA_AX] THEN
        ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. vsum s (\g:C. clog((D:C->real^1->complex) g t *
      cnj(D g t)))`;
                 `\z:complex. c * z`;
                 `vsum s (\g:C. inv((D:C->real^1->complex) g a * cnj(D g a)) *
                                (D g a * cnj(D' g) + D' g * cnj(D g a)))`;
                 `c:complex`; `a:real^1`] cchain537) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`\z:complex. z`; `Cx(&1)`; `c:complex`;
                   `vsum s (\g:C. clog((D:C->real^1->complex) g a * cnj(D g
                a)))`]
                  HAS_COMPLEX_DERIVATIVE_LMUL_AT) THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID; COMPLEX_MUL_RID];
    DISCH_THEN(MP_TAC o BETA_RULE) THEN BETA_TAC THEN REWRITE_TAC[]]) in
  let wline538 = prove
 (`!(l:B ring) (sg:real) (x:((B->complex)->complex)^2^2)
     (u:((B->complex)->complex)^2^2). number_field l /\ x IN
         topspace(general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B ring))) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> ?r. &0 < r /\ !t. abs t < r ==> Cx(idele_norm (l:B ring)
         (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring)
             (((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) rpow --sg) = cexp(Cx(--sg / &2)
                * vsum (complex_embeddings (l:B ring)) (\g. clog((((((lambda i
                j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g) * cnj(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `l:B ring` hlin536) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `((lambda i j. RESTRICTION (complex_embeddings (l:B
      ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
          ((u:((B->complex)->complex)^2^2) $i$j) e))
              :((B->complex)->complex)^2^2)`] wnorm537) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_COMPONENT_IN_CARRIER THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
        ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`complex_embeddings (l:B ring)`; `\g:B->complex. (((((lambda i
      j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
          ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
              ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g)`; `sg:real`] wrep537)
                THEN REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `((lambda i j. RESTRICTION (complex_embeddings (l:B
      ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(t) *
          ((u:((B->complex)->complex)^2^2) $i$j) e))
              :((B->complex)->complex)^2^2)`; `g:B->complex`]
                GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]) in
  let wvd538 = prove
 (`!(l:B ring) (sg:real) (x:((B->complex)->complex)^2^2)
     (u:((B->complex)->complex)^2^2). number_field l /\ x IN
         topspace(general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B ring))) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> ((\t:real^1. Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring (l:B
         ring)) (arch_gl_embedding (l:B ring) (((lambda i j. RESTRICTION
             (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) rpow --sg))
                has_vector_derivative (Cx(idele_norm (l:B ring) (ring_matrix_det
                (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring)
                ((x:((B->complex)->complex)^2^2)))) rpow --sg) * (Cx(--sg / &2)
                * vsum (complex_embeddings (l:B ring)) (\g.
                inv(((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g -
                (((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g) *
                cnj((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g -
                (((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g)) *
                (((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g -
                (((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g) *
                cnj((((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g +
                (((u:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g) -
                ((((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g +
                (((u:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g))) +
                (((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g +
                (((u:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g) -
                ((((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g +
                (((u:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g)) *
                cnj((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g -
                (((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g)))))) (at
                (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:real`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] wline538) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
      ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(&0) *
          ((u:((B->complex)->complex)^2^2) $i$j) e))
              :((B->complex)->complex)^2^2) = x` ASSUME_TAC THENL
   [MP_TAC(SPEC `l:B ring` hlin536) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:((B->complex)->complex)^2^2`;
        `u:((B->complex)->complex)^2^2`] o CONJUNCT1) THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
  SUBGOAL_THEN `Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring (l:B
      ring)) (arch_gl_embedding (l:B ring) ((x:((B->complex)->complex)^2^2))))
          rpow --sg) = cexp(Cx(--sg / &2) * vsum (complex_embeddings (l:B ring))
              (\g. clog(((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g -
                (((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g) *
                cnj((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g -
                (((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g))))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0:real`) THEN ASM_REWRITE_TAC[REAL_ABS_0];
       ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `\t:real^1. cexp(Cx(--sg / &2) * vsum (complex_embeddings (l:B
      ring)) (\g. clog((((((lambda i j. RESTRICTION (complex_embeddings (l:B
          ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
              ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g) * cnj(((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g))))` THEN EXISTS_TAC
                `r:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN CONV_TAC
       SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `dist(y:real^1,lift(&0)) < r`
        THEN
    REWRITE_TAC[dist; NORM_REAL; GSYM drop; DROP_SUB; LIFT_DROP;
        REAL_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_embeddings (l:B ring)`; `\g:B->complex. \t:real^1.
      (((((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
          ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
              ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$1) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$2) g - ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $1$2) g * ((((lambda i j.
                RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) $2$1) g)`; `\g:B->complex.
                (((((x:((B->complex)->complex)^2^2)) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g +
                (((u:((B->complex)->complex)^2^2)) $1$1) g *
                (((x:((B->complex)->complex)^2^2)) $2$2) g) -
                ((((x:((B->complex)->complex)^2^2)) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g +
                (((u:((B->complex)->complex)^2^2)) $1$2) g *
                (((x:((B->complex)->complex)^2^2)) $2$1) g))`;
                 `Cx(--sg / &2)`; `lift(&0)`] wder537) THEN
  REWRITE_TAC[LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC
      THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN X_GEN_TAC `g:B->complex` THEN
      DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC wdD538 THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`; `g:B->complex`]
        GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN
         topspace(general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B ring)))` THEN
                REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]) in
  let wagr538 = prove
 (`!(l:B ring) (sg:real) (x:((B->complex)->complex)^2^2)
     (u:((B->complex)->complex)^2^2). number_field l /\ x IN
         topspace(general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B ring))) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> vector_derivative (\t:real^1. Cx(idele_norm (l:B ring) (ring_matrix_det
         (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring) (((lambda i j.
             RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) rpow --sg)) (at (lift(&0))) =
                Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring (l:B
                ring)) (arch_gl_embedding (l:B ring)
                ((x:((B->complex)->complex)^2^2)))) rpow --sg) * (Cx(--sg / &2)
                * vsum (complex_embeddings (l:B ring)) (\g.
                cnj(((ring_matrix_inv (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $2$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$2) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $2$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g) + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $2$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$2) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring))
                (x:((B->complex)->complex)^2^2)) $2$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:real`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] wvd538) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP hvd537) THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2)
      THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`; `g:B->complex`]
      GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN
       topspace(general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology (l:B ring)))` THEN
               REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC alg538 THEN
      ASM_REWRITE_TAC[]) in
  let wgenS538 = prove
 (`!(l:B ring) (sg:real) (S:(((B->complex)->complex)^2^2->complex)->bool)
     (u:((B->complex)->complex)^2^2).
     number_field l /\
     (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
     (!f. f IN S ==> (\x. cnj(f x)) IN S) /\
     (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring)))
             ==> g x = f x) ==> g IN S) /\
     (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings
         (l:B ring)
              ==> (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e) IN S) /\
     (\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring) (ring_matrix_det
         (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring) (y))) rpow --sg))
             IN S /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
     ==> (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
         Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring (l:B ring))
             (arch_gl_embedding (l:B ring) (((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) rpow --sg)) (at (lift(&0)))) IN
                S`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> match CONJUNCTS th with
   [nf; cc; ca; cm; cj; ag; ge; ws; uc] ->
    MATCH_MP_TAC ag THEN EXISTS_TAC `\x:((B->complex)->complex)^2^2.
        Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring (l:B ring))
            (arch_gl_embedding (l:B ring) (x))) rpow --sg) * (Cx(--sg / &2) *
                vsum (complex_embeddings (l:B ring)) (\g. cnj(((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$2) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g) + (((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $1$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $1$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$1) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$1) g *
                (((u:((B->complex)->complex)^2^2)) $1$2) g + ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) x) $2$2) g *
                (((u:((B->complex)->complex)^2^2)) $2$2) g)))` THEN CONJ_TAC
                THENL
     [MATCH_MP_TAC wS538 THEN ACCEPT_TAC(end_itlist CONJ [nf; cc; ca; cm; cj;
         ge; ws]);
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN
      MATCH_MP_TAC wagr538 THEN ASM_REWRITE_TAC[nf; uc]]
   | _ -> failwith "wgenS538: hyps")) in
  let wG538 = prove
 (`!(l:B ring) (sg:real) (S:(((B->complex)->complex)^2^2->complex)->bool).
     number_field l /\
     (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x + g x) IN S) /\
     (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\
     (!f. f IN S ==> (\x. cnj(f x)) IN S) /\
     (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring)))
             ==> g x = f x) ==> g IN S) /\
     (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings
         (l:B ring)
              ==> (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e) IN S) /\
     (\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring) (ring_matrix_det
         (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring) (y))) rpow --sg))
             IN S
     ==> continuous_map(general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology (l:B ring))
             :(((B->complex)->complex)^2^2)topology,euclidean)
                (\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
                (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B
                ring) (y))) rpow --sg)) /\
         (!u:((B->complex)->complex)^2^2. (!i j. u$i$j IN
             ring_carrier(infinite_adele_ring (l:B ring)))
              ==> (!x:((B->complex)->complex)^2^2. x IN
                topspace(general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology)
                       ==> (\t:real^1. Cx(idele_norm (l:B ring) (ring_matrix_det
                (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring) (((lambda
                i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) rpow --sg)) differentiable (at
                (lift(&0)))) /\
                  (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1.
                Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring (l:B
                ring)) (arch_gl_embedding (l:B ring) (((lambda i j. RESTRICTION
                (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)))) rpow --sg)) (at (lift(&0)))) IN
                S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC wcont538 THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `sg:real`; `x:((B->complex)->complex)^2^2`;
          `u:((B->complex)->complex)^2^2`] wvd538) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP hvd537);
      MATCH_MP_TAC wgenS538 THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]])
          in
  let sfacts539 = prove
 (`!(l:B ring) (sg:real) (S:(((B->complex)->complex)^2^2->complex)->bool).
  number_field l /\ S = INTERS {tt | (!c. (\x:((B->complex)->complex)^2^2. c) IN
      tt) /\ (!g. g IN ((\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B
          ring) (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B
              ring) (y))) rpow --sg)) INSERT {f | ?a b e. 1 <= a /\ a <= 2 /\ 1
                <= b /\ b <= 2 /\ e IN complex_embeddings (l:B ring) /\ f =
                (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e)}) ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\ (!f g. f IN tt /\ g IN
      tt ==> (\x. f x * g x) IN tt) /\
  (!f. f IN tt ==> (\x. cnj(f x)) IN tt) /\ (!f g. f IN tt /\ (!x. x IN
      topspace(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology (l:B ring))) ==> g x = f x) ==> g IN tt)}
  ==> (!c. (\x:((B->complex)->complex)^2^2. c) IN S) /\ (!f g. f IN S /\ g IN S
      ==> (\x. f x + g x) IN S) /\
  (!f g. f IN S /\ g IN S ==> (\x. f x * g x) IN S) /\ (!f. f IN S ==> (\x.
      cnj(f x)) IN S) /\
  (!f g. f IN S /\ (!x. x IN topspace(general_linear_topology
      (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))) ==>
          g x = f x) ==> g IN S) /\
  (!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN complex_embeddings (l:B
      ring) ==>
     (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv (infinite_adele_ring
         (l:B ring)) y) $a$b) e) IN S) /\
  (\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring) (ring_matrix_det
      (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring) (y))) rpow --sg)) IN
          S /\
  (!ff:((B->complex)->complex)^2^2->complex. ff IN S ==>
      continuous_map(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology (l:B ring))
              :(((B->complex)->complex)^2^2)topology,euclidean) ff /\
     (!u:((B->complex)->complex)^2^2. (!i j. (u:((B->complex)->complex)^2^2)
         $i$j IN ring_carrier(infinite_adele_ring (l:B ring))) ==>
             (!x:((B->complex)->complex)^2^2. x IN
                topspace(general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology) ==>
        (\t:real^1. ff ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
            (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))))
                /\
        (\x:((B->complex)->complex)^2^2. vector_derivative (\t:real^1. ff
            ((lambda i j. RESTRICTION (complex_embeddings (l:B ring)) (\e.
                ((x:((B->complex)->complex)^2^2) $i$j) e + Cx(drop t) *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)) (at (lift(&0)))) IN S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["sc";"sg0";"sa";"sm";"sj";"se"] (CONJUNCTS(MATCH_MP scls536 th))))
        THEN
  SUBGOAL_THEN `!a b e. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\ e IN
      complex_embeddings (l:B ring) ==>
     (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv (infinite_adele_ring
         (l:B ring)) y) $a$b) e) IN S` (LABEL_TAC "si") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "sg0" MATCH_MP_TAC THEN
       REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `e:B->complex`] THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
      (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring)
          (y))) rpow --sg)) IN S` (LABEL_TAC "ws") THENL
   [USE_THEN "sg0" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL [`general_linear_topology (infinite_adele_ring (l:B
      ring)) (infinite_adele_topology (l:B ring))
          :(((B->complex)->complex)^2^2)topology`;
              `\(x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2)
                (s:real). ((lambda i j. RESTRICTION (complex_embeddings (l:B
                ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx s *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)`; `\u:((B->complex)->complex)^2^2.
                !i j. (u:((B->complex)->complex)^2^2) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))`;
                `((\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
                (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B
                ring) (y))) rpow --sg)) INSERT {f | ?a b e. 1 <= a /\ a <= 2 /\
                1 <= b /\ b <= 2 /\ e IN complex_embeddings (l:B ring) /\ f =
                (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e)})`;
                `S:(((B->complex)->complex)^2^2->complex)->bool`] sgen536)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPEC `l:B ring` hlin536) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPEC `l:B ring` hlin536) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC
      `g:((B->complex)->complex)^2^2->complex` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
       MATCH_MP_TAC wG538 THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC);
    FIRST_X_ASSUM SUBST1_TAC THEN CONV_TAC(REDEPTH_CONV BETA_CONV) THEN CONJ_TAC
        THENL
     [MP_TAC(ISPECL [`l:B ring`; `a:num`; `b:num`; `e:B->complex`] ginvc536)
         THEN ASM_SIMP_TAC[];
      X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN CONJ_TAC
          THENL
       [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
            `u:((B->complex)->complex)^2^2`; `a:num`; `b:num`; `e:B->complex`]
                ginvd536) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC ginvS537 THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM
            ACCEPT_TAC) THEN
        REPEAT STRIP_TAC THEN USE_THEN "si" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[]]]]) in
  let supp539 = prove
 (`!(l:B ring) (fa:((B->complex)->complex)^2^2->complex)
     (w:((B->complex)->complex)^2^2->complex)
         (c0:((B->complex)->complex)^2^2->bool).
  compact_in (general_linear_topology (infinite_adele_ring (l:B ring))
      (infinite_adele_topology (l:B ring))
          :(((B->complex)->complex)^2^2)topology) c0 /\ (!g. g IN topspace
              (general_linear_topology (infinite_adele_ring (l:B ring))
                (infinite_adele_topology (l:B ring))
                :(((B->complex)->complex)^2^2)topology) /\ ~(g IN c0) ==> fa g =
                Cx(&0))
  ==> compact_in (general_linear_topology (infinite_adele_ring (l:B ring))
      (infinite_adele_topology (l:B ring))
          :(((B->complex)->complex)^2^2)topology) (IMAGE
              (\y:((B->complex)->complex)^2^2. ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) c0) /\
      (!g. g IN topspace (general_linear_topology (infinite_adele_ring (l:B
          ring)) (infinite_adele_topology (l:B ring))
              :(((B->complex)->complex)^2^2)topology) /\ ~(g IN IMAGE
                (\y:((B->complex)->complex)^2^2. ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) c0) ==>
                cnj(fa(ring_matrix_inv (infinite_adele_ring (l:B ring)) g)) * w
                g = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
       (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))
           :(((B->complex)->complex)^2^2)topology)` THEN
               ASM_REWRITE_TAC[invc539];
    X_GEN_TAC `g:((B->complex)->complex)^2^2` THEN REWRITE_TAC[IN_IMAGE;
        NOT_EXISTS_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(fa:((B->complex)->complex)^2^2->complex)(ring_matrix_inv
        (infinite_adele_ring (l:B ring)) g) = Cx(&0)`
      (fun th -> REWRITE_TAC[th; CNJ_CX; COMPLEX_MUL_LZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `g IN topspace (general_linear_topology (infinite_adele_ring
         (l:B ring)) (infinite_adele_topology (l:B ring))
             :(((B->complex)->complex)^2^2)topology)` THEN
                REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      REWRITE_TAC[glinv539];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_inv
          (infinite_adele_ring (l:B ring)) (g:((B->complex)->complex)^2^2)`)
              THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      MP_TAC(ISPECL [`general_linear_group (infinite_adele_ring (l:B ring))
          :(((B->complex)->complex)^2^2)group`; `g:((B->complex)->complex)^2^2`]
              GROUP_INV_INV) THEN
      UNDISCH_TAC `g IN topspace (general_linear_topology (infinite_adele_ring
          (l:B ring)) (infinite_adele_topology (l:B ring))
              :(((B->complex)->complex)^2^2)topology)` THEN
                REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]
          THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]) in
  let g4_539 = prove
 (`!(l:B ring) (sg:real) fa.
  number_field l /\ is_arch_test_factor l fa
  ==> is_arch_test_factor l
       (\y. cnj(fa(ring_matrix_inv (infinite_adele_ring l) y)) *
            Cx(idele_norm l (ring_matrix_det (adele_ring l) (arch_gl_embedding l
                y)) rpow --sg))`,
  X_GEN_TAC `l:B ring` THEN X_GEN_TAC `sg:real` THEN X_GEN_TAC
      `fa:((B->complex)->complex)^2^2->complex` THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN
      CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nf") (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d0:(((B->complex)->complex)^2^2->complex)->bool`
        (CONJUNCTS_THEN2 (LABEL_TAC "fad") (LABEL_TAC "dP")))
    (X_CHOOSE_THEN `c0:((B->complex)->complex)^2^2->bool` (CONJUNCTS_THEN2
        (LABEL_TAC "cc") (LABEL_TAC "cz"))))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `IMAGE (\y:((B->complex)->complex)^2^2. ring_matrix_inv
        (infinite_adele_ring (l:B ring)) y) c0` THEN MATCH_MP_TAC supp539 THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  ABBREV_TAC `S = INTERS {tt | (!c. (\x:((B->complex)->complex)^2^2. c) IN tt)
      /\ (!g. g IN ((\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
          (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring)
              (y))) rpow --sg)) INSERT {f | ?a b e. 1 <= a /\ a <= 2 /\ 1 <= b
                /\ b <= 2 /\ e IN complex_embeddings (l:B ring) /\ f =
                (\y:((B->complex)->complex)^2^2. ((ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y) $a$b) e)}) ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\ (!f g. f IN tt /\ g IN
      tt ==> (\x. f x * g x) IN tt) /\
  (!f. f IN tt ==> (\x. cnj(f x)) IN tt) /\ (!f g. f IN tt /\ (!x. x IN
      topspace(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology (l:B ring))) ==> g x = f x) ==> g IN tt)}`
              THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:real`;
      `S:(((B->complex)->complex)^2^2->complex)->bool`] sfacts539) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["sc";"sa";"sm";"sj";"se";"si";"ws";"sP"] (CONJUNCTS th))) THEN
  ABBREV_TAC `d = INTERS {tt | (\x:((B->complex)->complex)^2^2. Cx(&0)) IN tt /\
      (!g. g IN {g | ?c q. c IN S /\ q IN
          (d0:(((B->complex)->complex)^2^2->complex)->bool) /\ g =
              (\y:((B->complex)->complex)^2^2. c y * cnj(q(ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y)))} ==> g IN tt) /\
  (!f g. f IN tt /\ g IN tt ==> (\x. f x + g x) IN tt) /\
  (!f g. f IN tt /\ (!x. x IN topspace(general_linear_topology
      (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B ring))) ==>
          g x = f x) ==> g IN tt)}` THEN
  MP_TAC(ISPECL [`general_linear_topology (infinite_adele_ring (l:B ring))
      (infinite_adele_topology (l:B ring))
          :(((B->complex)->complex)^2^2)topology`; `{g | ?c q. c IN S /\ q IN
              (d0:(((B->complex)->complex)^2^2->complex)->bool) /\ g =
                (\y:((B->complex)->complex)^2^2. c y * cnj(q(ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y)))}`;
                `d:(((B->complex)->complex)^2^2->complex)->bool`] dcls539) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["d0z";"dg1";"dadd";"dag"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `!c q. c IN S /\ q IN
      (d0:(((B->complex)->complex)^2^2->complex)->bool) ==>
          (\y:((B->complex)->complex)^2^2. c y * cnj(q(ring_matrix_inv
              (infinite_adele_ring (l:B ring)) y))) IN d`
    (LABEL_TAC "dgn") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dg1" MATCH_MP_TAC THEN
       REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`c:((B->complex)->complex)^2^2->complex`;
        `q:((B->complex)->complex)^2^2->complex`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `d:(((B->complex)->complex)^2^2->complex)->bool` THEN CONJ_TAC
      THENL
   [USE_THEN "dag" MATCH_MP_TAC THEN
    EXISTS_TAC `\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
        (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B ring)
            (y))) rpow --sg) *
                cnj((fa:((B->complex)->complex)^2^2->complex)(ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y))` THEN CONJ_TAC THENL
     [USE_THEN "dgn" (MP_TAC o BETA_RULE o ISPECL
         [`(\y:((B->complex)->complex)^2^2. Cx(idele_norm (l:B ring)
             (ring_matrix_det (adele_ring (l:B ring)) (arch_gl_embedding (l:B
                ring) (y))) rpow --sg))`;
                `fa:((B->complex)->complex)^2^2->complex`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
          ACCEPT_TAC];
      REPEAT STRIP_TAC THEN CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
          MATCH_ACCEPT_TAC COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`general_linear_topology (infinite_adele_ring (l:B
      ring)) (infinite_adele_topology (l:B ring))
          :(((B->complex)->complex)^2^2)topology`;
              `\(x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2)
                (s:real). ((lambda i j. RESTRICTION (complex_embeddings (l:B
                ring)) (\e. ((x:((B->complex)->complex)^2^2) $i$j) e + Cx s *
                ((u:((B->complex)->complex)^2^2) $i$j) e))
                :((B->complex)->complex)^2^2)`; `\u:((B->complex)->complex)^2^2.
                !i j. (u:((B->complex)->complex)^2^2) $i$j IN
                ring_carrier(infinite_adele_ring (l:B ring))`; `{g | ?c q. c IN
                S /\ q IN (d0:(((B->complex)->complex)^2^2->complex)->bool) /\ g
                = (\y:((B->complex)->complex)^2^2. c y * cnj(q(ring_matrix_inv
                (infinite_adele_ring (l:B ring)) y)))}`;
                `d:(((B->complex)->complex)^2^2->complex)->bool`] dgen536)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPEC `l:B ring` hlin536) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPEC `l:B ring` hlin536) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC
      `g:((B->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((B->complex)->complex)^2^2->complex`
      (X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex` STRIP_ASSUME_TAC))
          THEN
  FIRST_X_ASSUM SUBST1_TAC THEN CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC dgG539 THEN EXISTS_TAC
      `S:(((B->complex)->complex)^2^2->complex)->bool` THEN EXISTS_TAC
          `d0:(((B->complex)->complex)^2^2->complex)->bool` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) in
  prove
   (`!(k:A ring) (s:real) fa.
        number_field k /\ is_arch_test_factor k fa
        ==> is_arch_test_factor k
             (\y. cnj(fa(ring_matrix_inv (infinite_adele_ring k) y)) *
                  Cx(idele_norm k (ring_matrix_det (adele_ring k)
                       (arch_gl_embedding k y)) rpow --s))`,
    MATCH_ACCEPT_TAC g4_539);;

