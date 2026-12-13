(* ========================================================================= *)
(* Split matching at the archimedean places, part 4: the setup, the fibre    *)
(* integral and the orbital identity.                                        *)
(*                                                                           *)
(* Definitions: arch_left_casimir_bar, the left Casimir operator built from  *)
(* the conjugate complex directions at a complex place (the real-place form  *)
(* as for casimir_shift), and casimir_bar_shift, its shifted iterate (as     *)
(* casimir_shift of casimirshift.ml).                                        *)
(*                                                                           *)
(* Top-level theorems: SPM_K3_HAAR, SPM_K3_SETUP, SPM_K3_INCL_ISO,           *)
(* SPM_K3_PI_MEAS, SPM_K3_PSI_CONT, SPM_K3_TF_CONT, SPM_K3_GL_SC,            *)
(* SPM_K3_BOREL, SPM_K3_PUSH_SCALE, SPM_K3_TH_TWIST, SPM_K3_PSI_TH,          *)
(* SPM_K3_BMUL, SPM_K3_R_CONT, SPM_K3_W0_SECTION, SPM_TUBE_UNIFORM,          *)
(* SPM_INTEGRAL_NORM_BOUND_SUPPORT, SPM_ITLIST_GROUP_MUL_CONTINUOUS, K3X_TG, *)
(* SPM_SNOC_CONTINUOUS, SPM_SNOC_TOPSPACE, SPM_K_EXISTS, K3X_MEAS,           *)
(* SPM_INTEGRABLE_CONT_SUPPORT, SPM_K3_FIB_CONT, SPM_K3_BETA, SPM_K3_W1,     *)
(* SPM_K3_NU2_CARRIER, SPM_K3_W0_HYPS, SPM_K3_W0_MEAS, SPM_K3_ORBITAL,       *)
(* SPM_LINV_INTEGRAL, SPM_ITL_CARR, SPM_SNOC_SHIFT, SPM_K3_BI,               *)
(* SPM_K3_BI_SCALE, SPM_K3_TRANS0, SPM_K3_W0_ABOVE,                          *)
(* SPM_MVT_VECTOR_DERIV_BOUND, SPM_K3_LD_GL, SPM_K3_TRANS0_REAL,             *)
(* SPM_K3_LD_FIB, SPM_K3_INCL_OPS, SPM_K3_RMAT_OPS, SPM_K3_G_DERIV,          *)
(* SPM_K3_RMAT_GL, SPM_K3_EF_LIN, SPM_K3_EF_U, SPM_DIAG_VECTOR_DERIVATIVE,   *)
(* SPM_K3_H_LIN, SPM_K3_H_DERIV, SPM_K3_LIN_ALG, SPM_K3_NEG_LD,              *)
(* SPM_K3_EF_LD, SPM_K3_MH_CLASS, SPM_CONTINUOUS_MAP_MAT2_IAR_GL, AFF_IN.    *)
(*                                                                           *)
(* These are inputs of the split matching at the archimedean places, which   *)
(* is not done here; its statement and the assembly follow in a later file.  *)
(*                                                                           *)
(* The loads run with type_invention_error off (archtypes.ml needs order;    *)
(* glinfadeleopen.ml sets it back on); it is set back on before the theorems *)
(* of this file.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 57 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/casimirshift.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adele_haarinf.ml";;
needs "FLT/glinfadeleopen.ml";;
type_invention_error := false;;
needs "FLT/archsplittheta.ml";;
needs "FLT/archsplitcouple.ml";;
needs "FLT/archsplitfam.ml";;
type_invention_error := true;;

(* erratum (13) NEW defs *)
let arch_left_casimir_bar = new_definition
 `arch_left_casimir_bar (k:A ring) (w:A->real)
     (f:((A->complex)->complex)^2^2->complex) =
    let ld = \(d:real->complex^2^2)
              (q:((A->complex)->complex)^2^2->complex)
              (g:((A->complex)->complex)^2^2).
               let p = \t:real^1.
                         q(ring_matrix_mul (infinite_adele_ring k)
                             ((lambda i j.
                                 FST((arch_gl_incl_at k w (d(--(drop t))))$i$j))
                              :((A->complex)->complex)^2^2) g) in
               if p differentiable (at (lift(&0)))
               then vector_derivative p (at (lift(&0))) else Cx(&0) in
    if w IN real_infinite_places k then
      let mh = (\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))
      and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
      and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) in
      \g. --((Cx(&1 / &4) * ld mh (ld mh f) g - Cx(&1 / &2) * ld mh f g) +
             ld me (ld mf f) g)
    else
      let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
                 (q:((A->complex)->complex)^2^2->complex)
                 (g:((A->complex)->complex)^2^2).
                 Cx(&1 / &2) * (ld m q g + ii * ld mi q g) in
      let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0))
                                   (cexp(--Cx t)))
      and mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                    (cexp(--(Cx t * ii))))
      and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
      and mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))
      and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))
      and mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
      \g. --((Cx(&1 / &4) * del mh mih (del mh mih f) g -
              Cx(&1 / &2) * del mh mih f g) + del me mie (del mf mif f) g)`;;

let SPM_K3_HAAR = prove
 (`!k:A ring.
     number_field k
     ==> measure_carrier (arch_haar_gl2 k) =
         group_carrier (general_linear_group(infinite_adele_ring k)) /\
         (!s. borel_in (general_linear_topology (infinite_adele_ring k)
                          (infinite_adele_topology k)) s
              ==> s IN measure_sets (arch_haar_gl2 k)) /\
         (!c. compact_in (general_linear_topology (infinite_adele_ring k)
                            (infinite_adele_topology k)) c
              ==> c IN measure_finite (arch_haar_gl2 k)) /\
         left_invariant_measure (general_linear_group(infinite_adele_ring k))
           (arch_haar_gl2 k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` SPM_ARCH_HAAR_GL2) THEN
  ASM_REWRITE_TAC[haar_measure; radon_measure;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  SIMP_TAC[]);;

let SPM_K3_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sigma.
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sigma IN group_carrier(galois_group(k,l) h) /\ ~(sigma = I)
     ==> field_extension(k,l) h /\ finite_extension(k,l) h /\
         ring_homomorphism(k,l) h /\
         ~(sigma = group_id(galois_group(k,l) h)) /\
         ?n. extension_degree(k,l) h = n + 2 /\ prime(n + 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension((k:A ring),(l:B ring)) (h:A->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[EXTENSION_DEGREE_EQ_0; PRIME_0];
    ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[GALOIS_GROUP];
    EXISTS_TAC `extension_degree((k:A ring),(l:B ring)) (h:A->B) - 2` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUB_ADD]]);;

let SPM_K3_INCL_ISO = prove
 (`!(k:A ring) (w:A->real) (x:complex^2^2) (e:A->complex).
     x IN arch_row_isometry0 k w /\ e IN complex_embeddings k
     ==> complex_row_isometry
           ((lambda i j. ((arch_inf_gl_incl_at k w x)$i$j) e):complex^2^2)`,
  let det2 = prove
   (`!m:complex^2^2. ring_matrix_det complex_ring m =
                     m$1$1 * m$2$2 - m$1$2 * m$2$1`,
    GEN_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    SIMP_TAC[RING_DET_NUMSEG_2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; VECTOR_SUB]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_row_isometry; det2]) THEN
  REWRITE_TAC[complex_row_isometry; det2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; arch_inf_gl_incl_at;
           arch_gl_incl_at] THEN
  ASM_REWRITE_TAC[RESTRICTION; ARITH] THEN
  ASM_CASES_TAC `e = infinite_place_embedding (k:A ring) w` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_CASES_TAC `e = RESTRICTION (ring_carrier (k:A ring))
                       (cnj o infinite_place_embedding k w)` THEN
  ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ] THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
      MAP_EVERY X_GEN_TAC [`u:complex`; `v:complex`] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`cnj u`; `cnj v`] o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM COMPLEX_NORM_CNJ]) THEN
      REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ]];
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
                COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX;
                REAL_ABS_NUM]]);;

let SPM_K3_PI_MEAS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) n
    (ff:(num->A)->complex).
     haar_measure G top m /\ second_countable top /\
     continuous_map (product_topology (0..n) (\j:num. top),euclidean) ff
     ==> measure_measurable (pi_measure n m) ff`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `n:num`] SPM_PI_MEASURE_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `borel_in (product_topology (0..n) (\j:num. top))
     {x | x IN topspace (product_topology (0..n) (\j:num. (top:A topology))) /\
          (ff:(num->A)->complex) x IN u}`
  MP_TAC THENL
   [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN ASM_SMT_TAC[OPEN_IN];
    ASM_SIMP_TAC[]]);;

let SPM_K3_PSI_CONT =
  let SPM_K3_HOMEO_INV_CONT = prove
 (`!(top1:A topology) (top2:B topology) f g.
     homeomorphic_maps (top1,top2) (f,g)
     ==> !p. (!y. y IN topspace top2 ==> p y IN topspace top1 /\ f(p y) = y)
             ==> continuous_map (top2,top1) p`,
  REWRITE_TAC[homeomorphic_maps] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `g:B->A` THEN
  ASM_MESON_TAC[]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> continuous_map
          (product_topology (0..SUC n)
            (\j. general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)
                 :(((A->complex)->complex)^2^2)topology),
           general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)
           :(((B->complex)->complex)^2^2)topology)
          (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_GL_HOMEO)) THEN
  ASM_REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`
   (MATCH_MP_TAC o MATCH_MP SPM_K3_HOMEO_INV_CONT)) THEN
  X_GEN_TAC `t:num->((A->complex)->complex)^2^2` THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                                       TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
  SUBGOAL_THEN
   `(t:num->((A->complex)->complex)^2^2) IN
    group_carrier(product_group (0..SUC n)
      (\j. general_linear_group(infinite_adele_ring (k:A ring))))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`] SPM_PSI_GL_HOM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o
      SPEC `t:num->((A->complex)->complex)^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `t:num->((A->complex)->complex)^2^2`] SPM_THETA_PSI_TUPLE) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[]]);;

let SPM_K3_TF_CONT = prove
 (`!(l:B ring) (phia:((B->complex)->complex)^2^2->complex).
     is_arch_test_factor l phia
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l)
           :(((B->complex)->complex)^2^2)topology,euclidean) phia`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN SMT_TAC[]);;

let SPM_K3_GL_SC =
  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  prove
 (`!k:A ring.
     number_field k
     ==> second_countable
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k)
           :(((A->complex)->complex)^2^2)topology)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
  ASM_SIMP_TAC[tops; SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY]);;

let SPM_K3_PUSH_SCALE =
  (* local copy of MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE
  (FLT/adele_glhaar.ml) *)
  let SPM_K3_SCALED_NONNEG =
  let lemma_bor_sup = prove
   (`!(top:A topology) (g:A->real) (t:real).
       borel_measurable_map (top,euclidean) (lift o g)
       ==> borel_in top {x | x IN topspace top /\ t < g x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
    DISCH_THEN(MP_TAC o SPEC `{y:real^1 | t < drop y}` o CONJUNCT2) THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]) in
      let RIC = prove
       (`!(g:real->real) (s:real->bool) (c:real).
           ~(c = &0)
           ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
        REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
            MATCH_MP REAL_INTEGRABLE_LMUL) THEN
          ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
          ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
      prove
     (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
        (g:A->real).
         &0 < a /\ measure_carrier m = topspace top /\
         measure_carrier m' = topspace top /\
         (!s. borel_in top s
              ==> s IN measure_sets m /\ s IN measure_sets m' /\
                  (s IN measure_finite m' <=> s IN measure_finite m) /\
                  measure_value m' s = a * measure_value m s) /\
         borel_measurable_map (top,euclidean) (lift o g) /\
         (!x. x IN topspace top ==> &0 <= g x)
         ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
             measure_real_integral m' g = a * measure_real_integral m g`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
        STRIP_ASSUME_TAC)))) THEN
      SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `!t. {x | x IN topspace top /\ t < (g:A->real) x} IN measure_sets m /\
            {x | x IN topspace top /\ t < g x} IN measure_sets m' /\
            ({x | x IN topspace top /\ t < g x} IN measure_finite m' <=>
             {x | x IN topspace top /\ t < g x} IN measure_finite m) /\
            measure_value m' {x | x IN topspace top /\ t < g x} =
            a * measure_value m {x | x IN topspace top /\ t < g x}`
      ASSUME_TAC THENL
       [GEN_TAC THEN USE_THEN "rel" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[lemma_bor_sup];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_measurable m (lift o (g:A->real)) /\
        measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x) /\
        (!x. x IN measure_carrier m' ==> &0 <= g x)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RIC];
        ASM_REWRITE_TAC[]] THEN
      ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
       [ALL_TAC;
        ONCE_REWRITE_TAC[measure_real_integral] THEN
        ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
      SUBGOAL_THEN `measure_real_integrable m' (g:A->real)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
        MEASURE_REAL_INTEGRABLE_POS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let SPM_K3_BOREL_REAL = prove
 (`!(top:A topology) (g:A->real) (q:real->real).
     borel_measurable_map (top,euclidean) (lift o g) /\
     continuous_map (euclideanreal,euclideanreal) q
     ==> borel_measurable_map (top,euclidean) (lift o (\x. q (g x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o (\x. (q:real->real) ((g:A->real) x)) =
                (lift o q o drop) o (lift o g)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^1)topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclideanreal` THEN REWRITE_TAC[CONTINUOUS_MAP_LIFT] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_DROP]) in
  let SPM_K3_SCALED_RINT = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (g:A->real).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     borel_measurable_map (top,euclidean) (lift o g)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. continuous_map (euclideanreal,euclideanreal) q /\ (!r. &0 <= q r)
        ==> (measure_real_integrable m' (\x. q ((g:A->real) x)) <=>
             measure_real_integrable m (\x. q (g x))) /\
            measure_real_integral m' (\x. q (g x)) =
            a * measure_real_integral m (\x. q (g x))`
  (LABEL_TAC "sq") THENL
   [GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MATCH_MP_TAC SPM_K3_SCALED_NONNEG THEN
    EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[SPM_K3_BOREL_REAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (euclideanreal,euclideanreal) (\r. abs r) /\
    continuous_map (euclideanreal,euclideanreal) (\r. max r (&0)) /\
    continuous_map (euclideanreal,euclideanreal) (\r. max (--r) (&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`euclideanreal`; `\r:real. r`]
       CONTINUOUS_MAP_REAL_ABS)) THEN
    MP_TAC(BETA_RULE(ISPECL [`euclideanreal`; `\r:real. r`; `\r:real.
      (&0:real)`]
       CONTINUOUS_MAP_REAL_MAX)) THEN
    MP_TAC(BETA_RULE(ISPECL [`euclideanreal`; `\r:real. --r`; `\r:real.
      (&0:real)`]
       CONTINUOUS_MAP_REAL_MAX)) THEN
    MP_TAC(BETA_RULE(ISPECL [`euclideanreal`; `\r:real. r`]
       CONTINUOUS_MAP_REAL_NEG)) THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable m (lift o (g:A->real)) /\
    measure_measurable m' (lift o g)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[measure_measurable] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `u:real^1->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:real^1->bool` o CONJUNCT2 o
      GEN_REWRITE_RULE I [borel_measurable_map]) THEN
    (ANTS_TAC THENL
      [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_SMT_TAC[OPEN_IN];
       ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sq" (MP_TAC o BETA_RULE o SPEC `\r:real. abs r`) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[measure_real_integral] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`m':A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "sq" (MP_TAC o BETA_RULE o SPEC `\r:real. max r (&0)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  USE_THEN "sq" (MP_TAC o BETA_RULE o SPEC `\r:real. max (--r) (&0)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REAL_ARITH_TAC) in
  let SPM_K3_SCALED_VINT = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (f:A->real^N).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     borel_measurable_map (top,euclidean) f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable m' (\x. (f:A->real^N) x$i) <=>
             measure_real_integrable m (\x. f x$i)) /\
            measure_real_integral m' (\x. f x$i) =
            a * measure_real_integral m (\x. f x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SPM_K3_SCALED_RINT THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lift o (\x. (f:A->real^N) x$i) =
                  (lift o (\y:real^N. y$i)) o f` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MP_TAC(ISPECL [`lift o (\y:real^N. y$i)`; `(:real^N)`]
      CONTINUOUS_MAP_EUCLIDEAN) THEN
    REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(measure_integrable m' (f:A->real^N) <=>
                 measure_integrable m f)` ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]) in
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false)
  and hr s = check (fun t -> try fst(dest_var(rhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m))
     ==> ?c. &0 < c /\
             !(G:(num->((A->complex)->complex)^2^2)->real^M).
               borel_measurable_map
                 (product_topology (0..SUC n)
                    (\j. general_linear_topology (infinite_adele_ring k)
                           (infinite_adele_topology k)),euclidean) G
               ==> (measure_integrable (arch_haar_gl2 l) (G o th) <=>
                    measure_integrable (pi_measure (SUC n) (arch_haar_gl2 k))
                      G) /\
                   measure_integral (arch_haar_gl2 l) (G o th) =
                   c % measure_integral (pi_measure (SUC n) (arch_haar_gl2 k))
                         G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o hv "th") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `arch_haar_gl2 (l:B ring)`; `arch_haar_gl2 (k:A ring)`]
    SPM_THETA_HAAR_SCALAR) THEN
  ASM_SIMP_TAC[SPM_ARCH_HAAR_GL2] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `G:(num->((A->complex)->complex)^2^2)->real^M` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_isomorphism (general_linear_group (infinite_adele_ring (l:B ring)),
      product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun t -> REWRITE_TAC[GSYM(hr "th" t)]) THEN
    MATCH_MP_TAC SPM_THETA_GL_ISO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
      (product_topology (0..SUC n)
        (\j. general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k)))
      (pi_measure (SUC n) (arch_haar_gl2 k))`
  MP_TAC THENL
   [MATCH_MP_TAC SPM_PI_MEASURE_HAAR THEN
    ASM_SIMP_TAC[SPM_ARCH_HAAR_GL2; SPM_K3_GL_SC]; ALL_TAC] THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
      (product_topology (0..SUC n)
        (\j. general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k)))
      (pushforward_measure
        (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
        (group_carrier (product_group (0..SUC n)
          (\j. general_linear_group (infinite_adele_ring k))))
        (arch_haar_gl2 (l:B ring)))`
  MP_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group (infinite_adele_ring (l:B ring))
         :(((B->complex)->complex)^2^2)group`;
      `general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`]
             THEN
    ASM_SIMP_TAC[SPM_ARCH_HAAR_GL2] THEN
    FIRST_ASSUM(fun t -> REWRITE_TAC[GSYM(hr "th" t)]) THEN
    MATCH_MP_TAC SPM_THETA_GL_HOMEO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` SPM_ARCH_HAAR_GL2) THEN
  ASM_REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
    `group_carrier (product_group (0..SUC n)
       (\j. general_linear_group (infinite_adele_ring (k:A ring))
             :(((A->complex)->complex)^2^2)group))`;
    `arch_haar_gl2 (l:B ring)`;
    `G:(num->((A->complex)->complex)^2^2)->real^M`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `group_isomorphism (general_linear_group
      (infinite_adele_ring (l:B ring)),
      product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)` THEN
    REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun t -> REWRITE_TAC[GSYM t]) THEN
  MATCH_MP_TAC SPM_K3_SCALED_VINT THEN
  EXISTS_TAC
   `product_topology (0..SUC n)
      (\j. general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology k)
             :(((A->complex)->complex)^2^2)topology)` THEN
  ASM_SIMP_TAC[]);;

let SPM_K3_TH_TWIST =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (x:((B->complex)->complex)^2^2) (d:((B->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\
     sm = ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l))
     ==> th (group_mul (general_linear_group(infinite_adele_ring l))
               (group_inv (general_linear_group(infinite_adele_ring l)) x)
               (group_mul (general_linear_group(infinite_adele_ring l))
                  d (sm x))) =
         RESTRICTION (0..SUC n)
          (\j. group_mul (general_linear_group(infinite_adele_ring k))
                (group_mul (general_linear_group(infinite_adele_ring k))
                  (group_inv (general_linear_group(infinite_adele_ring k))
                     (th x j)) (th d j))
                (th x ((j + 1) MOD (n + 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. (j + 1) MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) x IN
      group_carrier(general_linear_group(infinite_adele_ring l)) /\
    !j. j <= SUC n
        ==> (th:((B->complex)->complex)^2^2->num->((A->complex)->
                complex)^2^2) (sm x) j = th x ((j + 1) MOD (n + 2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SPM_SIGMA_ADELE_HOM THEN ASM_SMT_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                     `x:((B->complex)->complex)^2^2`] SPM_THETA_GL_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `j:num`) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism (general_linear_group (infinite_adele_ring (l:B ring)),
      product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "sm") THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
              IN_NUMSEG; LE_0] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_INV]);;

let SPM_K3_PSI_TH =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (x:((B->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l))
     ==> ps (th x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_isomorphism (general_linear_group (infinite_adele_ring (l:B ring)),
      product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))),
      general_linear_group (infinite_adele_ring (l:B ring)))
      (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`
  MP_TAC THENL
   [MP_TAC(SPEC_ALL SPM_PSI_GL_HOM) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier (product_group (0..SUC n)
        (\j. general_linear_group (infinite_adele_ring (k:A ring))))
        ==> (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
             ((ps:(num->((A->complex)->complex)^2^2)->
                  ((B->complex)->complex)^2^2) t) = t`
  MP_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL SPM_THETA_PSI_TUPLE) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "ps") THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[]);;

let SPM_K3_BMUL =
  (* local copy of AUT1D1_L202_P (FLT/fundomain.ml) *)
  let AUT1D1_L202_P = prove
   (`!(top:A topology) (f:A->real^M) (g:A->real^N).
       borel_measurable_map (top,euclidean) f /\
       borel_measurable_map (top,euclidean) g
       ==> borel_measurable_map (top,euclidean) (\x. pastecart (f x) (g x))`,
    (* Multivariate/topology.ml *)
    ACCEPT_TAC BOREL_MEASURABLE_MAP_PASTECART) in
  prove
 (`!(top:A topology) (f:A->complex) (c:A->real).
     borel_measurable_map (top,euclidean) f /\
     borel_measurable_map (top,euclideanreal) c
     ==> borel_measurable_map (top,euclidean) (\x. f x * Cx(c x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (f:A->complex) x * Cx(c x)) =
    (\v:real^(2,1)finite_sum. drop(sndcart v) % fstcart v) o
    (\x. pastecart (f x) (lift(c x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP; COMPLEX_CMUL] THEN
    REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^(2,1)finite_sum)topology` THEN CONJ_TAC THENL
   [MATCH_MP_TAC AUT1D1_L202_P THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x:A. lift(c x)) = lift o c` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    REWRITE_TAC[CONTINUOUS_MAP_LIFT];
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MP_TAC(ISPECL [`\v:real^(2,1)finite_sum. drop(sndcart v) % fstcart v`;
                   `(:real^(2,1)finite_sum)`] CONTINUOUS_MAP_EUCLIDEAN) THEN
    REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    SIMP_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_FSTCART; CONTINUOUS_ON_SNDCART;
             CONTINUOUS_ON_ID] THEN
    SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART;
             LINEAR_SNDCART]]);;

let SPM_K3_R_CONT = prove
 (`!(G:A group) (top:A topology) n (delta:num->A).
     topological_group G top /\
     (!j. j <= SUC n ==> delta j IN group_carrier G)
     ==> continuous_map
          (product_topology (0..SUC n) (\j:num. top),
           product_topology (0..SUC n) (\j:num. top))
          (\t. RESTRICTION (0..SUC n)
                 (\j. group_mul G (group_mul G (group_inv G (t j)) (delta j))
                        (t((j + 1) MOD (n + 2)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(i + 1) MOD (n + 2) IN 0..SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `i:num`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i IN 0..SUC n` THEN
      REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`;
                   `(i + 1) MOD (n + 2)`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[]]);;

let SPM_K3_W0_SECTION =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex)
    (d:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2->real)
    (ts:(num->((A->complex)->complex)^2^2)->bool)
    (nu2:(((B->complex)->complex)^2^2)measure_space)
    (x:num->((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\
     sm = ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     (!s. s IN measure_carrier nu2
          ==> s IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
              th s IN ts) /\
     twisted_section_fn_on (general_linear_group(infinite_adele_ring l))
       (general_linear_topology (infinite_adele_ring l)
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)
       sm d nu2 phia w /\
     x IN cartesian_product (0..SUC n)
            (\j. group_carrier(general_linear_group(infinite_adele_ring k))) /\
     ~(phia(ps(RESTRICTION (0..SUC n)
          (\j. group_mul (general_linear_group(infinite_adele_ring k))
                 (group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv (general_linear_group(infinite_adele_ring k))
                      (x j)) (th d j))
                 (x((j + 1) MOD (n + 2)))))) = Cx(&0))
     ==> measure_real_integral (pushforward_measure th ts nu2)
           (\t. w(ps(group_mul (product_group (0..SUC n)
                       (\j. general_linear_group(infinite_adele_ring k)))
                     t x))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier(general_linear_group(infinite_adele_ring l))
         ==> (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
               y IN group_carrier(product_group (0..SUC n)
                      (\j. general_linear_group(infinite_adele_ring k)))) /\
    (!y z. y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
           z IN group_carrier(general_linear_group(infinite_adele_ring l))
           ==> th(group_mul (general_linear_group(infinite_adele_ring l)) y z) =
               group_mul (product_group (0..SUC n)
                      (\j. general_linear_group(infinite_adele_ring k)))
                 (th y) (th z)) /\
    (!t. t IN group_carrier(product_group (0..SUC n)
                      (\j. general_linear_group(infinite_adele_ring k)))
         ==> ?y. y IN group_carrier(general_linear_group(infinite_adele_ring l))
                 /\ th y = t)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_isomorphism (general_linear_group(infinite_adele_ring l),
        product_group (0..SUC n)
          (\j. general_linear_group(infinite_adele_ring k)))
        (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
              ((th:((B->complex)->complex)^2^2->num->
                   ((A->complex)->complex)^2^2) y) = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
      `ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`;
      `y:((B->complex)->complex)^2^2`] SPM_K3_PSI_TH) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
              (group_mul (general_linear_group(infinite_adele_ring l))
                (group_inv (general_linear_group(infinite_adele_ring l)) y)
                (group_mul (general_linear_group(infinite_adele_ring l)) d
                   ((sm:((B->complex)->complex)^2^2->
                        ((B->complex)->complex)^2^2) y))) =
            RESTRICTION (0..SUC n)
             (\j. group_mul (general_linear_group(infinite_adele_ring k))
                   (group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k))
                        (th y j)) (th d j))
                   (th y ((j + 1) MOD (n + 2))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
      `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
      `y:((B->complex)->complex)^2^2`; `d:((B->complex)->complex)^2^2`]
      SPM_K3_TH_TWIST) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) y IN
            group_carrier(general_linear_group(infinite_adele_ring l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPM_SIGMA_ADELE_HOM THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "ps") THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "sm") THEN
  SUBGOAL_THEN
   `(x:num->((A->complex)->complex)^2^2) IN
    group_carrier(product_group (0..SUC n)
                   (\j. general_linear_group(infinite_adele_ring k)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) x IN
    group_carrier(general_linear_group(infinite_adele_ring l)) /\
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
      (ps x) = x`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
    `ts:(num->((A->complex)->complex)^2^2)->bool`;
    `nu2:(((B->complex)->complex)^2^2)measure_space`;
    `\t. (w:((B->complex)->complex)^2^2->real)
           ((ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
             (group_mul (product_group (0..SUC n)
                       (\j. general_linear_group(infinite_adele_ring k)))
                     t x))`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`nu2:(((B->complex)->complex)^2^2)measure_space`;
    `(\t. (w:((B->complex)->complex)^2^2->real)
           ((ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
             (group_mul (product_group (0..SUC n)
                       (\j. general_linear_group(infinite_adele_ring k)))
                     t x))) o
     (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
    `\s. (w:((B->complex)->complex)^2^2->real)
           (group_mul (general_linear_group(infinite_adele_ring l)) s
              ((ps:(num->((A->complex)->complex)^2^2)->
                  ((B->complex)->complex)^2^2) x))`]
   MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(s:((B->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (product_group (0..SUC n)
                  (\j. general_linear_group(infinite_adele_ring k)))
        ((th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) s)
        x =
      th (group_mul (general_linear_group(infinite_adele_ring l)) s
            ((ps:(num->((A->complex)->complex)^2^2)->
                 ((B->complex)->complex)^2^2) x))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun t -> try fst(dest_const(fst(strip_comb
    (concl t)))) = "twisted_section_fn_on" with Failure _ -> false)) THEN
  REWRITE_TAC[twisted_section_fn_on] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(infinite_adele_ring l))
      (group_inv (general_linear_group(infinite_adele_ring l))
         ((ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
            x))
      (group_mul (general_linear_group(infinite_adele_ring l)) d
         ((sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
            (ps x))) =
    ps(RESTRICTION (0..SUC n)
          (\j. group_mul (general_linear_group(infinite_adele_ring k))
                 (group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv (general_linear_group(infinite_adele_ring k))
                      (x j))
                   ((th:((B->complex)->complex)^2^2->num->
                        ((A->complex)->complex)^2^2) d j))
                 (x((j + 1) MOD (n + 2)))))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
     ((th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
      (group_mul (general_linear_group(infinite_adele_ring l))
      (group_inv (general_linear_group(infinite_adele_ring l)) (ps x))
      (group_mul (general_linear_group(infinite_adele_ring l)) d
         ((sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
            (ps x)))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    AP_TERM_TAC THEN ASM_SIMP_TAC[]]);;

let SPM_TUBE_UNIFORM =
 prove
 (`!(top1:A topology) (top2:B topology) (Fz:A#B->complex) K x0 e.
   compact_in top1 K /\ x0 IN topspace top2 /\ &0 < e /\
   continuous_map (prod_topology top1 top2,euclidean) Fz
   ==> ?V. open_in top2 V /\ x0 IN V /\
           !c x. c IN K /\ x IN V ==> norm(Fz(c,x) - Fz(c,x0)) < e`,
REPEAT STRIP_TAC THEN
SUBGOAL_THEN
 `continuous_map (prod_topology (subtopology top1 K) top2,euclidean)
    (\z:A#B. (Fz:A#B->complex) z - Fz(FST z,x0))` ASSUME_TAC THENL
 [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
  REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\z:A#B. (Fz:A#B->complex)(FST z,x0)) = Fz o (\z. FST z,x0)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top1:A topology) (top2:B topology)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST;
                  CONTINUOUS_MAP_CONST];
  ALL_TAC] THEN
ABBREV_TAC
 `B = {z | z IN topspace(prod_topology (subtopology top1 K) top2) /\
           (\z:A#B. (Fz:A#B->complex) z - Fz(FST z,x0)) z IN
           (:complex) DIFF ball(Cx(&0),e)}` THEN
SUBGOAL_THEN `closed_in (prod_topology (subtopology top1 K) top2)
                (B:A#B->bool)` ASSUME_TAC THENL
 [EXPAND_TAC "B" THEN MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclidean:(complex)topology` THEN
  ASM_REWRITE_TAC[CLOSED_IN_EUCLIDEAN] THEN
  SIMP_TAC[CLOSED_DIFF; CLOSED_UNIV; OPEN_BALL];
  ALL_TAC] THEN
SUBGOAL_THEN `closed_in top2 (IMAGE SND (B:A#B->bool))` ASSUME_TAC THENL
 [MP_TAC(ISPECL [`subtopology top1 (K:A->bool)`; `top2:B topology`]
    CLOSED_MAP_SND) THEN
  ASM_SIMP_TAC[COMPACT_SPACE_SUBTOPOLOGY; closed_map];
  ALL_TAC] THEN
EXISTS_TAC `topspace top2 DIFF IMAGE SND (B:A#B->bool)` THEN
REPEAT CONJ_TAC THENL
 [ASM_SMT_TAC[closed_in];
  ASM_REWRITE_TAC[IN_DIFF; IN_IMAGE; NOT_EXISTS_THM] THEN
  EXPAND_TAC "B" THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FST; SND; IN_DIFF; IN_UNIV;
              IN_BALL] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL; DIST_REFL];
  REWRITE_TAC[IN_DIFF; IN_IMAGE; NOT_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `(c:A,x:B)`) THEN
  EXPAND_TAC "B" THEN
  REWRITE_TAC[IN_ELIM_THM; FST; SND; IN_DIFF; IN_UNIV; IN_BALL; dist;
              COMPLEX_SUB_LZERO; NORM_NEG; TOPSPACE_PROD_TOPOLOGY;
              IN_CROSS; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
  ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET; REAL_NOT_LT]]);;

let SPM_INTEGRAL_NORM_BOUND_SUPPORT =
 prove
 (`!m (h:A->complex) s b.
      s IN measure_finite m /\ measure_integrable m h /\
      (!x. x IN measure_carrier m ==> norm(h x) <= b) /\
      (!x. x IN measure_carrier m /\ ~(x IN s) ==> h x = Cx(&0))
      ==> norm(measure_integral m h) <= &2 * b * measure_value m s`,
  let K3X_NNEG = prove
 (`!m (f:A->real).
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_real_integrable m f
        ==> &0 <= measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
  MATCH_MP_TAC REAL_INTEGRAL_POS THEN
  ASM_SIMP_TAC[MEASURE_VALUE_POS]) in
REPEAT STRIP_TAC THEN
SUBGOAL_THEN
 `!i. 1 <= i /\ i <= dimindex(:2)
      ==> abs(measure_integral m (h:A->complex)$i) <=
          b * measure_value m s`
ASSUME_TAC THENL
 [REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`; `i:num`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `b:real`]
    MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
    `\x:A. if x IN s then (b:real) else &0`;
    `\x. (h:A->complex) x$i`] MEASURE_REAL_INTEGRAL_SUB)) THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
    `\x:A. if x IN s then (b:real) else &0`;
    `\x. (h:A->complex) x$i`] MEASURE_REAL_INTEGRAL_ADD)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m
        ==> abs((h:A->complex) x$i) <= if x IN s then b else &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((h:A->complex) x)` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM];
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT; REAL_ABS_0;
                   REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
    `\x:A. (if x IN s then (b:real) else &0) + (h:A->complex) x$i`]
    K3X_NNEG)) THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
    `\x:A. (if x IN s then (b:real) else &0) - (h:A->complex) x$i`]
    K3X_NNEG)) THEN
  ASM_SIMP_TAC[REAL_ARITH
    `abs(y:real) <= b ==> &0 <= b - y /\ &0 <= b + y`] THEN
  REAL_ARITH_TAC;
  ALL_TAC] THEN
MATCH_MP_TAC REAL_LE_TRANS THEN
EXISTS_TAC
 `sum(1..dimindex(:2)) (\i. abs(measure_integral m (h:A->complex)$i))` THEN
REWRITE_TAC[NORM_LE_L1] THEN REWRITE_TAC[DIMINDEX_2; SUM_2] THEN
MATCH_MP_TAC(REAL_ARITH `(x:real) <= c /\ y <= c ==> x + y <= &2 * c`) THEN
CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);;

let SPM_ITLIST_GROUP_MUL_CONTINUOUS =
 prove
 (`!(G:A group) (top:A topology) (top':B topology) (f:B->num->A) m b.
   topological_group G top /\
   (!j. j < m ==> continuous_map (top',top) (\x. f x j)) /\
   continuous_map (top',top) b
   ==> continuous_map (top',top)
         (\x. ITLIST (group_mul G) (list_of_seq (f x) m) (b x))`,
GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
INDUCT_TAC THEN REWRITE_TAC[list_of_seq; ITLIST; ITLIST_EXTRA] THENL
 [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `j < m ==> j < SUC m`] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[ARITH_RULE `m < SUC m`]]);;

let K3X_TG = prove
 (`!k:A ring. topological_group (general_linear_group(infinite_adele_ring k))
   (general_linear_topology (infinite_adele_ring k) (infinite_adele_topology
     k):(((A->complex)->complex)^2^2)topology)`,
  GEN_TAC THEN MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
  MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  REWRITE_TAC[topological_ring] THEN SIMP_TAC[ETA_AX]);;

let SPM_SNOC_CONTINUOUS =
prove
 (`!(k:A ring) n.
   continuous_map
    (prod_topology (product_topology (0..n) (\j:num. (general_linear_topology
      (infinite_adele_ring k) (infinite_adele_topology
        k):(((A->complex)->complex)^2^2)topology))) (general_linear_topology
          (infinite_adele_ring k) (infinite_adele_topology
            k):(((A->complex)->complex)^2^2)topology),
     product_topology (0..SUC n) (\j:num. (general_linear_topology
       (infinite_adele_ring k) (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology)))
    (\z. \j. if j = SUC n
             then group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv (general_linear_group(infinite_adele_ring k))
                     (ITLIST (group_mul
                       (general_linear_group(infinite_adele_ring k)))
                       (list_of_seq (FST z) (n + 1)) (group_id
                         (general_linear_group(infinite_adele_ring k)))))
                   (SND z)
             else FST z j)`,
REPEAT GEN_TAC THEN MP_TAC(SPEC `k:A ring` K3X_TG) THEN DISCH_TAC THEN
REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
            TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM; IN_CROSS;
            TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT] THEN
REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; o_THM] THEN
CONJ_TAC THENL
 [MAP_EVERY X_GEN_TAC [`c:num->((A->complex)->complex)^2^2`;
                       `h:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(j = SUC n) /\ ~((j:num) <= n)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((j:num) <= SUC n)` THEN MESON_TAC[LE; LE_REFL];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = SUC n` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPM_ITLIST_GROUP_MUL_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\z:(num->((A->complex)->complex)^2^2)#((A->complex)->complex)^2^2.
         FST z i) =
        (\x:num->((A->complex)->complex)^2^2. x i) o FST`
       SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology (0..n) (\j:num. (general_linear_topology
        (infinite_adele_ring k) (infinite_adele_topology
          k):(((A->complex)->complex)^2^2)topology))` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MP_TAC(ISPECL [`\j:num. (general_linear_topology (infinite_adele_ring
        k) (infinite_adele_topology
          k):(((A->complex)->complex)^2^2)topology)`; `0..n`; `i:num`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[IN_NUMSEG; LE_0] THEN
      ANTS_TAC THENL [UNDISCH_TAC `(i:num) < n + 1` THEN ARITH_TAC; ALL_TAC]
        THEN
      REWRITE_TAC[o_DEF; ETA_AX];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GROUP_ID]];
    SUBGOAL_THEN `(j:num) <= n` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(j = SUC n)`; `(j:num) <= SUC n`] THEN
      MESON_TAC[LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z:(num->((A->complex)->complex)^2^2)#((A->complex)->complex)^2^2. FST
       z j) =
      (\x:num->((A->complex)->complex)^2^2. x j) o FST`
     SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology (0..n) (\j:num. (general_linear_topology
      (infinite_adele_ring k) (infinite_adele_topology
        k):(((A->complex)->complex)^2^2)topology))` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\j:num. (general_linear_topology (infinite_adele_ring k)
      (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
        `0..n`; `j:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0; o_DEF; ETA_AX]]]);;

let SPM_SNOC_TOPSPACE =
 prove
 (`!(k:A ring) n (c:num->((A->complex)->complex)^2^2)
  (X:((A->complex)->complex)^2^2).
   c IN topspace(product_topology (0..n)
          (\j:num. general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k))) /\
   X IN group_carrier(general_linear_group(infinite_adele_ring k))
   ==> (\j. if j = SUC n then X else c j) IN
         topspace(product_topology (0..SUC n)
          (\j:num. general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k))) /\
       RESTRICTION (0..n) (\j. if j = SUC n then X else c j) = c`,
REPEAT GEN_TAC THEN
REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
            EXTENSIONAL; o_DEF; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
            IN_NUMSEG; LE_0; FUN_EQ_THM; RESTRICTION] THEN
REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_ARITH_TAC);;

let SPM_K_EXISTS =
  let SPM_K_COMPACT =
 prove
 (`!(tops:num->B topology) n (c:(num->B)->bool).
   compact_in (product_topology (0..SUC n) tops) c
   ==> compact_in (product_topology (0..n) tops)
         (cartesian_product (0..n) (\j. IMAGE (\y:num->B. y j) c)) /\
       (!y. y IN c
            ==> RESTRICTION (0..n) y IN
                cartesian_product (0..n) (\j. IMAGE (\y:num->B. y j) c))`,
REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
 [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `product_topology (0..SUC n) (tops:num->B topology)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_IMAGE] THEN
  MESON_TAC[]]) in
  let SPM_PI_RECT =
 prove
 (`!n (m:A measure_space) (s:num->A->bool).
   (!j. j <= n ==> s j IN measure_finite m)
   ==> cartesian_product (0..n) s IN measure_finite (pi_measure n m)`,
INDUCT_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[pi_measure] THENL
 [MP_TAC(ISPECL [`\a:A. \j:num. if j = 0 then a else ARB`;
                 `cartesian_product (0..0) (\j:num. measure_carrier (m:A
                   measure_space))`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG; LE_0;
     LE] THEN
    SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN DISCH_TAC
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0; LE] THEN
  CONJ_TAC THENL [DISJ2_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN measure_carrier m /\
                 (\j:num. if j = 0 then x else ARB) IN cartesian_product
                   (0..0) s <=>
                 x IN (s:num->A->bool) 0`
   (fun th -> REWRITE_TAC[th; SET_RULE `{x:A | x IN t} = t`] THEN
     ASM_REWRITE_TAC[]) THEN
  GEN_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG; LE_0;
    LE;
              FORALL_UNWIND_THM2] THEN
  SIMP_TAC[] THEN ASM SET_TAC[];
  MP_TAC(ISPECL [`\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p
    j`;
                 `cartesian_product (0..SUC n) (\j:num. measure_carrier (m:A
                   measure_space))`;
                 `prod_measure (pi_measure n (m:A measure_space)) m`]
                   PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
     PI_MEASURE_CARRIER] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG; LE_0]
      THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[LE_REFL; ARITH_RULE `~(i <= SUC n) ==> ~(i <= n)`;
                  ARITH_RULE `i <= SUC n /\ ~(i = SUC n) ==> i <= n`];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN `!j. j <= SUC n ==> (s:num->A->bool) j SUBSET measure_carrier
    m`
    ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER]; ALL_TAC]
      THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
  CONJ_TAC THENL [DISJ2_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{p | p IN measure_carrier (prod_measure (pi_measure n m) m) /\
                 (\j:num. if j = SUC n then SND p else FST p j) IN
                 cartesian_product (0..SUC n) s} =
                cartesian_product (0..n) s CROSS (s:num->A->bool) (SUC n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND;
                PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER] THEN
    MAP_EVERY X_GEN_TAC [`x:num->A`; `a:A`] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG; LE_0]
      THEN
    REWRITE_TAC[LE; DE_MORGAN_THM; TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q
      ==> r)`;
                TAUT `(p /\ q ==> r) <=> (p ==> q ==> r)`; FORALL_AND_THM;
                FORALL_UNWIND_THM2] THEN
    SIMP_TAC[ARITH_RULE `i <= n ==> (i = SUC n <=> F)`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LE]) THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`pi_measure n (m:A measure_space)`; `m:A measure_space`;
                   `cartesian_product (0..n) (s:num->A->bool)`;
                     `(s:num->A->bool) (SUC n)`]
      PROD_MEASURE_RECTANGLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`];
        ASM_SIMP_TAC[LE_REFL]];
      SIMP_TAC[]]]]) in
 prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space) n
 (c:(num->((A->complex)->complex)^2^2)->bool).
   compact_in (product_topology (0..SUC n)
    (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k))) c /\
   (!c'. compact_in (general_linear_topology (infinite_adele_ring (k:A ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) c' ==>
      c' IN measure_finite mu)
   ==> ?K. compact_in (product_topology (0..n)
    (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k))) K /\ K IN measure_finite (pi_measure n
         mu) /\
           (!y. y IN c ==> RESTRICTION (0..n) y IN K)`,
REPEAT STRIP_TAC THEN
EXISTS_TAC `cartesian_product (0..n) (\j. IMAGE
  (\y:num->((A->complex)->complex)^2^2. y j) c)` THEN
MP_TAC(ISPECL [`\j:num. (general_linear_topology (infinite_adele_ring (k:A
  ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
      `n:num`; `c:(num->((A->complex)->complex)^2^2)->bool`] SPM_K_COMPACT)
        THEN
ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
MATCH_MP_TAC SPM_PI_RECT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `product_topology (0..SUC n)
    (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology
         k)):(num->((A->complex)->complex)^2^2)topology` THEN
ASM_REWRITE_TAC[] THEN
MP_TAC(ISPECL [`\j:num. (general_linear_topology (infinite_adele_ring (k:A
  ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
      `0..SUC n`; `j:num`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
REWRITE_TAC[IN_NUMSEG] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let K3X_MEAS = prove
 (`!(top:A topology) m (q:A->real^N).
        measure_carrier m SUBSET topspace top /\
        (!u. open_in top u
             ==> {x | x IN measure_carrier m /\ x IN u} IN
                 measure_sets m) /\
        continuous_map (top,euclidean) q
        ==> measure_measurable m q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{x | x IN topspace top /\ (q:A->real^N) x IN v}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN
    ASM_REWRITE_TAC[OPEN_IN_EUCLIDEAN];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM SET_TAC[]]);;

let SPM_INTEGRABLE_CONT_SUPPORT =
prove
 (`!(top:A topology) (m:A measure_space) (h:A->complex) (K:A->bool).
     compact_in top K /\ K IN measure_finite m /\
     measure_carrier m = topspace top /\
     (!u. open_in top u ==> u IN measure_sets m) /\
     continuous_map (top,euclidean) h /\
     (!x. x IN topspace top /\ ~(x IN K) ==> h x = Cx(&0))
     ==> measure_integrable m h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u. open_in top u
      ==> {x:A | x IN measure_carrier m /\ x IN u} IN measure_sets m`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{x:A | x IN topspace top /\ x IN u} = u`
      (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier m SUBSET topspace(top:A topology)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `?b. !x. x IN K ==> norm((h:A->complex) x) <= b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `euclidean:(real^2)topology`;
                   `h:A->complex`; `K:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclideanreal) (\x. (h:A->complex) x$i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC K3X_MEAS THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. abs((h:A->complex) x$i)`;
                 `\x:A. if x IN K then (b:real) else &0`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC K3X_MEAS THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((h:A->complex) x)` THEN
      REWRITE_TAC[COMPONENT_LE_NORM] THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `(h:A->complex) x = Cx(&0)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT; REAL_ABS_0;
                  REAL_LE_REFL]]]);;

let SPM_K3_FIB_CONT =
  let SPM_CONTINUOUS_PARAM_INTEGRAL =
 prove
 (`!(m:A measure_space) (top1:A topology) (top2:B topology)
  (Xi:A#B->complex) K.
   compact_in top1 K /\ K IN measure_finite m /\
   measure_carrier m = topspace top1 /\
   continuous_map (prod_topology top1 top2,euclidean) Xi /\
   (!c x. c IN topspace top1 /\ ~(c IN K) /\ x IN topspace top2
          ==> Xi(c,x) = Cx(&0)) /\
   (!x. x IN topspace top2 ==> measure_integrable m (\c. Xi(c,x)))
   ==> continuous_map (top2,euclidean)
         (\x. measure_integral m (\c. Xi(c,x)))`,
REPEAT STRIP_TAC THEN
REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC;
            MBALL_EUCLIDEAN; IN_BALL] THEN
X_GEN_TAC `x0:B` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
ABBREV_TAC `M = measure_value (m:A measure_space) K` THEN
SUBGOAL_THEN `&0 <= (M:real)` ASSUME_TAC THENL
 [EXPAND_TAC "M" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
MP_TAC(ISPECL [`top1:A topology`; `top2:B topology`; `Xi:A#B->complex`;
               `K:A->bool`; `x0:B`; `r / (&2 * (M + &1))`]
  SPM_TUBE_UNIFORM) THEN
ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= (M:real) ==> &0 < &2 * (M + &1)`]
  THEN
DISCH_THEN(X_CHOOSE_THEN `V:B->bool` STRIP_ASSUME_TAC) THEN
EXISTS_TAC `V:B->bool` THEN ASM_REWRITE_TAC[] THEN
X_GEN_TAC `y:B` THEN DISCH_TAC THEN
SUBGOAL_THEN `(y:B) IN topspace top2` ASSUME_TAC THENL
 [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
MP_TAC(ISPECL [`m:A measure_space`; `\c:A. (Xi:A#B->complex)(c,y)`;
               `\c:A. (Xi:A#B->complex)(c,x0)`] MEASURE_INTEGRAL_SUB) THEN
ASM_SIMP_TAC[] THEN STRIP_TAC THEN
ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[dist] THEN
FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
MATCH_MP_TAC REAL_LET_TRANS THEN
EXISTS_TAC `&2 * r / (&2 * (M + &1)) * M` THEN CONJ_TAC THENL
 [EXPAND_TAC "M" THEN MATCH_MP_TAC SPM_INTEGRAL_NORM_BOUND_SUPPORT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `c:A` THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `(c:A) IN K` THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_LE_DIV;
                   REAL_LT_IMP_LE; REAL_ARITH `&0 <= (M:real) ==> &0 <= &2 *
                     (M +
                     &1)`]];
    ASM_SIMP_TAC[COMPLEX_SUB_REFL]];
  ASM_SIMP_TAC[REAL_FIELD
   `&0 <= M /\ &0 < r ==> &2 * r / (&2 * (M + &1)) * M = r * M / (M + &1)`]
  THEN ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> (r * (x:real) < r <=> r * x < r *
    &1)`;
                    REAL_LT_LMUL_EQ; REAL_LT_LDIV_EQ;
                    REAL_ARITH `&0 <= (M:real) ==> &0 < M + &1`] THEN
  REAL_ARITH_TAC]) in
  let K3X_TSIA = prove
 (`!(k:A ring). topspace(infinite_adele_topology k) =
                ring_carrier(infinite_adele_ring k)`,
  GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
  MATCH_MP_TAC(SET_RULE
   `(t:((A->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
              INFINITE_ADELE_RING] THEN
  SET_TAC[]) in
  let SPM_GL2_SIGMA =
prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space).
   number_field k /\
   measure_carrier mu =
     group_carrier(general_linear_group(infinite_adele_ring k)) /\
   (!c. compact_in (general_linear_topology (infinite_adele_ring (k:A ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) c ==>
      c IN measure_finite mu)
   ==> second_countable (general_linear_topology (infinite_adele_ring (k:A
     ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) /\
      sigma_finite_measure mu`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `second_countable (general_linear_topology (infinite_adele_ring
  (k:A ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`
      ASSUME_TAC THENL
 [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
  ASM_SIMP_TAC[K3X_TSIA; SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
  ALL_TAC] THEN
ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THEN
EXISTS_TAC `(general_linear_topology (infinite_adele_ring (k:A ring))
    (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)` THEN
ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
 [MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
               HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
               LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY];
  MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
  REWRITE_TAC[K3X_TSIA; HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY]]) in
 prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space) n
    (Q:(num->((A->complex)->complex)^2^2)->complex)
    (C:(num->((A->complex)->complex)^2^2)->bool).
     number_field k /\
     measure_carrier mu =
       group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. borel_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) s
          ==> s IN measure_sets mu) /\
     (!c. compact_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) c
          ==> c IN measure_finite mu) /\
     continuous_map (product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)),euclidean) Q /\
     compact_in (product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) C /\
     (!x. x IN topspace(product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) /\ ~(x IN C) ==> Q x = Cx(&0))
     ==> (!h. h IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> measure_integrable (pi_measure n mu)
                   (\c. Q (\j. if j = SUC n
                             then group_mul
                                   (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq c (n + 1))
                                       (group_id
                                       (general_linear_group(infinite_adele_ring
                                         k)))))
                                   h
                             else c j))) /\
         continuous_map ((general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology),euclidean)
          (\h. measure_integral (pi_measure n mu)
                (\c. Q (\j. if j = SUC n
                             then group_mul
                                   (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq c (n + 1))
                                       (group_id
                                       (general_linear_group(infinite_adele_ring
                                         k)))))
                                   h
                             else c j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mu:(((A->complex)->complex)^2^2)measure_space`;
                 `n:num`; `C:(num->((A->complex)->complex)^2^2)->bool`]
    SPM_K_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(num->((A->complex)->complex)^2^2)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `mu:(((A->complex)->complex)^2^2)measure_space`]
    SPM_GL2_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. open_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) u
                    ==> u IN measure_sets mu`
  ASSUME_TAC THENL [ASM_MESON_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. open_in (product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) u
        ==> u IN measure_sets
              (pi_measure n (mu:(((A->complex)->complex)^2^2)measure_space))`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:(num->((A->complex)->complex)^2^2)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOREL_IN_PI_MEASURE_SETS THEN
    EXISTS_TAC `(general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)` THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:num->((A->complex)->complex)^2^2. c IN topspace(product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)))
        ==> ITLIST (group_mul (general_linear_group(infinite_adele_ring k)))
              (list_of_seq c (n + 1))
              (group_id (general_linear_group(infinite_adele_ring k))) IN
            group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^2^2)group`;
      `(general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
      `product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
           k)):(num->((A->complex)->complex)^2^2)topology`;
      `\x:num->((A->complex)->complex)^2^2. x`; `n + 1`;
      `\x:num->((A->complex)->complex)^2^2.
         group_id(general_linear_group(infinite_adele_ring (k:A ring)))
           :((A->complex)->complex)^2^2`]
     SPM_ITLIST_GROUP_MUL_CONTINUOUS) THEN
    REWRITE_TAC[K3X_TG; CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GROUP_ID] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
      REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:num->((A->complex)->complex)^2^2) (x:((A->complex)->complex)^2^2).
      c IN topspace(product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) /\ ~(c IN K) /\
          x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> (Q:(num->((A->complex)->complex)^2^2)->complex) (\j. if j = SUC n
                     then group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group(infinite_adele_ring k))
                             (ITLIST (group_mul
                               (general_linear_group(infinite_adele_ring k)))
                               (list_of_seq c (n + 1))
                               (group_id
                               (general_linear_group(infinite_adele_ring k)))))
                           x
                     else c j) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`;
      `c:num->((A->complex)->complex)^2^2`;
      `group_mul (general_linear_group(infinite_adele_ring k))
         (group_inv (general_linear_group(infinite_adele_ring k))
           (ITLIST (group_mul (general_linear_group(infinite_adele_ring k)))
              (list_of_seq (c:num->((A->complex)->complex)^2^2) (n + 1))
              (group_id (general_linear_group(infinite_adele_ring k)))))
         (x:((A->complex)->complex)^2^2)`] SPM_SNOC_TOPSPACE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; STRIP_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology (product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)))
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology),
      euclidean)
     (\z. (Q:(num->((A->complex)->complex)^2^2)->complex)
            (\j. if j = SUC n
                     then group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group(infinite_adele_ring k))
                             (ITLIST (group_mul
                               (general_linear_group(infinite_adele_ring k)))
                               (list_of_seq (FST z) (n + 1))
                               (group_id
                               (general_linear_group(infinite_adele_ring k)))))
                           (SND z)
                     else FST z j))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `n:num`] SPM_SNOC_CONTINUOUS) THEN
    DISCH_THEN(fun sn -> MP_TAC(MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ sn
      (ASSUME `continuous_map (product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)),euclidean)
           (Q:(num->((A->complex)->complex)^2^2)->complex)`)))) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `h:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC SPM_INTEGRABLE_CONT_SUPPORT THEN
    EXISTS_TAC `product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
           k)):(num->((A->complex)->complex)^2^2)topology` THEN
    EXISTS_TAC `K:(num->((A->complex)->complex)^2^2)->bool` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REWRITE_TAC[PI_MEASURE_CARRIER; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `continuous_map (product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)),euclidean)
         (((\z. (Q:(num->((A->complex)->complex)^2^2)->complex)
            (\j. if j = SUC n
                     then group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group(infinite_adele_ring k))
                             (ITLIST (group_mul
                               (general_linear_group(infinite_adele_ring k)))
                               (list_of_seq (FST z) (n + 1))
                               (group_id
                               (general_linear_group(infinite_adele_ring k)))))
                           (SND z)
                     else FST z j))) o
          (\c:num->((A->complex)->complex)^2^2.
            (c,(h:((A->complex)->complex)^2^2))))`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
           k)):(num->((A->complex)->complex)^2^2)topology)
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`
           THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                        CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
        REWRITE_TAC[o_DEF; FST; SND]];
      ASM_SMT_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`pi_measure n
      (mu:(((A->complex)->complex)^2^2)measure_space)`; `product_topology (0..n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
           k)):(num->((A->complex)->complex)^2^2)topology`;
               `(general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
      `\z:(num->((A->complex)->complex)^2^2)#((A->complex)->complex)^2^2.
        (Q:(num->((A->complex)->complex)^2^2)->complex)
            (\j. if j = SUC n
                     then group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group(infinite_adele_ring k))
                             (ITLIST (group_mul
                               (general_linear_group(infinite_adele_ring k)))
                               (list_of_seq (FST z) (n + 1))
                               (group_id
                               (general_linear_group(infinite_adele_ring k)))))
                           (SND z)
                     else FST z j)`;
      `K:(num->((A->complex)->complex)^2^2)->bool`]
      SPM_CONTINUOUS_PARAM_INTEGRAL) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REWRITE_TAC[PI_MEASURE_CARRIER; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_SMT_TAC[];
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_SIMP_TAC[]]]);;

let SPM_K3_BETA = prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space) n
    (Q:(num->((A->complex)->complex)^2^2)->complex)
    (C:(num->((A->complex)->complex)^2^2)->bool).
     (!c. compact_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) c
          ==> c IN measure_finite mu) /\
     compact_in (product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) C /\
     (!x. x IN topspace(product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) /\ ~(x IN C) ==> Q x = Cx(&0))
     ==> ?beta. (!c. c IN cartesian_product (0..n)
                       (\j. group_carrier
                              (general_linear_group(infinite_adele_ring k)))
                     ==> &0 <= beta c) /\
                measure_real_integrable (pi_measure n mu) beta /\
                (!c h. c IN cartesian_product (0..n)
                         (\j. group_carrier
                                (general_linear_group(infinite_adele_ring k)))
                                  /\
                       h IN group_carrier
                              (general_linear_group(infinite_adele_ring k)) /\
                       ~(Q (\j. if j = SUC n then h else c j) = Cx(&0))
                       ==> beta c = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mu:(((A->complex)->complex)^2^2)measure_space`;
                 `n:num`; `C:(num->((A->complex)->complex)^2^2)->bool`]
    SPM_K_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(num->((A->complex)->complex)^2^2)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\c:num->((A->complex)->complex)^2^2.
                if c IN (K:(num->((A->real^2)->real^2)^2^2)->bool) then
                  (&1:real) else (&0:real)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`pi_measure n
      (mu:(((A->complex)->complex)^2^2)measure_space)`;
                   `K:(num->((A->complex)->complex)^2^2)->bool`; `(&1:real)`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                                TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`;
      `c:num->((A->complex)->complex)^2^2`;
      `h:((A->complex)->complex)^2^2`] SPM_SNOC_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(c:num->((A->complex)->complex)^2^2) IN K`
      (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `(\j. if j = SUC n then h else (c:num->((A->complex)->complex)^2^2) j)
      IN C`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]);;

let SPM_K3_W1 =
  let SPM_K3_FIB_SUPPORT =
  let itlist_in = prove
   (`!(G:A group) l b.
        ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
        ==> ITLIST (group_mul G) l b IN group_carrier G`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; ALL; GROUP_MUL]) in
  let itlist_mul = prove
   (`!(G:A group) l b.
        ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
        ==> ITLIST (group_mul G) l b =
            group_mul G (ITLIST (group_mul G) l (group_id G)) b`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP_TAC[ITLIST; ALL; GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; itlist_in; GROUP_ID]) in
  let all_seq = prove
   (`!(P:A->bool) d k. ALL P (list_of_seq d k) <=> !i. i < k ==> P (d i)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]) in
  let seq_eq = prove
   (`!(f:num->A) g k. (!i. i < k ==> f i = g i)
                      ==> list_of_seq f k = list_of_seq g k`,
    (* ANT/algmisc.ml *)
    ACCEPT_TAC LIST_OF_SEQ_EQ_ON) in
  let los2 = prove
   (`!(f:num->A) n.
        list_of_seq f (n + 2) = APPEND (list_of_seq f (n + 1)) [f (n + 1)]`,
    REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`; list_of_seq]) in
  prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space) n
    (Q:(num->((A->complex)->complex)^2^2)->complex)
    (C:(num->((A->complex)->complex)^2^2)->bool).
     measure_carrier mu =
       group_carrier(general_linear_group(infinite_adele_ring k)) /\
     compact_in (product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) C /\
     (!x. x IN topspace(product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) /\ ~(x IN C) ==> Q x = Cx(&0))
     ==> compact_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology)
           (IMAGE (\t. ITLIST (group_mul
                         (general_linear_group(infinite_adele_ring k)))
                         (list_of_seq t (n + 2))
                         (group_id
                           (general_linear_group(infinite_adele_ring k)))) C) /\
         !h. h IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             ~(h IN IMAGE (\t. ITLIST (group_mul
                         (general_linear_group(infinite_adele_ring k)))
                         (list_of_seq t (n + 2))
                         (group_id
                           (general_linear_group(infinite_adele_ring k)))) C)
             ==> measure_integral (pi_measure n mu)
                   (\c. Q (\j. if j = SUC n
                             then group_mul
                                   (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq c (n + 1))
                                       (group_id
                                       (general_linear_group(infinite_adele_ring
                                         k)))))
                                   h
                             else c j)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
           k)):(num->((A->complex)->complex)^2^2)topology`
    THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^2^2)group`;
      `(general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
      `product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
           k)):(num->((A->complex)->complex)^2^2)topology`;
      `\x:num->((A->complex)->complex)^2^2. x`; `n + 2`;
      `\x:num->((A->complex)->complex)^2^2.
         group_id(general_linear_group(infinite_adele_ring (k:A ring)))
           :((A->complex)->complex)^2^2`]
     SPM_ITLIST_GROUP_MUL_CONTINUOUS) THEN
    REWRITE_TAC[K3X_TG; CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GROUP_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
    REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `h:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`pi_measure n (mu:(((A->complex)->complex)^2^2)measure_space)`;
    `\c:num->((A->complex)->complex)^2^2.
       (Q:(num->((A->complex)->complex)^2^2)->complex)
          (\j. if j = SUC n
               then group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k))
                       (ITLIST (group_mul
                         (general_linear_group(infinite_adele_ring k)))
                         (list_of_seq c (n + 1))
                         (group_id (general_linear_group(infinite_adele_ring
                           k)))))
                     h
               else c j)`;
    `\c:num->((A->complex)->complex)^2^2. vec 0:complex`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MEASURE_INTEGRAL_0; COMPLEX_VEC_0]] THEN
  X_GEN_TAC `c:num->((A->complex)->complex)^2^2` THEN
  ASM_REWRITE_TAC[PI_MEASURE_CARRIER; COMPLEX_VEC_0] THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = ITLIST (group_mul (general_linear_group(infinite_adele_ring k)))
          (list_of_seq (c:num->((A->complex)->complex)^2^2) (n + 1))
          (group_id (general_linear_group(infinite_adele_ring k)))` THEN
  SUBGOAL_THEN
   `!i. i < n + 1
        ==> (c:num->((A->complex)->complex)^2^2) i IN
            group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; IN_NUMSEG;
                                LE_0]) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC itlist_in THEN
    ASM_REWRITE_TAC[all_seq; GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = group_mul (general_linear_group(infinite_adele_ring k))
          (group_inv (general_linear_group(infinite_adele_ring k))
             (P:((A->complex)->complex)^2^2)) h` THEN
  SUBGOAL_THEN
   `(X:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
    `c:num->((A->complex)->complex)^2^2`;
    `X:((A->complex)->complex)^2^2`] SPM_SNOC_TOPSPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun t ->
    try fst(dest_var(rator(lhs(snd(dest_imp(snd(dest_forall(concl t))))))))
        = "Q" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~((h:((A->complex)->complex)^2^2) IN
      IMAGE (\t. ITLIST (group_mul
                         (general_linear_group(infinite_adele_ring k)))
                         (list_of_seq t (n + 2))
                         (group_id
                           (general_linear_group(infinite_adele_ring k)))) C)`
                             THEN
  REWRITE_TAC[IN_IMAGE; TAUT `(~p ==> F) <=> p`] THEN
  EXISTS_TAC
   `\j. if j = SUC n then (X:((A->complex)->complex)^2^2)
        else (c:num->((A->complex)->complex)^2^2) j` THEN
  ASM_REWRITE_TAC[los2] THEN
  SUBGOAL_THEN
   `list_of_seq (\j. if j = SUC n then (X:((A->complex)->complex)^2^2)
                     else (c:num->((A->complex)->complex)^2^2) j) (n + 1) =
    list_of_seq c (n + 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC seq_eq THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE `i < n + 1 ==> ~(i = SUC n)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(if n + 1 = SUC n then (X:((A->complex)->complex)^2^2)
     else (c:num->((A->complex)->complex)^2^2) (n + 1)) = X`
  SUBST1_TAC THENL [REWRITE_TAC[ARITH_RULE `n + 1 = SUC n`]; ALL_TAC] THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) itlist_mul (rand w))) THEN
  ASM_REWRITE_TAC[all_seq; BETA_THM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "X" THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
 prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space) n
    (Q:(num->((A->complex)->complex)^2^2)->complex)
    (C:(num->((A->complex)->complex)^2^2)->bool)
    (gam:((A->complex)->complex)^2^2)
    (nu:(((A->complex)->complex)^2^2)measure_space).
     number_field k /\
     measure_carrier mu =
       group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. borel_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) s
          ==> s IN measure_sets mu) /\
     (!c. compact_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) c
          ==> c IN measure_finite mu) /\
     compact_in (product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) C /\
     (!x. x IN topspace(product_topology (0..SUC n)
      (\j:num. general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k))) /\ ~(x IN C) ==> Q x = Cx(&0)) /\
     gam IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_unit (infinite_adele_ring k)
      (ring_sub (infinite_adele_ring k)
        (ring_pow (infinite_adele_ring k)
          (ring_matrix_trace (infinite_adele_ring k) gam) 2)
        (ring_mul (infinite_adele_ring k)
          (ring_of_num (infinite_adele_ring k) 4)
          (ring_matrix_det (infinite_adele_ring k) gam))) /\
     haar_measure (subgroup_generated
        (general_linear_group(infinite_adele_ring k))
        (group_centralizer (general_linear_group(infinite_adele_ring k))
           {gam}))
      (subtopology (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology)
        (group_centralizer (general_linear_group(infinite_adele_ring k))
           {gam})) nu
     ==> ?w1. (!h. h IN group_carrier(general_linear_group(infinite_adele_ring
       k))
                   ==> &0 <= w1 h) /\
              measure_real_integrable mu w1 /\
              (!h. h IN group_carrier(general_linear_group(infinite_adele_ring
                k)) /\
                   ~(measure_integral (pi_measure n mu)
                      (\c. Q (\j. if j = SUC n
                             then group_mul
                                   (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq c (n + 1))
                                       (group_id
                                       (general_linear_group(infinite_adele_ring
                                         k)))))
                                   (group_mul
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k))
                                       (group_inv
                                       (general_linear_group(infinite_adele_ring
                                         k)) h)
                                       gam) h)
                             else c j)) = Cx(&0))
                   ==> measure_real_integral nu
                        (\s. w1(group_mul
                                 (general_linear_group(infinite_adele_ring k)) s
                                   h)) =
                       &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mu:(((A->complex)->complex)^2^2)measure_space`;
                 `n:num`; `Q:(num->((A->complex)->complex)^2^2)->complex`;
                 `C:(num->((A->complex)->complex)^2^2)->bool`]
    SPM_K3_FIB_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = IMAGE (\t. ITLIST (group_mul
                     (general_linear_group(infinite_adele_ring (k:A ring))))
                     (list_of_seq t (n + 2))
                     (group_id
                       (general_linear_group(infinite_adele_ring k))))
              (C:(num->((A->complex)->complex)^2^2)->bool)` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `psi = \g:((A->complex)->complex)^2^2.
      if g IN group_carrier(general_linear_group(infinite_adele_ring k))
      then measure_integral (pi_measure n mu)
             (\c. (Q:(num->((A->complex)->complex)^2^2)->complex)
                    (\j. if j = SUC n
                         then group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_inv
                                 (general_linear_group(infinite_adele_ring k))
                                 (ITLIST (group_mul
                                   (general_linear_group(infinite_adele_ring
                                     k)))
                                   (list_of_seq c (n + 1))
                                   (group_id
                                   (general_linear_group(infinite_adele_ring
                                     k)))))
                               g
                         else c j))
      else Cx(&0)` THEN
  SUBGOAL_THEN
   `hausdorff_space (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY;
                 HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                 TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY] THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    SIMP_TAC[topological_ring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gam:((A->complex)->complex)^2^2`;
                 `nu:(((A->complex)->complex)^2^2)measure_space`;
                 `psi:((A->complex)->complex)^2^2->complex`]
   EXISTS_ISSECTIONFNON_INFINITEADELERING_AND_CONTINUOUS_OF_ISREGULARSEMISIMPLE_OF_HASCOMPACTSUPPORT
  ) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `D:((A->complex)->complex)^2^2->bool` THEN
    ASM_SIMP_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    EXPAND_TAC "psi" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN
    X_GEN_TAC `g:((A->complex)->complex)^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A->complex)->complex)^2^2->real`
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[section_fn_on])
                     ASSUME_TAC)) THEN
  EXISTS_TAC `w:((A->complex)->complex)^2^2->real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
      `mu:(((A->complex)->complex)^2^2)measure_space`;
      `\x:((A->complex)->complex)^2^2. Cx(w x)`;
      `(general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)
        closure_of {x | ~((w:((A->complex)->complex)^2^2->real) x = &0)}`]
     SPM_INTEGRABLE_CONT_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; OPEN_IMP_BOREL_IN;
                   CONTINUOUS_MAP_CX_EUCLIDEANREAL; CX_INJ] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`(general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`;
        `{x | ~((w:((A->complex)->complex)^2^2->real) x = &0)}`]
       CLOSURE_OF_SUBSET_INTER) THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[GSYM RE_DEF; RE_CX; ETA_AX]];
    X_GEN_TAC `h:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(infinite_adele_ring k))
        (group_inv (general_linear_group(infinite_adele_ring k))
           (h:((A->complex)->complex)^2^2))
        (group_mul (general_linear_group(infinite_adele_ring k)) gam h) =
      group_mul (general_linear_group(infinite_adele_ring k))
        (group_mul (general_linear_group(infinite_adele_ring k))
          (group_inv (general_linear_group(infinite_adele_ring k)) h) gam) h`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC] THEN
    EXPAND_TAC "psi" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

let SPM_K3_NU2_CARRIER = prove
 (`!(G:A group) (top:A topology) (f:A->C) (tc:A->bool) (ts:C->bool)
    (m:A measure_space).
     tc SUBSET group_carrier G /\ IMAGE f tc = ts /\
     haar_measure (subgroup_generated G tc) (subtopology top tc) m
     ==> !s. s IN measure_carrier m ==> s IN group_carrier G /\ f s IN ts`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; radon_measure; TOPSPACE_SUBTOPOLOGY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTER] THEN ASM SET_TAC[]);;

let SPM_K3_W0_HYPS = prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space)
    (nu1:(((A->complex)->complex)^2^2)measure_space)
    (c:((A->complex)->complex)^2^2) (fa:((A->complex)->complex)^2^2->complex)
    (f:((A->complex)->complex)^2^2->complex) (cK:real)
    (w:((A->complex)->complex)^2^2->real).
     measure_carrier mu =
       group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. borel_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) s
          ==> s IN measure_sets mu) /\
     c IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     &0 < cK /\
     (!g. g IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa g = Cx cK * f g) /\
     section_fn_on (general_linear_group(infinite_adele_ring k))
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)) c nu1 fa w
     ==> (!h. h IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> &0 <= w h) /\
         measure_measurable mu (lift o w) /\
         (!h. h IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
              ~(f(group_mul (general_linear_group(infinite_adele_ring k))
                   (group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k))
                        h) c) h) = Cx(&0))
              ==> measure_real_integral nu1
                   (\s. w(group_mul (general_linear_group(infinite_adele_ring
                     k))
                           s h)) = &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[section_fn_on] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `borel_measurable_map (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)
         :(((A->complex)->complex)^2^2)topology,euclideanreal)
        (w:((A->complex)->complex)^2^2->real)` THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
    DISCH_THEN(MP_TAC o SPEC `{y:real | y > t}` o CONJUNCT2) THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
    REWRITE_TAC[IN_ELIM_THM; real_gt; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
     (group_inv (general_linear_group(infinite_adele_ring k))
        (x:((A->complex)->complex)^2^2))
     (group_mul (general_linear_group(infinite_adele_ring k))
        (c:((A->complex)->complex)^2^2) x) =
    group_mul (general_linear_group(infinite_adele_ring k))
     (group_mul (general_linear_group(infinite_adele_ring k))
       (group_inv (general_linear_group(infinite_adele_ring k)) x) c) x`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
     (group_mul (general_linear_group(infinite_adele_ring k))
       (group_inv (general_linear_group(infinite_adele_ring k))
          (x:((A->complex)->complex)^2^2)) c) x IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  (fun t -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP t)) THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE; CX_INJ] THEN
  ASM_REAL_ARITH_TAC);;

let SPM_K3_W0_MEAS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) n (top2:B topology)
    (ps:(num->A)->B) (w:B->real).
     haar_measure G top m /\ second_countable top /\
     continuous_map (product_topology (0..n) (\j:num. top),top2) ps /\
     borel_measurable_map (top2,euclideanreal) w
     ==> measure_measurable (pi_measure n m) (lift o (\x. w(ps x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `n:num`]
    SPM_PI_MEASURE_HAAR) THEN
  ASM_REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `borel_measurable_map (product_topology (0..n) (\j:num. top),euclideanreal)
      ((w:B->real) o (ps:(num->A)->B))`
  MP_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `top2:B topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
    ALL_TAC] THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; o_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `{y:real | y > t}` o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt]);;

(* the S2 phase 1 tactic with
  SPM_THETA_GL_HOMEO at N = 2 (installed form is generic in N) *)
let S2_P1_TAC =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` SPM_ARCH_HAAR_GL2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure; radon_measure;
    TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
  MP_TAC(SPEC `k:A ring` SPM_LOCAL_GROUP_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    (INST_TYPE [`:2`,`:N`] SPM_THETA_GL_HOMEO)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun t -> REWRITE_TAC[SYM(hv "th" t)]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`] SPM_K3_PSI_CONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun t -> REWRITE_TAC[SYM(hv "ps" t)]) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z. z IN group_carrier (general_linear_group(infinite_adele_ring
    (l:B ring))) ==>
      (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
        ((th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) z) =
          z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
        `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
          `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->
            complex)^2^2)`]
      SPM_K3_PSI_TH) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN group_carrier (general_linear_group(infinite_adele_ring
    (l:B ring))) ==>
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) z IN
        (cartesian_product (0..SUC n) (\j:num.
          group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
      MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN (cartesian_product (0..SUC n) (\j:num.
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))))) ==>
      (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) x IN
        group_carrier (general_linear_group(infinite_adele_ring (l:B ring)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `(x:num->((A->complex)->complex)^2^2)` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN(MP_TAC o SPEC `(x:num->((A->complex)->complex)^2^2)`) THEN
    REWRITE_TAC[ASSUME `(x:num->((A->complex)->complex)^2^2) IN
      (cartesian_product (0..SUC n) (\j:num.
        group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))))`]
          THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((B->complex)->complex)^2^2`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
      `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
        ((th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) z) =
          z` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!j. j <= SUC n ==>
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) d j IN
      group_carrier (general_linear_group(infinite_adele_ring (k:A ring)))) /\
                (th:((B->complex)->complex)^2^2->num->((A->complex)->
                  complex)^2^2) y 0 IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) d IN
       (cartesian_product (0..SUC n) (\j:num.
         group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))))
           /\ (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
             y IN (cartesian_product (0..SUC n) (\j:num.
               group_carrier(general_linear_group(infinite_adele_ring (k:A
                 ring)))))` MP_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      MESON_TAC[LE_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
    `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `d:((B->complex)->complex)^2^2`; `tc:((B->complex)->complex)^2^2->bool`;
    `ts:(num->((A->complex)->complex)^2^2)->bool`;
    `nu2:(((B->complex)->complex)^2^2)measure_space`]
    SPM_ARCH_THETA_TORUS_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ALL_TAC;;

let S2_P4A_TAC =
  let SPM_K3_CONJ_MEAS = prove
 (`!(k:A ring) (mu:(((A->complex)->complex)^2^2)measure_space)
    (q:((A->complex)->complex)^2^2->complex) (gam:((A->complex)->complex)^2^2).
     measure_carrier mu =
       group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. borel_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) s
          ==> s IN measure_sets mu) /\
     gam IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     continuous_map (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology,euclidean) q
     ==> measure_measurable mu
          (\h. q(group_mul (general_linear_group(infinite_adele_ring k))
                  (group_mul (general_linear_group(infinite_adele_ring k))
                    (group_inv (general_linear_group(infinite_adele_ring k)) h)
                    gam) h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC K3X_MEAS THEN
  EXISTS_TAC `general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology` THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET_REFL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:((A->complex)->complex)^2^2->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
           x IN u} = (u:((A->complex)->complex)^2^2->bool)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SET_TAC[];
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology,
                    general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k))
     (\h. group_mul (general_linear_group(infinite_adele_ring k))
                  (group_mul (general_linear_group(infinite_adele_ring k))
                    (group_inv (general_linear_group(infinite_adele_ring k)) h)
                    gam) h)`
  MP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    REWRITE_TAC[K3X_TG; CONTINUOUS_MAP_ID] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[K3X_TG; CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    REWRITE_TAC[K3X_TG; CONTINUOUS_MAP_ID];
    DISCH_THEN(MP_TAC o C CONJ (ASSUME
     `continuous_map (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology,euclidean)
        (q:((A->complex)->complex)^2^2->complex)`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF]]) in
  let hfa s = check (fun t -> try let _,b = dest_forall(concl t) in
                       fst(dest_var(rator(lhs b))) = s
                     with Failure _ -> false) in
  let tac =
  SUBGOAL_THEN `!x. x IN topspace (product_topology (0..SUC n) (\j:num.
    general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology k))) /\
                    ~(x IN (C:(num->((A->complex)->complex)^2^2)->bool))
                    ==> Cx(norm((phia:((B->complex)->complex)^2^2->complex)
                                ((ps:(num->((A->complex)->complex)^2^2)->((B->
                                  complex)->complex)^2^2) x))) = Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun t -> FIRST_ASSUM(fun u ->
      REWRITE_TAC[MATCH_MP u t; COMPLEX_NORM_CX; REAL_ABS_NUM]));
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`; `n:num`;
    `\t:num->((A->complex)->complex)^2^2.
       (phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->complex)->
         complex)^2^2)->((B->complex)->complex)^2^2) t)`;
    `C:(num->((A->complex)->complex)^2^2)->bool`] SPM_K3_FIB_CONT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`; `n:num`;
    `\x:num->((A->complex)->complex)^2^2.
       Cx(norm((phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->
         complex)->complex)^2^2)->((B->complex)->complex)^2^2) x)))`;
    `C:(num->((A->complex)->complex)^2^2)->bool`] SPM_K3_FIB_CONT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `continuous_map ((general_linear_topology (infinite_adele_ring k)
    (infinite_adele_topology
      k):(((A->complex)->complex)^2^2)topology),euclidean)
                  (f:((A->complex)->complex)^2^2->complex)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun t -> REWRITE_TAC[REWRITE_RULE[GSYM FUN_EQ_THM]
                                       (hfa "f" t)]) THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`;
    `f:((A->complex)->complex)^2^2->complex`;
    `c:((A->complex)->complex)^2^2`] SPM_K3_CONJ_MEAS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`;
    `\g:((A->complex)->complex)^2^2. measure_integral (pi_measure n
      (arch_haar_gl2 (k:A ring)))
       (\x:num->((A->complex)->complex)^2^2.
         Cx(norm((phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->
           complex)->complex)^2^2)->((B->complex)->complex)^2^2)(\j. if j = SUC
             n then group_mul (general_linear_group(infinite_adele_ring (k:A
               ring))) (group_inv (general_linear_group(infinite_adele_ring (k:A
                 ring))) (ITLIST (group_mul
                   (general_linear_group(infinite_adele_ring (k:A ring))))
                     (list_of_seq x (n + 1)) (group_id
                       (general_linear_group(infinite_adele_ring (k:A ring))))))
                         g else x j)))))`;
    `c:((A->complex)->complex)^2^2`] SPM_K3_CONJ_MEAS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] in
  tac;;

let S2_P5_TAC =
  let tac =
  MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (k:A
    ring))):(((A->complex)->complex)^2^2)group`; `(arch_haar_gl2 (k:A ring))`;
      `n:num`;
    `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) d`;
      `ts:(num->((A->complex)->complex)^2^2)->bool`;
    `pushforward_measure
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
        (ts:(num->((A->complex)->complex)^2^2)->bool)
       (nu2:(((B->complex)->complex)^2^2)measure_space)`;
    `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) y 0`;
      `c:((A->complex)->complex)^2^2`;
    `\t:num->((A->complex)->complex)^2^2.
       (phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->complex)->
         complex)^2^2)->((B->complex)->complex)^2^2) t)`;
    `f:((A->complex)->complex)^2^2->complex`;
    `\g:((A->complex)->complex)^2^2. measure_integral (pi_measure n
      (arch_haar_gl2 (k:A ring)))
       (\x:num->((A->complex)->complex)^2^2.
         Cx(norm((phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->
           complex)->complex)^2^2)->((B->complex)->complex)^2^2)(\j. if j = SUC
             n then group_mul (general_linear_group(infinite_adele_ring (k:A
               ring))) (group_inv (general_linear_group(infinite_adele_ring (k:A
                 ring))) (ITLIST (group_mul
                   (general_linear_group(infinite_adele_ring (k:A ring))))
                     (list_of_seq x (n + 1)) (group_id
                       (general_linear_group(infinite_adele_ring (k:A ring))))))
                         g else x j)))))`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`;
    `\x:num->((A->complex)->complex)^2^2.
       (w':((B->complex)->complex)^2^2->real)((ps:(num->((A->complex)->
         complex)^2^2)->((B->complex)->complex)^2^2) x)`;
    `w:((A->complex)->complex)^2^2->real`]
    TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL) THEN
  BETA_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM(ACCEPT_TAC o SYM) ORELSE
     (REWRITE_TAC[] THEN NO_TAC) ORELSE
     (REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC) ORELSE ALL_TAC);
    DISCH_THEN(fun t -> MATCH_ACCEPT_TAC t ORELSE MP_TAC t)] in
  tac;;

let SPM_K3_ORBITAL =
  let SPM_K3_S1 =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex)
    (d:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2->real)
    (cK:real).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\
     sm = ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     is_arch_test_factor l phia /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     borel_measurable_map ((general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology
                   l):(((B->complex)->complex)^2^2)topology),euclideanreal) w /\
     (!G:(num->((A->complex)->complex)^2^2)->complex.
        borel_measurable_map (product_topology (0..SUC n)
               (\j. (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology
                   k):(((A->complex)->complex)^2^2)topology)),euclidean) G
        ==> measure_integral (arch_haar_gl2 l) (G o th) =
            cK % measure_integral (pi_measure (SUC n) (arch_haar_gl2 k)) G)
     ==> measure_integral (arch_haar_gl2 l)
           (\x. w x % phia(group_mul (general_linear_group(infinite_adele_ring
             l)) (group_inv (general_linear_group(infinite_adele_ring l)) x)
                                (group_mul
                                  (general_linear_group(infinite_adele_ring l))
                                    d (sm x)))) =
         cK % measure_integral (pi_measure (SUC n) (arch_haar_gl2 k))
           (\t. phia(ps(RESTRICTION (0..SUC n)
                  (\j. group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul (general_linear_group(infinite_adele_ring
                           k)) (group_inv
                             (general_linear_group(infinite_adele_ring k)) (t
                               j))
                            (th d j))
                         (t((j + 1) MOD (n + 2)))))) * Cx(w(ps t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier(general_linear_group(infinite_adele_ring
    l))
                    ==> (ps:(num->((A->complex)->complex)^2^2)->
                          ((B->complex)->complex)^2^2)
                         ((th:((B->complex)->complex)^2^2->num->
                           ((A->complex)->complex)^2^2) x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
      `ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`;
      `x:((B->complex)->complex)^2^2`] SPM_K3_PSI_TH) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier(general_linear_group(infinite_adele_ring
    l))
                    ==> RESTRICTION (0..SUC n)
                         (\j. group_mul
                           (general_linear_group(infinite_adele_ring k))
                                (group_mul
                                  (general_linear_group(infinite_adele_ring k))
                                  (group_inv
                                    (general_linear_group(infinite_adele_ring
                                      k)) (th x j)) (th d j))
                                (th x ((j + 1) MOD (n + 2)))) =
                        (th:((B->complex)->complex)^2^2->num->
                           ((A->complex)->complex)^2^2)
                         (group_mul (general_linear_group(infinite_adele_ring
                           l)) (group_inv
                             (general_linear_group(infinite_adele_ring l)) x)
                            (group_mul (general_linear_group(infinite_adele_ring
                              l)) d (sm x)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
      `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
      `x:((B->complex)->complex)^2^2`; `d:((B->complex)->complex)^2^2`]
      SPM_K3_TH_TWIST) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier(general_linear_group(infinite_adele_ring
    l))
                    ==> (sm:((B->complex)->complex)^2^2->
                          ((B->complex)->complex)^2^2) x IN
                        group_carrier(general_linear_group(infinite_adele_ring
                          l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPM_SIGMA_ADELE_HOM THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (product_topology (0..SUC n)
               (\j. (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology
                   k):(((A->complex)->complex)^2^2)topology)),
                     (general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology
                   l):(((B->complex)->complex)^2^2)topology))
                 (ps:(num->((A->complex)->complex)^2^2)->
                     ((B->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`] SPM_K3_PSI_CONT) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j <= SUC n
                    ==> (th:((B->complex)->complex)^2^2->num->
                           ((A->complex)->complex)^2^2) d j IN
                        group_carrier(general_linear_group(infinite_adele_ring
                          k))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_isomorphism (general_linear_group(infinite_adele_ring l),
        product_group (0..SUC n) (\j. general_linear_group(infinite_adele_ring
          k)))
        (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
                IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "ps") THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "sm") THEN
  MP_TAC(ISPEC `k:A ring` SPM_ARCH_HAAR_GL2) THEN
  ASM_REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` SPM_ARCH_HAAR_GL2) THEN
  ASM_REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
  STRIP_TAC THEN
  MP_TAC(MATCH_MP SPM_K3_TF_CONT
    (ASSUME `is_arch_test_factor (l:B ring) phia`)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`arch_haar_gl2 (l:B ring)`;
    `\x. (w:((B->complex)->complex)^2^2->real) x %
         (phia:((B->complex)->complex)^2^2->complex)
           (group_mul (general_linear_group(infinite_adele_ring l)) (group_inv
             (general_linear_group(infinite_adele_ring l)) x)
              (group_mul (general_linear_group(infinite_adele_ring l)) d (sm
                x)))`;
    `(\t. (phia:((B->complex)->complex)^2^2->complex)
           ((ps:(num->((A->complex)->complex)^2^2)->
                ((B->complex)->complex)^2^2)
           (RESTRICTION (0..SUC n)
                  (\j. group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul (general_linear_group(infinite_adele_ring
                           k)) (group_inv
                             (general_linear_group(infinite_adele_ring k)) (t
                               j))
                            ((th:((B->complex)->complex)^2^2->num->
                               ((A->complex)->complex)^2^2) d j))
                         (t((j + 1) MOD (n + 2)))))) *
         Cx((w:((B->complex)->complex)^2^2->real) (ps t))) o th`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(infinite_adele_ring (l:B ring)))
       (group_inv (general_linear_group(infinite_adele_ring l)) x)
       (group_mul (general_linear_group(infinite_adele_ring l)) d
         ((sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) x)) IN
       group_carrier (general_linear_group(infinite_adele_ring l))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN REWRITE_TAC[COMPLEX_MUL_SYM];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SPM_K3_BMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    SUBGOAL_THEN
     `(\t. (phia:((B->complex)->complex)^2^2->complex)
           ((ps:(num->((A->complex)->complex)^2^2)->
                ((B->complex)->complex)^2^2)
                  ((\t:num->((A->complex)->complex)^2^2. RESTRICTION (0..SUC n)
                  (\j. group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul (general_linear_group(infinite_adele_ring
                           k)) (group_inv
                             (general_linear_group(infinite_adele_ring k)) (t
                               j))
                            ((th:((B->complex)->complex)^2^2->num->
                               ((A->complex)->complex)^2^2) d j))
                         (t((j + 1) MOD (n + 2))))) t))) =
      (phia o ps) o (\t:num->((A->complex)->complex)^2^2. RESTRICTION (0..SUC n)
                  (\j. group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul (general_linear_group(infinite_adele_ring
                           k)) (group_inv
                             (general_linear_group(infinite_adele_ring k)) (t
                               j))
                            ((th:((B->complex)->complex)^2^2->num->
                               ((A->complex)->complex)^2^2) d j))
                         (t((j + 1) MOD (n + 2)))))`
    (SUBST1_TAC o BETA_RULE) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology (0..SUC n)
               (\j. (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology
                   k):(((A->complex)->complex)^2^2)topology))` THEN CONJ_TAC
                     THENL
     [MATCH_MP_TAC SPM_K3_R_CONT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `(general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology
                   l):(((B->complex)->complex)^2^2)topology)` THEN
                     ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `(\t. (w:((B->complex)->complex)^2^2->real)
                      ((ps:(num->((A->complex)->complex)^2^2)->
                          ((B->complex)->complex)^2^2) t)) = w o ps`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `(general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology
                   l):(((B->complex)->complex)^2^2)topology)` THEN
                     ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP]]) in
  let SPM_K3_TF_BOUND = prove
 (`!(l:B ring) (phia:((B->complex)->complex)^2^2->complex).
     is_arch_test_factor l phia
     ==> ?C. !x. x IN topspace (general_linear_topology (infinite_adele_ring l)
                   (infinite_adele_topology l)
                   :(((B->complex)->complex)^2^2)topology)
                 ==> norm(phia x) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SPM_K3_TF_CONT) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
    REWRITE_RULE[is_arch_test_factor; LET_DEF; LET_END_DEF]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((B->complex)->complex)^2^2->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring l)
       (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`;
    `euclidean:complex topology`;
    `phia:((B->complex)->complex)^2^2->complex`;
    `c:((B->complex)->complex)^2^2->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN
  DISCH_TAC THEN ASM_CASES_TAC `(x:((B->complex)->complex)^2^2) IN c` THEN
  ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE]) in
  let SPM_K3_PHI_MEAS =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex)
    (delta:num->((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     is_arch_test_factor l phia /\
     (!j. j <= SUC n ==> delta j IN
       group_carrier(general_linear_group(infinite_adele_ring k)))
     ==> measure_measurable (pi_measure (SUC n) (arch_haar_gl2 k))
           (\x. phia(ps x)) /\
         measure_measurable (pi_measure (SUC n) (arch_haar_gl2 k))
           (\x:num->((A->complex)->complex)^2^2. phia(ps(RESTRICTION (0..SUC n)
           (\j. group_mul (general_linear_group(infinite_adele_ring k))
                  (group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k)) (x
                       j)) (delta j))
                  (x((j + 1) MOD (n + 2)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `continuous_map ((product_topology (0..SUC n) (\j.
    (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology
               k):(((A->complex)->complex)^2^2)topology))),
                 (general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology))
               ps`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`] SPM_K3_PSI_CONT) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "ps") THEN
  MP_TAC(MATCH_MP SPM_K3_TF_CONT
    (ASSUME `is_arch_test_factor (l:B ring) phia`)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `continuous_map ((product_topology (0..SUC n) (\j.
    (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology
               k):(((A->complex)->complex)^2^2)topology))),euclidean)
    ((phia:((B->complex)->complex)^2^2->complex) o
     (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(general_linear_topology (infinite_adele_ring l)
             (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`
               THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` SPM_ARCH_HAAR_GL2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `topological_group (general_linear_group(infinite_adele_ring k))
    (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SPM_K3_PI_MEAS THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring))
       :(((A->complex)->complex)^2^2)group`; `(general_linear_topology
         (infinite_adele_ring k)
             (infinite_adele_topology
               k):(((A->complex)->complex)^2^2)topology)`] THEN
  ASM_SIMP_TAC[SPM_K3_GL_SC] THENL
   [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[o_DEF] o
      check (fun t -> fst(dest_const(fst(strip_comb(rand(concl t))))) = "o"));
    SUBGOAL_THEN `(\x. (phia:((B->complex)->complex)^2^2->complex)
       ((ps:(num->((A->complex)->complex)^2^2)->((B->complex)->
         complex)^2^2)((\x:num->((A->complex)->complex)^2^2. RESTRICTION (0..SUC
           n)
           (\j. group_mul (general_linear_group(infinite_adele_ring k))
                  (group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k)) (x
                       j)) (delta j))
                  (x((j + 1) MOD (n + 2))))) x))) =
                  (phia o ps) o (\x:num->((A->complex)->complex)^2^2.
                    RESTRICTION (0..SUC n)
           (\j. group_mul (general_linear_group(infinite_adele_ring k))
                  (group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k)) (x
                       j)) (delta j))
                  (x((j + 1) MOD (n + 2)))))`
    (SUBST1_TAC o BETA_RULE) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(product_topology (0..SUC n) (\j. (general_linear_topology
      (infinite_adele_ring k)
             (infinite_adele_topology
               k):(((A->complex)->complex)^2^2)topology)))` THEN
                 ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPM_K3_R_CONT THEN ASM_REWRITE_TAC[]]) in
  let SPM_K3_PHI_SUPP = prove
 (`!(l:B ring) (k:A ring) n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex).
     homeomorphic_map
      (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology,
       product_topology (0..SUC n)
        (\j:num. general_linear_topology (infinite_adele_ring k)
           (infinite_adele_topology k))) th /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
          ==> ps(th x) = x) /\
     is_arch_test_factor l phia
     ==> ?C. compact_in (product_topology (0..SUC n)
               (\j:num. general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k))) C /\
             (!x. x IN topspace(product_topology (0..SUC n)
               (\j:num. general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k))) /\ ~(x IN C)
                  ==> phia(ps x) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN
  REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:((B->complex)->complex)^2^2->bool`
    STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `IMAGE (th:((B->complex)->complex)^2^2->num->
     ((A->complex)->complex)^2^2) cc` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology` THEN
    ASM_MESON_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:num->((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((B->complex)->complex)^2^2`
    STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
  SUBGOAL_THEN
   `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) x =
    g`
  SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[IN_IMAGE]) in
  let SPM_K3_PHI_CONT = prove
 (`!(l:B ring) (k:A ring) n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex).
     homeomorphic_map
      (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology,
       product_topology (0..SUC n)
        (\j:num. general_linear_topology (infinite_adele_ring k)
           (infinite_adele_topology k))) th /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
          ==> ps(th x) = x) /\
     is_arch_test_factor l phia
     ==> continuous_map (product_topology (0..SUC n)
               (\j:num. general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),euclidean)
           (\x. phia(ps x)) /\
         continuous_map (product_topology (0..SUC n)
               (\j:num. general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),euclidean)
           (\x. Cx(norm(phia(ps x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP SPM_K3_TF_CONT))) THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `g:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (fun cg -> ASSUME_TAC cg THEN ASSUME_TAC(REWRITE_RULE
         [SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
         (MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE cg)))
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `continuous_map (product_topology (0..SUC n)
               (\j:num. general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),
      general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `g:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `y:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
      ((g:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) y)
      = y`
    (fun t -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM t]) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ
    (ASSUME `continuous_map (product_topology (0..SUC n)
               (\j:num. general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),
      general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`)
    (ASSUME `continuous_map (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology,euclidean)
       (phia:((B->complex)->complex)^2^2->complex)`))) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
  MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[]) in
  let S2_TM = `!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex)
    sg
  n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex)
    (d:((B->complex)->complex)^2^2) (c:((A->complex)->complex)^2^2)
    (y:((B->complex)->complex)^2^2)
    (nu1:(((A->complex)->complex)^2^2)measure_space)
    (nu2:(((B->complex)->complex)^2^2)measure_space)
    (tc:((B->complex)->complex)^2^2->bool)
    (ts:(num->((A->complex)->complex)^2^2)->bool)
    (f:((A->complex)->complex)^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex)
    (w:((A->complex)->complex)^2^2->real)
    (w':((B->complex)->complex)^2^2->real) (cK:real).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\
     sm = ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     is_arch_test_factor l phia /\
     jm = ring_matrix_map
            (\a. RESTRICTION (complex_embeddings l)
                   (\e. a (RESTRICTION (ring_carrier k) (e o h)))) /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     c IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     gl2_regular_semisimple (infinite_adele_ring k) c /\
     y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     jm c = group_mul (general_linear_group(infinite_adele_ring l)) (group_inv
       (general_linear_group(infinite_adele_ring l)) y)
              (group_mul (general_linear_group(infinite_adele_ring l))
                 (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
                   sm (extension_degree(k,l) h) d) y) /\
     tc = {t | t IN group_carrier(general_linear_group(infinite_adele_ring l))
       /\
               group_mul (general_linear_group(infinite_adele_ring l))
                 (group_mul (general_linear_group(infinite_adele_ring l)) t d)
                 (group_inv (general_linear_group(infinite_adele_ring l)) (sm
                   t)) = d} /\
     ts = {t | t IN cartesian_product (0..SUC n) (\j.
       group_carrier(general_linear_group(infinite_adele_ring k))) /\
               !j. j <= SUC n
                   ==> group_mul (general_linear_group(infinite_adele_ring k))
                        (group_mul (general_linear_group(infinite_adele_ring k))
                          (group_inv (general_linear_group(infinite_adele_ring
                            k)) (t j)) (th d j))
                        (t((j + 1) MOD (n + 2))) = th d j} /\
     haar_measure (subgroup_generated (general_linear_group(infinite_adele_ring
       k)) (group_centralizer (general_linear_group(infinite_adele_ring k))
         {c}))
       (subtopology (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k) :(((A->complex)->complex)^2^2)topology)
          (group_centralizer (general_linear_group(infinite_adele_ring k)) {c}))
            nu1 /\
     haar_measure (subgroup_generated (general_linear_group(infinite_adele_ring
       l)) tc)
       (subtopology (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l) :(((B->complex)->complex)^2^2)topology) tc)
           nu2 /\
     twisted_coupled (general_linear_group(infinite_adele_ring l)) jm y nu1 nu2
       /\
     twisted_section_fn_on (general_linear_group(infinite_adele_ring l))
       (general_linear_topology (infinite_adele_ring l) (infinite_adele_topology
         l) :(((B->complex)->complex)^2^2)topology) sm d nu2 phia w' /\
     (!g. f g =
          measure_integral (pi_measure n (arch_haar_gl2 k))
           (\x. phia(ps(\j. if j = SUC n
                             then group_mul
                               (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq x (n + 1))
                                       (group_id
        (general_linear_group(infinite_adele_ring k))))) g
                             else x j)))) /\
     &0 < cK /\
     (!g. g IN group_carrier(general_linear_group(infinite_adele_ring k)) ==> fa
       g = Cx cK * f g) /\
     section_fn_on (general_linear_group(infinite_adele_ring k))
       (general_linear_topology (infinite_adele_ring k) (infinite_adele_topology
         k) :(((A->complex)->complex)^2^2)topology)
       c nu1 fa w
     ==> measure_integral (pi_measure (SUC n) (arch_haar_gl2 k))
          (\x. phia(ps(RESTRICTION (0..SUC n)
                  (\j. group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul (general_linear_group(infinite_adele_ring
                           k)) (group_inv
                             (general_linear_group(infinite_adele_ring k)) (x
                               j)) (th d j))
                         (x((j + 1) MOD (n + 2)))))) * Cx(w'(ps x))) =
         measure_integral (arch_haar_gl2 k)
          (\g. f(group_mul (general_linear_group(infinite_adele_ring k))
            (group_mul (general_linear_group(infinite_adele_ring k)) (group_inv
              (general_linear_group(infinite_adele_ring k)) g) c) g) *
               Cx(w g))` in
  let S2_P2 =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  SUBGOAL_THEN `!s. s IN measure_carrier
                       (nu2:(((B->complex)->complex)^2^2)measure_space)
                    ==> s IN group_carrier
                      (general_linear_group(infinite_adele_ring (l:B ring))) /\
                        (th:((B->complex)->complex)^2^2->num->((A->complex)->
                          complex)^2^2) s IN
                        (ts:(num->((A->complex)->complex)^2^2)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SPM_K3_NU2_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`(general_linear_topology (infinite_adele_ring l)
      (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
        `tc:((B->complex)->complex)^2^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_centralizer (general_linear_group(infinite_adele_ring (k:A
    ring))) {c:((A->complex)->complex)^2^2}
                SUBSET group_carrier (general_linear_group(infinite_adele_ring
                  (k:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[group_centralizer] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu1:(((A->complex)->complex)^2^2)measure_space)
                = group_centralizer (general_linear_group(infinite_adele_ring
                  (k:A ring))) {c:((A->complex)->complex)^2^2}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (subgroup_generated
     (general_linear_group(infinite_adele_ring (k:A ring)))
       (group_centralizer (general_linear_group(infinite_adele_ring (k:A ring)))
         {c:((A->complex)->complex)^2^2}))
       (subtopology (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)
           (group_centralizer (general_linear_group(infinite_adele_ring (k:A
             ring))) {c}))
       (nu1:(((A->complex)->complex)^2^2)measure_space)` THEN
    REWRITE_TAC[haar_measure; radon_measure; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
    `jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `c:((A->complex)->complex)^2^2`; `d:((B->complex)->complex)^2^2`;
    `y:((B->complex)->complex)^2^2`] SPM_ARCH_NORM_GAMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  SUBGOAL_THEN `measure_carrier (nu1:(((A->complex)->complex)^2^2)measure_space)
                SUBSET group_carrier (general_linear_group(infinite_adele_ring
                  (k:A ring)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu2:(((B->complex)->complex)^2^2)measure_space)
                SUBSET group_carrier (general_linear_group(infinite_adele_ring
                  (l:B ring))) /\
                (!x. x IN measure_carrier nu2 ==>
                  (th:((B->complex)->complex)^2^2->num->((A->complex)->
                    complex)^2^2) x IN
                     (ts:(num->((A->complex)->complex)^2^2)->bool))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `!s. s IN measure_carrier
                       (nu2:(((B->complex)->complex)^2^2)measure_space)
                    ==> s IN group_carrier
                      (general_linear_group(infinite_adele_ring (l:B ring))) /\
                        (th:((B->complex)->complex)^2^2->num->((A->complex)->
                          complex)^2^2) s IN
                        (ts:(num->((A->complex)->complex)^2^2)->bool)` THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ts:(num->((A->complex)->complex)^2^2)->bool) SUBSET
    (cartesian_product (0..SUC n) (\j:num.
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun t -> REWRITE_TAC[hv "ts" t]) THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
    `jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `y:((B->complex)->complex)^2^2`;
    `ts:(num->((A->complex)->complex)^2^2)->bool`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`;
    `nu2:(((B->complex)->complex)^2^2)measure_space`]
    SPM_ARCH_THETA_COUPLING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`;
    `phia:((B->complex)->complex)^2^2->complex`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) d`]
    SPM_K3_PHI_MEAS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ALL_TAC in

  let S2_P3 =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  let hc s = check (fun t -> try fst(dest_const(fst(strip_comb(concl t)))) = s
                             with Failure _ -> false) in
  let tac =
  SUBGOAL_THEN `!x:num->((A->complex)->complex)^2^2.
      x IN (cartesian_product (0..SUC n) (\j:num.
        group_carrier(general_linear_group(infinite_adele_ring (k:A ring))))) /\
      ~((phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->complex)->
        complex)^2^2)->((B->complex)->complex)^2^2)(RESTRICTION (0..SUC n)
          (\j. group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
                 (group_mul (general_linear_group(infinite_adele_ring (k:A
                   ring))) (group_inv (general_linear_group(infinite_adele_ring
                     (k:A ring))) (x j))
                       ((th:((B->complex)->complex)^2^2->num->((A->complex)->
                         complex)^2^2) d j))
                 (x((j + 1) MOD (n + 2)))))) = Cx(&0))
      ==> measure_real_integral
            (pushforward_measure
              (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
               (ts:(num->((A->complex)->complex)^2^2)->bool)
               (nu2:(((B->complex)->complex)^2^2)measure_space))
            (\t. (w':((B->complex)->complex)^2^2->real)
                   (ps(group_mul (product_group (0..SUC n) (\j:num.
                     (general_linear_group(infinite_adele_ring (k:A ring)))))
                         t x))) = &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
        `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
          `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->
            complex)^2^2)`;
      `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
      `phia:((B->complex)->complex)^2^2->complex`;
      `d:((B->complex)->complex)^2^2`;
      `w':((B->complex)->complex)^2^2->real`;
      `ts:(num->((A->complex)->complex)^2^2)->bool`;
      `nu2:(((B->complex)->complex)^2^2)measure_space`]
      SPM_K3_W0_SECTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `n:num`;
    `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
      `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`;
    `phia:((B->complex)->complex)^2^2->complex`] SPM_K3_PHI_SUPP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `n:num`;
    `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
      `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`;
    `phia:((B->complex)->complex)^2^2->complex`] SPM_K3_PHI_CONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[twisted_section_fn_on] o hc "twisted_section_fn_on") THEN
  MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (k:A
    ring))):(((A->complex)->complex)^2^2)group`; `(general_linear_topology
      (infinite_adele_ring k) (infinite_adele_topology
        k):(((A->complex)->complex)^2^2)topology)`; `(arch_haar_gl2 (k:A
          ring))`; `SUC n`; `(general_linear_topology (infinite_adele_ring l)
            (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
              `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->
                complex)^2^2)`;
    `w':((B->complex)->complex)^2^2->real`] SPM_K3_W0_MEAS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_K3_GL_SC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MAP_EVERY (fun s -> FIRST_X_ASSUM(K ALL_TAC o hv s))
    ["th"; "ps"; "sm"; "jm"; "tc"] in
  tac in
  let S2_P4B =
  let hc s = check (fun t -> try fst(dest_const(fst(strip_comb(concl t)))) = s
                             with Failure _ -> false) in
  let hpush = check (fun t -> try
      let h,args = strip_comb(concl t) in
      fst(dest_const h) = "haar_measure" &&
      fst(dest_const(fst(strip_comb(last args)))) = "pushforward_measure"
    with Failure _ -> false) in
  let hcar = check (fun t -> try
      fst(dest_const(fst(strip_comb(rand(lhs(concl t)))))) =
        "pushforward_measure"
    with Failure _ -> false) in
  let hsub = check (fun t -> try
      let l,r = dest_binary "SUBSET" (concl t) in
      fst(dest_var l) = "ts" with Failure _ -> false) in
  let hcz = check (fun t -> try
      fst(dest_const(fst(strip_comb(rhs(concl t))))) = "group_centralizer"
    with Failure _ -> false) in
  let tac =
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[gl2_regular_semisimple] o
              hc "gl2_regular_semisimple") THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[twisted_section_fn_on] o
              hc "twisted_section_fn_on") THEN
  MP_TAC(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`;
    `c:((A->complex)->complex)^2^2`; `fa:((A->complex)->complex)^2^2->complex`;
    `f:((A->complex)->complex)^2^2->complex`; `cK:real`;
    `w:((A->complex)->complex)^2^2->real`] SPM_K3_W0_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`; `n:num`;
    `\x:num->((A->complex)->complex)^2^2.
       Cx(norm((phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->
         complex)->complex)^2^2)->((B->complex)->complex)^2^2) x)))`;
    `C:(num->((A->complex)->complex)^2^2)->bool`;
    `c:((A->complex)->complex)^2^2`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`] SPM_K3_W1)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(arch_haar_gl2 (k:A ring))`; `n:num`;
    `\t:num->((A->complex)->complex)^2^2.
       (phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->complex)->
         complex)^2^2)->((B->complex)->complex)^2^2) t)`;
    `C:(num->((A->complex)->complex)^2^2)->bool`] SPM_K3_BETA)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `?B. !x:num->((A->complex)->complex)^2^2. x IN (cartesian_product
    (0..SUC n) (\j:num. group_carrier(general_linear_group(infinite_adele_ring
      (k:A ring)))))
                    ==> norm((phia:((B->complex)->complex)^2^2->complex)
                               ((ps:(num->((A->complex)->complex)^2^2)->((B->
                                 complex)->complex)^2^2) x)) <= B` ASSUME_TAC
                                   THENL
   [MP_TAC(ISPECL [`l:B ring`; `phia:((B->complex)->complex)^2^2->complex`]
      SPM_K3_TF_BOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `B:real` THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(fun t -> MATCH_MP_TAC t THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (pushforward_measure
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
                  (ts:(num->((A->complex)->complex)^2^2)->bool)
                  (nu2:(((B->complex)->complex)^2^2)measure_space)) = ts`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o hpush) THEN
    REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o hcar) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    FIRST_ASSUM(MP_TAC o hsub) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (k:A
    ring))):(((A->complex)->complex)^2^2)group`; `(general_linear_topology
      (infinite_adele_ring k) (infinite_adele_topology
        k):(((A->complex)->complex)^2^2)topology)`;
    `c:((A->complex)->complex)^2^2`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`]
    SPM_HAAR_CENTRALIZER_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
    `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) d`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) y 0`;
    `c:((A->complex)->complex)^2^2`;
    `ts:(num->((A->complex)->complex)^2^2)->bool`;
    `pushforward_measure
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
        (ts:(num->((A->complex)->complex)^2^2)->bool)
       (nu2:(((B->complex)->complex)^2^2)measure_space)`]
    SPM_ARCH_TWISTED_STAB_WEIGHTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:((A->complex)->complex)^2^2`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`]
    SPM_ARCH_CENTRALIZER_WEIGHTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
    FIRST_ASSUM(fun t -> REWRITE_TAC[hcz t]) THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    DISCH_TAC] in
  tac in
  let SPM_K3_S2 = prove(S2_TM,
  S2_P1_TAC THEN S2_P2 THEN S2_P3 THEN S2_P4A_TAC THEN S2_P4B THEN S2_P5_TAC) in
  let ORB_TM =
      let t = `!(k:A ring) (l:B ring) (h:A->B)
  (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex)
    (f:((A->complex)->complex)^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex) (cK:real)
    (d:((B->complex)->complex)^2^2) (c:((A->complex)->complex)^2^2)
    (y:((B->complex)->complex)^2^2)
    (nu1:(((A->complex)->complex)^2^2)measure_space)
    (nu2:(((B->complex)->complex)^2^2)measure_space) (v:complex) (v':complex).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\
     sm = ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     is_arch_test_factor l phia /\
     jm = ring_matrix_map
            (\a. RESTRICTION (complex_embeddings l)
                   (\e. a (RESTRICTION (ring_carrier k) (e o h)))) /\
     (!g. f g =
          measure_integral (pi_measure n (arch_haar_gl2 k))
           (\x. phia(ps(\j. if j = SUC n
                             then group_mul
                               (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq x (n + 1))
                                       (group_id
        (general_linear_group(infinite_adele_ring k))))) g
                             else x j)))) /\
     &0 < cK /\
     (!g. g IN group_carrier(general_linear_group(infinite_adele_ring k)) ==> fa
       g = Cx cK * f g) /\
     (!G:(num->((A->complex)->complex)^2^2)->complex.
        borel_measurable_map (product_topology (0..SUC n)
               (\j. (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology
                   k):(((A->complex)->complex)^2^2)topology)),euclidean) G
        ==> measure_integral (arch_haar_gl2 l) (G o th) =
            cK % measure_integral (pi_measure (SUC n) (arch_haar_gl2 k)) G) /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     c IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     gl2_regular_semisimple (infinite_adele_ring k) c /\
     y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     jm c = group_mul (general_linear_group(infinite_adele_ring l)) (group_inv
       (general_linear_group(infinite_adele_ring l)) y)
              (group_mul (general_linear_group(infinite_adele_ring l))
                 (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
                   sm (extension_degree(k,l) h) d) y) /\
     haar_measure (subgroup_generated (general_linear_group(infinite_adele_ring
       k)) (group_centralizer (general_linear_group(infinite_adele_ring k))
         {c}))
       (subtopology (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k) :(((A->complex)->complex)^2^2)topology)
          (group_centralizer (general_linear_group(infinite_adele_ring k)) {c}))
            nu1 /\
     haar_measure (subgroup_generated (general_linear_group(infinite_adele_ring
       l)) {t | t IN group_carrier(general_linear_group(infinite_adele_ring l))
         /\
               group_mul (general_linear_group(infinite_adele_ring l))
                 (group_mul (general_linear_group(infinite_adele_ring l)) t d)
                 (group_inv (general_linear_group(infinite_adele_ring l)) (sm
                   t)) = d})
       (subtopology (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l) :(((B->complex)->complex)^2^2)topology) {t
           | t IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
               group_mul (general_linear_group(infinite_adele_ring l))
                 (group_mul (general_linear_group(infinite_adele_ring l)) t d)
                 (group_inv (general_linear_group(infinite_adele_ring l)) (sm
                   t)) = d}) nu2 /\
     twisted_coupled (general_linear_group(infinite_adele_ring l)) jm y nu1 nu2
       /\
     is_twisted_orbital_integral_on (general_linear_group(infinite_adele_ring
       l))
       (general_linear_topology (infinite_adele_ring l) (infinite_adele_topology
         l) :(((B->complex)->complex)^2^2)topology)
       sm d (arch_haar_gl2 l) nu2 phia v' /\
     is_orbital_integral_on (general_linear_group(infinite_adele_ring k))
       (general_linear_topology (infinite_adele_ring k) (infinite_adele_topology
         k) :(((A->complex)->complex)^2^2)topology)
       c (arch_haar_gl2 k) nu1 fa v
     ==> v' = v` in
  t in
  let tac = (
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  let hc s = check (fun t -> try fst(dest_const(fst(strip_comb(concl t)))) = s
                             with Failure _ -> false) in
  let hmk = check (fun t -> try rand(lhs(concl t)) = `(arch_haar_gl2 (k:A
    ring))`
                            with Failure _ -> false) in
  let ieq = prove
   (`!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; is_orbital_integral_on] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]
    THEN
  X_GEN_TAC `w':((B->complex)->complex)^2^2->real` THEN
  X_GEN_TAC `w:((A->complex)->complex)^2^2->real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o hv "v'") THEN FIRST_X_ASSUM(SUBST1_TAC o hv "v")
    THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[twisted_section_fn_on] o hc "twisted_section_fn_on") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
        `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`;
    `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `phia:((B->complex)->complex)^2^2->complex`;
    `d:((B->complex)->complex)^2^2`;
    `w':((B->complex)->complex)^2^2->real`; `cK:real`] SPM_K3_S1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`;
        `(ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`;
    `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
    `phia:((B->complex)->complex)^2^2->complex`;
    `d:((B->complex)->complex)^2^2`; `c:((A->complex)->complex)^2^2`;
    `y:((B->complex)->complex)^2^2`;
    `nu1:(((A->complex)->complex)^2^2)measure_space`;
    `nu2:(((B->complex)->complex)^2^2)measure_space`;
    `{t | t IN group_carrier (general_linear_group(infinite_adele_ring (l:B
      ring))) /\
          group_mul (general_linear_group(infinite_adele_ring (l:B ring)))
            (group_mul (general_linear_group(infinite_adele_ring (l:B ring))) t
              d) (group_inv (general_linear_group(infinite_adele_ring (l:B
                ring)))
            ((sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) t))
          = d}`;
    `{t | t IN (cartesian_product (0..SUC n) (\j:num.
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring))))) /\
          !j. j <= SUC n
              ==> group_mul (general_linear_group(infinite_adele_ring (k:A
                ring))) (group_mul (general_linear_group(infinite_adele_ring
                  (k:A ring))) (group_inv
                    (general_linear_group(infinite_adele_ring (k:A ring))) (t
                      j))
                    ((th:((B->complex)->complex)^2^2->num->((A->complex)->
                      complex)^2^2) d j)) (t((j + 1) MOD (n + 2))) =
                        (th:((B->complex)->complex)^2^2->num->((A->complex)->
                          complex)^2^2) d j}`;
    `f:((A->complex)->complex)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `w:((A->complex)->complex)^2^2->real`;
    `w':((B->complex)->complex)^2^2->real`; `cK:real`] SPM_K3_S2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\x. (w:((A->complex)->complex)^2^2->real) x %
           (fa:((A->complex)->complex)^2^2->complex)
             (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
               (group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
                 x) (group_mul (general_linear_group(infinite_adele_ring (k:A
                   ring))) c x))) =
    measure_integral (arch_haar_gl2 (k:A ring))
      (\x. Cx cK * ((f:((A->complex)->complex)^2^2->complex)
             (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
               (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
                 (group_inv (general_linear_group(infinite_adele_ring (k:A
                   ring))) x) c) x) *
             Cx(w x)))` SUBST1_TAC THENL
   [MATCH_MP_TAC ieq THEN X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    MP_TAC(SPEC `k:A ring` SPM_ARCH_HAAR_GL2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure; radon_measure;
      TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
    FIRST_ASSUM(fun t -> REWRITE_TAC[hmk t]) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
       (group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
         (x:((A->complex)->complex)^2^2))
        (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
          (c:((A->complex)->complex)^2^2) x) =
      group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
        (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
          (group_inv (general_linear_group(infinite_adele_ring (k:A ring))) x)
            c) x /\
      group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
        (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
          (group_inv (general_linear_group(infinite_adele_ring (k:A ring))) x)
            c) x IN
      group_carrier (general_linear_group(infinite_adele_ring (k:A ring)))`
    (CONJUNCTS_THEN2 SUBST1_TAC
       (fun t -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP t))) THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; COMPLEX_CMUL]) in
  prove(ORB_TM, tac);;

let SPM_LINV_INTEGRAL = prove
 (`!(G:A group) (m:A measure_space) (a:A) (h:A->real^N).
     left_invariant_measure G m /\ a IN group_carrier G
     ==> measure_integral m (\x. h(group_mul G a x)) = measure_integral m h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
         measure_real_integrable m (\x. h x$i)) /\
        measure_real_integral m (\x. h(group_mul G a x)$i) =
        measure_real_integral m (\x. h x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\y:A. (h:A->real^N) y$i`]
           LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[measure_integral; measure_integrable] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[]]);;

let SPM_ITL_CARR = prove
 (`!(G:A group) (x:num->A) N b.
     (!i. i < N ==> x i IN group_carrier G) /\ b IN group_carrier G
     ==> ITLIST (group_mul G) (list_of_seq x N) b IN group_carrier G`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; ITLIST; ITLIST_EXTRA] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `!i N. i < N ==> i < SUC N`];
    MATCH_MP_TAC GROUP_MUL THEN
    ASM_MESON_TAC[ARITH_RULE `!N. N < SUC N`]]);;

let SPM_SNOC_SHIFT =
  let SPM_ITL_FIRST = prove
 (`!(G:A group) (m:A) (x:num->A) (y:num->A) N b.
     m IN group_carrier G /\ (!i. i < N ==> x i IN group_carrier G) /\
     b IN group_carrier G /\ 0 < N /\
     y 0 = group_mul G m (x 0) /\ (!i. 0 < i /\ i < N ==> y i = x i)
     ==> ITLIST (group_mul G) (list_of_seq y N) b =
         group_mul G m (ITLIST (group_mul G) (list_of_seq x N) b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT_REFL] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[list_of_seq; ITLIST_EXTRA] THEN
  ASM_CASES_TAC `N = 0` THENL
   [SUBGOAL_THEN `(x:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[list_of_seq; ITLIST] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    SUBGOAL_THEN `(y:num->A) N = x N` SUBST1_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `!N. ~(N = 0) ==> 0 < N`;
                    ARITH_RULE `!N. N < SUC N`]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC GROUP_MUL) THEN
    ASM_SMT_TAC[ARITH_RULE `!i N. i < N ==> i < SUC N`;
                  ARITH_RULE `!N. ~(N = 0) ==> 0 < N`;
                  ARITH_RULE `!N. N < SUC N`]]) in
 prove
 (`!(G:A group) n (m1:A) (g:A) (m2:A) (x:num->A).
     m1 IN group_carrier G /\ g IN group_carrier G /\ m2 IN group_carrier G /\
     x IN cartesian_product (0..n) (\j. group_carrier G)
     ==> (\j. if j = SUC n
              then group_mul G (group_inv G (ITLIST (group_mul G)
                     (list_of_seq (group_mul (product_group (0..n) (\j. G))
                        (RESTRICTION (0..n) (\i. if i = 0 then m1 else group_id
                          G)) x)
                        (n + 1)) (group_id G)))
                     (group_mul G (group_mul G m1 g) m2)
              else group_mul (product_group (0..n) (\j. G))
                     (RESTRICTION (0..n) (\i. if i = 0 then m1 else group_id G))
                       x j) =
         group_mul (product_group (0..SUC n) (\j. G))
          (group_mul (product_group (0..SUC n) (\j. G))
            (RESTRICTION (0..SUC n) (\i. if i = 0 then m1 else group_id G))
            (\j. if j = SUC n
                 then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq x (n + 1)) (group_id G))) g
                 else x j))
          (RESTRICTION (0..SUC n) (\i. if i = SUC n then m2 else group_id G))`,
  let lcan = prove
   (`!(G:A group) a b. a IN group_carrier G /\ b IN group_carrier G
       ==> group_mul G (group_inv G a) (group_mul G a b) = b`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n + 1 ==> (x:num->A) i IN group_carrier G` ASSUME_TAC
    THENL
   [ASM_MESON_TAC[ARITH_RULE `!i n. i < n + 1 ==> i <= n`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) (list_of_seq (group_mul (product_group (0..n) (\j. G))
       (RESTRICTION (0..n) (\i. if i = 0 then m1 else group_id G)) x) (n + 1))
       (group_id G) =
    group_mul G m1 (ITLIST (group_mul G) (list_of_seq (x:num->A) (n + 1))
       (group_id G))` SUBST1_TAC THENL
   [MATCH_MP_TAC SPM_ITL_FIRST THEN
    ASM_SIMP_TAC[GROUP_ID; PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0;
                 ARITH_RULE `0 < n + 1`] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `!i n. i < n + 1 ==> i <= n`;
                 ARITH_RULE `!i. 0 < i ==> ~(i = 0)`; GROUP_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `p = ITLIST (group_mul G) (list_of_seq (x:num->A) (n + 1))
                    (group_id G)` THEN
  SUBGOAL_THEN `(p:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC SPM_ITL_CARR THEN
    ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j = SUC n` THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC n <= SUC n /\ ~(SUC n = 0)`] THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GROUP_MUL_LID;
                 GSYM GROUP_MUL_ASSOC; lcan];
    ALL_TAC] THEN
  ASM_CASES_TAC `(j:num) <= (n:num)` THEN
  ASM_SIMP_TAC[ARITH_RULE `!j n. j <= n ==> j <= SUC n`] THENL
   [ASM_CASES_TAC `j = 0` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    ASM_SMT_TAC[ARITH_RULE `!j n. ~(j <= n) /\ ~(j = SUC n) ==> ~(j <= SUC
      n)`]]);;

let SPM_K3_BI =
  let SPM_K3_KC_ID = prove
 (`!(k:A ring) (e:A->complex).
     e IN complex_embeddings k
     ==> complex_row_isometry
           ((lambda i j.
               ((group_id(general_linear_group(infinite_adele_ring k))
                 :((A->complex)->complex)^2^2)$i$j) e):complex^2^2)`,
  let det2 = prove
   (`!m:complex^2^2. ring_matrix_det complex_ring m =
                     m$1$1 * m$2$2 - m$1$2 * m$2$1`,
    GEN_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    SIMP_TAC[RING_DET_NUMSEG_2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; VECTOR_SUB]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_row_isometry; det2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; GENERAL_LINEAR_GROUP;
           RING_MATRIX_1_COMPONENT] THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION; ARITH] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX;
              REAL_ABS_NUM]) in
  (* The fibre over f is {e_j(f) |
  j <= SUC n} *)
  let SPM_EMB_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     f IN complex_embeddings k
     ==> {g | g IN complex_embeddings l /\
              RESTRICTION (ring_carrier k) (g o h) = f} =
         IMAGE (\j. RESTRICTION (ring_carrier l)
                      (\x. iota (group_pow (galois_group(k,l) h) sg j x) f))
               (0..SUC n)`,
  let emb_above = prove
   (`!(h:A->B) k l gk.
          number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
          gk IN complex_embeddings k
          ==> {g | g IN complex_embeddings l /\
                   RESTRICTION (ring_carrier k) (g o h) = gk}
              HAS_SIZE extension_degree (k,l) h`,
    (* ANT/infinite_places.ml *)
    ACCEPT_TAC COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE) in
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:A->complex`]
      emb_above) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN BETA_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`;
                   `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
                      (sg:B->B) j`; `f:A->complex`] SPM_EMB_OVER) THEN
    ASM_SIMP_TAC[GROUP_POW];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:A->complex`]
      emb_above) THEN
    ASM_SIMP_TAC[HAS_SIZE] THEN DISCH_THEN(K ALL_TAC) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG] THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN BETA_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC SPM_EMB_INJ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                            `iota:B->(A->complex)->complex`; `sg:B->B`;
                            `f:A->complex`; `n:num`] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC]]) in
  let SPM_PSI_KC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (t:num->((A->complex)->complex)^2^2) (e:B->complex).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     (!j e. j <= SUC n /\ e IN complex_embeddings k
            ==> complex_row_isometry ((lambda i i'. ((t j)$i$i')
              e):complex^2^2)) /\
     e IN complex_embeddings l
     ==> complex_row_isometry ((lambda i i'. ((ps t)$i$i') e):complex^2^2)`,
  let cemb = prove
   (`!k l (f:A->B) g.
        ring_homomorphism(k,l) f /\ g IN complex_embeddings l
        ==> RESTRICTION (ring_carrier k) (g o f) IN complex_embeddings k`,
    (* ANT/complex_embeddings.ml *)
    ACCEPT_TAC COMPLEX_EMBEDDINGS_COMPOSE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e' = RESTRICTION (ring_carrier k) ((e:B->complex) o (h:A->B))`
    THEN
  SUBGOAL_THEN `(e':A->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN MATCH_MP_TAC cemb THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. j <= SUC n /\
        (e:B->complex) = RESTRICTION (ring_carrier l)
          (\x. (iota:B->(A->complex)->complex) (group_pow (galois_group(k:A
            ring,l) (h:A->B))
                (sg:B->B) j x) (e':A->complex))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `e':A->complex`; `n:num`]
      SPM_EMB_FIBRE) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    DISCH_THEN(MP_TAC o SPEC `e:B->complex`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SELECT_RULE) THEN
  SUBGOAL_THEN
   `((lambda i i'.
     (((ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
       t)$i$i') e):complex^2^2) =
    (lambda i i'. (((t:num->((A->complex)->complex)^2^2)
       (@j. j <= SUC n /\
            (e:B->complex) = RESTRICTION (ring_carrier l)
              (\x. (iota:B->(A->complex)->complex) (group_pow (galois_group(k:A
                ring,l) (h:A->B))
                (sg:B->B) j x) (e':A->complex))))$i$i') e')`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_var(lhs(concl th)) && fst(dest_var(lhs(concl
     th))) = "ps"
                            then SUBST1_TAC th else failwith "") THEN
    ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; RESTRICTION_DEFINED]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
    (phia:((B->complex)->complex)^2^2->complex)
    (f:((A->complex)->complex)^2^2->complex).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) /\
     (!g. f g =
          measure_integral (pi_measure n (arch_haar_gl2 k))
           (\x. phia(ps(\j. if j = SUC n
                             then group_mul
                               (general_linear_group(infinite_adele_ring k))
                                   (group_inv
                                     (general_linear_group(infinite_adele_ring
                                       k))
                                     (ITLIST (group_mul
                                       (general_linear_group(infinite_adele_ring
                                         k)))
                                       (list_of_seq x (n + 1))
                                       (group_id
        (general_linear_group(infinite_adele_ring k))))) g
                             else x j)))) /\
     arch_bi_invariant l phia
     ==> arch_bi_invariant k f`,
  let ieq = prove
   (`!m (f:(num->((A->complex)->complex)^2^2)->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    SMT_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  let ext_app = prove
   (`!s (f:num->C). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
    REWRITE_TAC[IN_EXTENSIONAL]) in
  let psdef th = try fst(dest_var(lhs(concl th))) = "ps" with Failure _ -> false
    in
  let NPS tac thl (asl,w as gl) =
    tac (thl @ List.filter (fun th -> not(psdef th)) (map snd asl)) gl in
  let fdef th = try fst(dest_var(rator(lhs(snd(strip_forall(concl th))))))
                    = "f" with Failure _ -> false in
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
    GENERAL_LINEAR_GROUP)))] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`g:((A->complex)->complex)^2^2`;
    `m1:((A->complex)->complex)^2^2`; `m2:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` SPM_K3_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `left_invariant_measure (product_group (0..n) (\j:num.
    (general_linear_group(infinite_adele_ring (k:A ring))))) (pi_measure n
      (arch_haar_gl2 (k:A ring)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LEFT_INVARIANT_PI_MEASURE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (pi_measure n (arch_haar_gl2 (k:A ring))) =
                cartesian_product (0..n) (\j:num. group_carrier
                  (general_linear_group(infinite_adele_ring (k:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `left_invariant_measure (product_group (0..n) (\j:num.
     (general_linear_group(infinite_adele_ring (k:A ring))))) (pi_measure n
       (arch_haar_gl2 (k:A ring)))` THEN
    SIMP_TAC[left_invariant_measure; PRODUCT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism((product_group (0..SUC n) (\j:num.
    (general_linear_group(infinite_adele_ring (k:A
      ring))))),(general_linear_group(infinite_adele_ring (l:B ring))))
        (ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)`
          MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_PSI_GL_HOM THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC]
      THEN
  SUBGOAL_THEN `(RESTRICTION (0..SUC n) (\i. if i = 0 then
    (m1:((A->complex)->complex)^2^2) else group_id
      (general_linear_group(infinite_adele_ring (k:A ring))))) IN group_carrier
        (product_group (0..SUC n) (\j:num.
          (general_linear_group(infinite_adele_ring (k:A ring))))) /\
            (RESTRICTION (0..SUC n) (\i. if i = SUC n then
              (m2:((A->complex)->complex)^2^2) else group_id
                (general_linear_group(infinite_adele_ring (k:A ring))))) IN
                  group_carrier (product_group (0..SUC n) (\j:num.
                    (general_linear_group(infinite_adele_ring (k:A ring)))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN]
     RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier (product_group (0..SUC n) (\j:num.
     (general_linear_group(infinite_adele_ring (k:A ring)))))
        ==>
          (phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->complex)->
            complex)^2^2)->((B->complex)->complex)^2^2)(group_mul (product_group
              (0..SUC n) (\j:num. (general_linear_group(infinite_adele_ring (k:A
                ring))))) (group_mul (product_group (0..SUC n) (\j:num.
                  (general_linear_group(infinite_adele_ring (k:A ring)))))
                    (RESTRICTION (0..SUC n) (\i. if i = 0 then
                      (m1:((A->complex)->complex)^2^2) else group_id
                        (general_linear_group(infinite_adele_ring (k:A ring)))))
                          s) (RESTRICTION (0..SUC n) (\i. if i = SUC n then
                            (m2:((A->complex)->complex)^2^2) else group_id
                              (general_linear_group(infinite_adele_ring (k:A
                                ring))))))) =
            phia(ps s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    NPS SIMP_TAC [GROUP_MUL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    NPS SIMP_TAC [] THEN CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN DISCH_TAC
      THEN
    MATCH_MP_TAC SPM_PSI_KC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`;
                          `sg:B->B`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `e':A->complex`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[SPM_K3_KC_ID]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if fdef th then REWRITE_TAC[th] else failwith "fdef")
    THEN
  MP_TAC(ISPECL [`(product_group (0..n) (\j:num.
    (general_linear_group(infinite_adele_ring (k:A
      ring))))):(num->((A->complex)->complex)^2^2)group`; `(pi_measure n
        (arch_haar_gl2 (k:A ring)))`; `(RESTRICTION (0..n) (\i. if i = 0 then
          (m1:((A->complex)->complex)^2^2) else group_id
            (general_linear_group(infinite_adele_ring (k:A ring)))))`;
    `\x:num->((A->complex)->complex)^2^2.
      (phia:((B->complex)->complex)^2^2->complex)((ps:(num->((A->complex)->
        complex)^2^2)->((B->complex)->complex)^2^2)(\j. if j = SUC n
        then group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
          (group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
            (ITLIST (group_mul (general_linear_group(infinite_adele_ring (k:A
              ring))))
               (list_of_seq x (n + 1)) (group_id
                 (general_linear_group(infinite_adele_ring (k:A ring))))))
               (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
                 (group_mul (general_linear_group(infinite_adele_ring (k:A
                   ring))) m1 g) m2)
        else x j))`] SPM_LINV_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ieq THEN NPS REWRITE_TAC [] THEN
  X_GEN_TAC `x:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN BETA_TAC
    THEN
  MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring (k:A
    ring))):(((A->complex)->complex)^2^2)group`; `n:num`;
      `m1:((A->complex)->complex)^2^2`;
    `g:((A->complex)->complex)^2^2`; `m2:((A->complex)->complex)^2^2`;
    `x:num->((A->complex)->complex)^2^2`] SPM_SNOC_SHIFT) THEN
  NPS REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(x:num->((A->complex)->complex)^2^2) IN cartesian_product (0..n)
    (\j:num. group_carrier (general_linear_group(infinite_adele_ring (k:A
      ring))))` THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; ext_app;
              IN_NUMSEG; LE_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xe") (LABEL_TAC "xc")) THEN BETA_TAC
    THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [UNDISCH_TAC `~(j <= SUC n)` THEN ASM_REWRITE_TAC[LE_REFL];
    USE_THEN "xe" MATCH_MP_TAC THEN UNDISCH_TAC `~(j <= SUC n)` THEN ARITH_TAC;
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_INV THEN MATCH_MP_TAC SPM_ITL_CARR THEN
    REWRITE_TAC[GROUP_ID] THEN REPEAT STRIP_TAC THEN USE_THEN "xc" MATCH_MP_TAC
      THEN
    UNDISCH_TAC `i < n + 1` THEN ARITH_TAC;
    USE_THEN "xc" MATCH_MP_TAC THEN
    UNDISCH_TAC `j <= SUC n` THEN UNDISCH_TAC `~(j = SUC n)` THEN ARITH_TAC]);;

let SPM_K3_BI_SCALE = prove
 (`!(k:A ring) (f:((A->complex)->complex)^2^2->complex) (c:complex).
     arch_bi_invariant k f
     ==> arch_bi_invariant k
           (\g. if g IN group_carrier(general_linear_group(infinite_adele_ring
             k))
                then c * f g else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
    GENERAL_LINEAR_GROUP)))] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

let SPM_K3_RMAT_GL =

(* SPM_IOTA_IN_GL (FLT/archbifinite.ml) with the isometry hyp
  replaced by real entries, det 1 *)
  let SPM_K3_INCL_RGL = prove
 (`!(k:A ring) (w:A->real) (x:complex^2^2).
     w IN infinite_places k /\ (!i j. real(x$i$j)) /\
     x$1$1 * x$2$2 - x$1$2 * x$2$1 = Cx(&1)
     ==> arch_inf_gl_incl_at k w x IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  let agl = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2).
          w IN infinite_places k /\ (!i j. real(c$i$j)) /\
          c$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)
          ==> arch_gl_incl_at k w c IN
              group_carrier(general_linear_group(adele_ring k))`,
    let h0 = prove
     (`!(k:A ring) (w:A->real).
            w IN complex_infinite_places k
            ==> infinite_place_embedding k w IN complex_embeddings k /\
                ~(RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k
                    w) =
                  infinite_place_embedding k w)`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `infinite_place_embedding (k:A ring) (w:A->real) IN
                    complex_embeddings k` ASSUME_TAC THENL
       [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
        ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
          COMPLEX_INFINITE_PLACE_EMBEDDING) THEN
      ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM])
    and hc = prove
     (`!(k:A ring) (e:A->complex) (g:A->complex) (a:complex) (d:complex).
            e IN complex_embeddings k /\
            ~(RESTRICTION (ring_carrier k) (cnj o e) = e) /\
            g IN complex_embeddings k /\ cnj d = d
            ==> (if RESTRICTION (ring_carrier k) (cnj o g) = e then a
                 else if RESTRICTION (ring_carrier k) (cnj o g) =
                         RESTRICTION (ring_carrier k) (cnj o e)
                 then cnj a else d) =
                cnj(if g = e then a
                    else if g = RESTRICTION (ring_carrier k) (cnj o e)
                    then cnj a else d)`,
      REPEAT STRIP_TAC THEN
      ASM_CASES_TAC `g:A->complex = e` THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
      ASM_CASES_TAC `g = RESTRICTION (ring_carrier k) (cnj o (e:A->complex))`
          THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
      SUBGOAL_THEN
       `~(RESTRICTION (ring_carrier k) (cnj o g) = (e:A->complex)) /\
        ~(RESTRICTION (ring_carrier k) (cnj o g) =
          RESTRICTION (ring_carrier k) (cnj o (e:A->complex)))`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ])
    and hr = prove
     (`!(k:A ring) (w:A->real).
            w IN real_infinite_places k
            ==> infinite_place_embedding k w IN complex_embeddings k /\
                RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k
                    w)
                    =
                infinite_place_embedding k w`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
      REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
      X_GEN_TAC `x:A` THEN COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_CNJ];
          ALL_TAC] THEN
      UNDISCH_TAC `infinite_place_embedding (k:A ring) (w:A->real) IN
                    complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      ASM_SIMP_TAC[]) in
    let h1 = prove
     (`!(k:A ring) (w:A->real) (c:complex^2^2).
            w IN complex_infinite_places k
            ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP h0) THEN
      SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
               IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
               RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN MATCH_MP_TAC hc
           THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]])
    and rmr = prove
     (`!(k:A ring) (w:A->real) (c:complex^2^2).
            w IN real_infinite_places k /\ (!i j. real(c$i$j))
            ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP hr) THEN
      SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
               IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
               RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
        SUBGOAL_THEN
         `RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) =
          infinite_place_embedding (k:A ring) (w:A->real) <=>
          g = infinite_place_embedding k w`
        SUBST1_TAC THENL
         [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
        REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
        ASM_SMT_TAC[REAL_CNJ; CNJ_CX];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) (arch_gl_incl_at (k:A ring) w c)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THENL
       [MATCH_MP_TAC rmr THEN ASM_MESON_TAC[];
        MATCH_MP_TAC h1 THEN ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2] o
                ONCE_REWRITE_RULE[RING_MAT2_EXPAND]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SUBGOAL_THEN `ring_matrix_det (adele_ring k) (arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2)) = ring_1 (adele_ring k)`
    (fun th -> REWRITE_TAC[th; RING_UNIT_1]) THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$1$1`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$1$2`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$2$1`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$2$2`]
                  RING_MATRIX_DET_MAT2) THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[arch_gl_incl_at] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
        THEN
    REWRITE_TAC[ring_sub; adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    SUBGOAL_THEN
     `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) = Cx(&1)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_CX]; ALL_TAC] THEN
    UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]
         THEN
      UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
      UNDISCH_TAC
       `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) =
           Cx(&1)`
           THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CONV_TAC COMPLEX_RING;
      SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1; RING_NEG_0;
               RING_ADD_RZERO]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `x:complex^2^2`] agl) THEN
  ASM_REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
  SIMP_TAC[arch_inf_gl_incl_at; ring_matrix_map]) in
 prove
 (`!(k:A ring) (w:A->real) (a:real) (b:real) (c:real) (d:real).
     w IN infinite_places k /\ a * d - b * c = &1
     ==> arch_inf_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)) IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SPM_K3_INCL_RGL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC
     (INST_TYPE [`:complex^2`,`:A`; `:2`,`:N`]
        (SPEC `i:num` FINITE_INDEX_INRANGE)) THEN
    X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC
     (INST_TYPE [`:complex`,`:A`; `:2`,`:N`]
        (SPEC `j:num` FINITE_INDEX_INRANGE)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((p:num) = 1 \/ p = 2) /\ ((q:num) = 1 \/ q = 2)`
      MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX]];
    REWRITE_TAC[RING_MAT2_COMPONENT; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
    ASM_REWRITE_TAC[]]);;

(* copy of the local let of ISARCHTESTFACTOR_OF_FORALL_EQ_INTEGRAL_SNOC,
  FLT/archsplitmatch.ml *)
let SPM_CONTINUOUS_MAP_MAT2_IAR_GL =
  (* top-level copies of the local tactics, FLT/archsplitmatch.ml *)
  let cont_tac =
    REPEAT(FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN;
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN;
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB;
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV]) in
  let entry_tac h =
    MATCH_MP_TAC CONTINUOUS_MAP_INTO_INFINITE_ADELES_EQ THEN EXISTS_TAC h THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MAT2_COMPONENT] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_NEG];
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      MAP_EVERY (fun t ->
        MP_TAC(ISPECL [`tp:B topology`; `k:A ring`; t; `s:A->complex`]
               CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC)
       [`a:B->(A->complex)->complex`; `b:B->(A->complex)->complex`;
        `c:B->(A->complex)->complex`; `d:B->(A->complex)->complex`] THEN
      cont_tac THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]] in
  prove
 (`!(tp:B topology) (k:A ring) (a:B->(A->complex)->complex) b c d.
     continuous_map (tp,infinite_adele_topology k) a /\
     continuous_map (tp,infinite_adele_topology k) b /\
     continuous_map (tp,infinite_adele_topology k) c /\
     continuous_map (tp,infinite_adele_topology k) d /\
     (!x s. x IN topspace tp /\ s IN complex_embeddings k
            ==> ~(a x s * d x s - b x s * c x s = Cx(&0)))
     ==> continuous_map
          (tp,general_linear_topology (infinite_adele_ring k)
                                      (infinite_adele_topology k))
          (\x. ring_mat2 (a x) (b x) (c x) (d x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN topspace tp
        ==> (a:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k) /\
            (b:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k) /\
            (c:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k) /\
            (d:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CONTINUOUS_MAP_INTO_INFINITE_ADELES]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN topspace tp
        ==> ring_sub (infinite_adele_ring k)
              (ring_mul (infinite_adele_ring k)
                ((a:B->(A->complex)->complex) x) (d x))
              (ring_mul (infinite_adele_ring k) (b x) (c x)) IN
            ring_carrier(infinite_adele_ring k) /\
            ring_inv (infinite_adele_ring k)
             (ring_sub (infinite_adele_ring k)
               (ring_mul (infinite_adele_ring k) (a x) (d x))
               (ring_mul (infinite_adele_ring k) (b x) (c x))) IN
            ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[RING_INV]
     `!(r:(A->complex)ring) x. x IN ring_carrier r
        ==> x IN ring_carrier r /\ ring_inv r x IN ring_carrier r`) THEN
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN topspace tp
        ==> ring_unit (infinite_adele_ring k)
             (ring_sub (infinite_adele_ring k)
               (ring_mul (infinite_adele_ring k)
                 ((a:B->(A->complex)->complex) x) (d x))
               (ring_mul (infinite_adele_ring k) (b x) (c x)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING; RING_SUB; RING_MUL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `g:A->complex`] INFINITE_ADELE_EVAL_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x s. x IN topspace tp /\ s IN complex_embeddings k
          ==> ((ring_matrix_inv (infinite_adele_ring k)
                (ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x)
                           (d x)))$1$1) s =
              inv(a x s * d x s - b x s * c x s) * d x s /\
              ((ring_matrix_inv (infinite_adele_ring k)
                (ring_mat2 (a x) (b x) (c x) (d x)))$1$2) s =
              inv(a x s * d x s - b x s * c x s) * --(b x s) /\
              ((ring_matrix_inv (infinite_adele_ring k)
                (ring_mat2 (a x) (b x) (c x) (d x)))$2$1) s =
              inv(a x s * d x s - b x s * c x s) * --(c x s) /\
              ((ring_matrix_inv (infinite_adele_ring k)
                (ring_mat2 (a x) (b x) (c x) (d x)))$2$2) s =
              inv(a x s * d x s - b x s * c x s) * a x s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `s:A->complex`] INFINITE_ADELE_EVAL_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MAT2_COMPONENT; RING_INV;
                 RING_NEG; RING_SUB; RING_MUL; INFINITE_ADELE_RING_INV_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tp:B topology`; `infinite_adele_ring (k:A ring)`;
    `infinite_adele_topology (k:A ring)`;
    `\x:B. ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x) (d x)`]
   CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT; ETA_AX] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [entry_tac `\(s:A->complex) (x:B).
                 inv((a:B->(A->complex)->complex) x s * d x s - b x s * c x s) *
                 d x s`;
    entry_tac `\(s:A->complex) (x:B).
                 inv((a:B->(A->complex)->complex) x s * d x s - b x s * c x s) *
                 --(b x s)`;
    entry_tac `\(s:A->complex) (x:B).
                 inv((a:B->(A->complex)->complex) x s * d x s - b x s * c x s) *
                 --(c x s)`;
    entry_tac `\(s:A->complex) (x:B).
                 inv((a:B->(A->complex)->complex) x s * d x s - b x s * c x s) *
                 a x s`]);;
