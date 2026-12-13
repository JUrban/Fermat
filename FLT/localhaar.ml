(* ========================================================================= *)
(* Haar measures on GL_2 of a local field and of a semilocal product: GL_N   *)
(* over a field with a nonarchimedean absolute value and compact unit ball   *)
(* has a Haar measure (index content on the balls |g_ij - 1_ij| <=           *)
(* (1/2)^(n+1)); GL_N of a finite product ring is the product of the GL_N    *)
(* groups (group isomorphism and homeomorphism), so                          *)
(* it has a Haar measure; hence LOCAL_HAAR and SEMILOCAL_HAAR (the           *)
(* unconditional forms of LOCAL_HAAR_OF_EXISTENCE and                        *)
(* SEMILOCAL_HAAR_OF_EXISTENCE of FLT/orbscalar.ml); then the orbital        *)
(* integral of a U-bi-invariant function as a finite sum.                    *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 11 of the 13 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/binomial.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/algmisc.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_degree.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/vectorspaces.ml";;
needs "Multivariate/gamma.ml";;
needs "ANT/different.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/orbscalar.ml";;

let localhaar_saved_interface = !the_interface;;
prioritize_num();;

(* Haar measures on GL_N of a local field.                                   *)

let GENERAL_LINEAR_ABSOLUTE_VALUE_HAAR_EXISTS = prove
 (`!(l:B ring) (f:B->real).
     field l /\ nonarchimedean_absolute_value l f /\
     second_countable (mtopology(absolute_value_metric l f)) /\
     compact_in (mtopology(absolute_value_metric l f))
                (mcball (absolute_value_metric l f) (ring_0 l,&1))
     ==> ?m:(B^N^N)measure_space.
           haar_measure (general_linear_group l)
             (general_linear_topology l (mtopology(absolute_value_metric l f)))
             m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`l:B ring`; `f:B->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group l:(B^N^N)group`;
    `general_linear_topology l (mtopology(absolute_value_metric l f))
     :(B^N^N)topology`;
    `\n. {g:B^N^N | g IN group_carrier(general_linear_group (l:B ring)) /\
              !i j. 1 <= i /\ i <= dimindex(:N) /\
                    1 <= j /\ j <= dimindex(:N)
                    ==> (f:B->real)(ring_sub l (g$i$j)
                                     ((ring_matrix_1 l:B^N^N)$i$j)) <=
                        inv(&2) pow (n + 1)}`]
   HAAR_MEASURE_INDEX_CONTENT) THEN
  ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_COMPACT_OPEN_SUBGROUP THEN
    EXISTS_TAC `inv(&2) pow (n + 1)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_1_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ARITH_TAC];
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow (SUC n + 1)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ARITH_TAC;
    X_GEN_TAC `v:B^N^N->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->real`; `v:B^N^N->bool`]
      GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_NEIGHBOURHOOD_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`inv(&2)`; `e:real`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET (v:A->bool) ==> t SUBSET s ==> t SUBSET v`)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow (n + 1)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&2) pow n` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ARITH_TAC]);;
let GENERAL_LINEAR_ADIC_COMPLETION_HAAR_EXISTS = prove
 (`!(r:A ring) (P:A->bool).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     COUNTABLE(ring_carrier r) /\ FINITE(ring_carrier(quotient_ring r P))
     ==> ?m:(((num->A->bool)#(num->A->bool)->bool)^N^N)measure_space.
           haar_measure
            (general_linear_group(fraction_ring(adic_completion_ring r P)))
            (general_linear_topology (fraction_ring(adic_completion_ring r P))
               (adic_completion_field_topology r P)) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (r:A ring) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `adic_completion_ring (r:A ring) P`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[adic_completion_field_topology] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `&2:real`;
    `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
         then &0
         else &2 zpow --(dedekind_valuation
                (adic_completion_ring r P,
                 fraction_ring(adic_completion_ring r P))
                (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a})
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P)) x)`]
   DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_ABSOLUTE_VALUE_HAAR_EXISTS THEN
  ASM_SMT_TAC[]);;
let LOCAL_HAAR = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0(ring_of_integers k)})
     ==> haar_measure
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (local_haar k p) /\
         measure_finite (local_haar k p) (local_integral_set k p) /\
         measure_value (local_haar k p) (local_integral_set k p) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LOCAL_HAAR_OF_EXISTENCE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GENERAL_LINEAR_ADIC_COMPLETION_HAAR_EXISTS THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS] THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  ASM_MESON_TAC[RING_OF_INTEGERS]);;

(* GL_N of a finite product ring; Haar measures on it; the semilocal         *)
(* Haar measure.                                                             *)

let GENERAL_LINEAR_GROUP_PRODUCT_RING = prove
 (`!(k:K->bool) (r:K->A ring) (g:(K->A)^N^N).
     g IN group_carrier(general_linear_group(product_ring k r)) <=>
     ring_matrix (product_ring k r) g /\
     !i. i IN k
         ==> ring_matrix_map (\x:K->A. x i) g IN
             group_carrier(general_linear_group (r i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_CASES_TAC `ring_matrix (product_ring k (r:K->A ring)) (g:(K->A)^N^N)` THEN
  ASM_REWRITE_TAC[RING_UNIT_PRODUCT_RING] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ring_matrix ((r:K->A ring) i)
              (ring_matrix_map (\x:K->A. x i) (g:(K->A)^N^N)) /\
            ring_matrix_det (r i) (ring_matrix_map (\x:K->A. x i) g) =
            ring_matrix_det (product_ring k r) g i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `product_ring k (r:K->A ring)` THEN
      ASM_SIMP_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM];
      MP_TAC(ISPECL [`product_ring k (r:K->A ring)`; `(r:K->A ring) i`;
                     `\x:K->A. x i`; `g:(K->A)^N^N`] RING_MATRIX_DET_MAP) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`product_ring k (r:K->A ring)`; `g:(K->A)^N^N`]
    RING_MATRIX_DET) THEN
  REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;
let RING_MATRIX_MAP_PROJECTION_GLUE = prove
 (`!(k:K->bool) (p:K->A^N^M) i.
     i IN k
     ==> ring_matrix_map (\x:K->A. x i)
           ((lambda a b. RESTRICTION k (\j. (p j)$a$b)):(K->A)^N^M) = p i`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;
let GENERAL_LINEAR_GROUP_PRODUCT_RING_GLUE = prove
 (`!(k:K->bool) (r:K->A ring) (p:K->A^N^N).
     (!i. i IN k ==> p i IN group_carrier(general_linear_group (r i)))
     ==> ((lambda a b. RESTRICTION k (\j. (p j)$a$b)):(K->A)^N^N) IN
         group_carrier(general_linear_group(product_ring k r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_PROJECTION_GLUE] THEN
  REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
  REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i':K`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  ASM_MESON_TAC[]);;
let GROUP_ISOMORPHISM_GENERAL_LINEAR_PRODUCT_RING = prove
 (`!(k:K->bool) (r:K->A ring).
     group_isomorphism
      (general_linear_group(product_ring k r):((K->A)^N^N)group,
       product_group k (\i. general_linear_group (r i)))
      (\g. RESTRICTION k (\i. ring_matrix_map (\x:K->A. x i) g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSIONAL; IN_ELIM_THM;
                  RESTRICTION] THEN MESON_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION]];
    REWRITE_TAC[EXTENSION; IN_IMAGE; PRODUCT_GROUP] THEN
    X_GEN_TAC `p:K->A^N^N` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:(K->A)^N^N` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      ASM_SMT_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING];
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `(lambda a b. RESTRICTION k (\j. ((p:K->A^N^N) j)$a$b)):(K->A)^N^N` THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING_GLUE] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_PROJECTION_GLUE]];
    MAP_EVERY X_GEN_TAC [`x:(K->A)^N^N`; `y:(K->A)^N^N`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING; ring_matrix; PRODUCT_RING;
                cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[CART_EQ] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN k` THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `i:K`) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\m:A^N^N. m$a$b`) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      ASM_SMT_TAC[]]]);;
let RING_MATRIX_INV_PRODUCT_RING_GLUE = prove
 (`!(k:K->bool) (r:K->A ring) (p:K->A^N^N).
     (!i. i IN k ==> p i IN group_carrier(general_linear_group (r i)))
     ==> ring_matrix_inv (product_ring k r)
           ((lambda a b. RESTRICTION k (\j. (p j)$a$b)):(K->A)^N^N) =
         (lambda a b. RESTRICTION k
                        (\j. (ring_matrix_inv (r j) (p j))$a$b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `r:K->A ring`; `p:K->A^N^N`]
    GENERAL_LINEAR_GROUP_PRODUCT_RING_GLUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:K` THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`product_ring k (r:K->A ring)`; `(r:K->A ring) i`;
                   `\x:K->A. x i`;
                   `(lambda a b. RESTRICTION k (\j. ((p:K->A^N^N) j)$a$b))
                    :(K->A)^N^N`] RING_MATRIX_MAP_INV) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION;
                 RING_MATRIX_MAP_PROJECTION_GLUE] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:A^N^N. m$a$b`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_INV) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING; ring_matrix; PRODUCT_RING;
                cartesian_product; EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;
let HOMEOMORPHIC_MAP_GENERAL_LINEAR_PRODUCT_RING = prove
 (`!(k:K->bool) (r:K->A ring) (top:K->A topology).
     (!i. i IN k ==> topspace(top i) = ring_carrier(r i))
     ==> homeomorphic_map
          (general_linear_topology (product_ring k r) (product_topology k top)
             :((K->A)^N^N)topology,
           product_topology k (\i. general_linear_topology (r i) (top i)))
          (\g. RESTRICTION k (\i. ring_matrix_map (\x:K->A. x i) g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace(product_topology k (top:K->A topology)) =
    ring_carrier(product_ring k (r:K->A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF] THEN
    REWRITE_TAC[cartesian_product; EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC
   `\p:K->A^N^N. (lambda a b. RESTRICTION k (\j. (p j)$a$b)):(K->A)^N^N` THEN
  REWRITE_TAC[homeomorphic_maps] THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              o_DEF] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSIONAL; IN_ELIM_THM;
                  RESTRICTION] THEN MESON_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION;
                   CONTINUOUS_MAP_PRODUCT_PROJECTION]];
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                o_DEF; cartesian_product; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING_GLUE]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[LAMBDA_BETA] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSIONAL; IN_ELIM_THM;
                    RESTRICTION] THEN MESON_TAC[];
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        SUBGOAL_THEN
         `(\x:K->A^N^N. (x j)$a$b) = (\g:A^N^N. g$a$b) o (\x. x j)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `general_linear_topology ((r:K->A ring) j)
                      ((top:K->A topology) j):(A^N^N)topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION;
                     CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:K->A^N^N. RESTRICTION k
                    (\j. (ring_matrix_inv ((r:K->A ring) j) (x j))$a$b)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_DEF;
                    cartesian_product; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MATRIX_INV_PRODUCT_RING_GLUE; LAMBDA_BETA];
        REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSIONAL; IN_ELIM_THM;
                      RESTRICTION] THEN MESON_TAC[];
          X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
          SUBGOAL_THEN
           `(\x:K->A^N^N. (ring_matrix_inv ((r:K->A ring) j) (x j))$a$b) =
            (\g:A^N^N. (ring_matrix_inv (r j) g)$a$b) o (\x. x j)`
          SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `general_linear_topology ((r:K->A ring) j)
                        ((top:K->A topology) j):(A^N^N)topology` THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION;
                       CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]]]];
    X_GEN_TAC `g:(K->A)^N^N` THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:K` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    UNDISCH_TAC `(g:(K->A)^N^N) IN
      group_carrier(general_linear_group(product_ring k (r:K->A ring)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING; ring_matrix; PRODUCT_RING;
                cartesian_product; EXTENSIONAL; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:num`; `b:num`] o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `p:K->A^N^N` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:K` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_PROJECTION_GLUE]]);;
let EXISTS_HAAR_MEASURE_GENERAL_LINEAR_PRODUCT_RING = prove
 (`!(k:K->bool) (r:K->A ring) (top:K->A topology).
     FINITE k /\
     (!i. i IN k
          ==> topspace(top i) = ring_carrier(r i) /\
              (?m:(A^N^N)measure_space.
                 haar_measure (general_linear_group (r i))
                   (general_linear_topology (r i) (top i)) m) /\
              second_countable
               (general_linear_topology (r i) (top i):(A^N^N)topology))
     ==> ?m:((K->A)^N^N)measure_space.
           haar_measure (general_linear_group (product_ring k r))
             (general_linear_topology (product_ring k r)
               (product_topology k top)) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?mm:K->(A^N^N)measure_space.
      !i. i IN k
          ==> haar_measure (general_linear_group ((r:K->A ring) i))
                (general_linear_topology (r i) ((top:K->A topology) i))
                (mm i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K->bool`;
    `\i. general_linear_group ((r:K->A ring) i):(A^N^N)group`;
    `\i. general_linear_topology ((r:K->A ring) i) ((top:K->A topology) i)
         :(A^N^N)topology`;
    `mm:K->(A^N^N)measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:(K->A^N^N)measure_space`
    (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:K->bool`; `r:K->A ring`; `top:K->A topology`]
    HOMEOMORPHIC_MAP_GENERAL_LINEAR_PRODUCT_RING) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(K->A^N^N)->(K->A)^N^N`) THEN
  EXISTS_TAC
   `pushforward_measure (g:(K->A^N^N)->(K->A)^N^N)
     (group_carrier(general_linear_group(product_ring k (r:K->A ring))))
     (mu:(K->A^N^N)measure_space)` THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`product_group k (\i. general_linear_group ((r:K->A ring) i))
     :(K->A^N^N)group`;
    `product_topology k (\i. general_linear_topology ((r:K->A ring) i)
                               ((top:K->A topology) i))
     :(K->A^N^N)topology`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
    EXISTS_TAC `\g:(K->A)^N^N. RESTRICTION k
                  (\i. ring_matrix_map (\x:K->A. x i) g)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM_GENERAL_LINEAR_PRODUCT_RING] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[homeomorphic_maps]) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `\g:(K->A)^N^N. RESTRICTION k
                  (\i. ring_matrix_map (\x:K->A. x i) g)` THEN
    ONCE_REWRITE_TAC[HOMEOMORPHIC_MAPS_SYM] THEN ASM_REWRITE_TAC[]]);;
let SEMILOCAL_HAAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)})
     ==> haar_measure (general_linear_group (completion_fibre (k,l) h v))
           (general_linear_topology (completion_fibre (k,l) h v)
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P)))
           (semilocal_haar (k,l) h v) /\
         measure_finite (semilocal_haar (k,l) h v)
           (semilocal_integral_set (k,l) h v) /\
         measure_value (semilocal_haar (k,l) h v)
           (semilocal_integral_set (k,l) h v) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SEMILOCAL_HAAR_OF_EXISTENCE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GENERAL_LINEAR_PRODUCT_RING THEN
  ASM_SIMP_TAC[FINITE_PRIME_FIBRE] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(l:B ring)) /\
    ~(P = {ring_0(ring_of_integers l)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_REWRITE_TAC[topological_ring] THEN SMT_TAC[];
    MATCH_MP_TAC GENERAL_LINEAR_ADIC_COMPLETION_HAAR_EXISTS THEN
    ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    MATCH_MP_TAC
      SECOND_COUNTABLE_GENERAL_LINEAR_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS]]);;

the_interface := localhaar_saved_interface;;
