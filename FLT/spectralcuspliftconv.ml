(* ========================================================================= *)
(* Right convolution on the spectral carrier of a slab fundamental domain:   *)
(* for a continuous compactly supported g on adelic GL2, right convolution   *)
(* by g and by its flat lift to operators t and t' on the spectrum           *)
(* carrier, linear almost everywhere and bounded, with t' adjoint to t for   *)
(* the weighted pairing; the flat lift of a factorizable test function is    *)
(* factorizable; a right translation by an archimedean row isometry lifts    *)
(* to a bounded map commuting with every lift of right convolution by a      *)
(* level spherical test function. General                                    *)
(* lemmas used here are top-level theorems.                                  *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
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
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/finite_fields.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "FLT/spectralleaves.ml";;
needs "FLT/spectralcarrier.ml";;
needs "FLT/exactfundomain.ml";;
needs "FLT/idelecharnorm.ml";;
needs "FLT/spectralcusp.ml";;
needs "FLT/spectralcuspops.ml";;
needs "FLT/cuspconvolution.ml";;
needs "FLT/spectralcuspadj.ml";;
needs "FLT/measureconv.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/measurel2operator.ml";;

let spectralcuspliftconv_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Measurability of products and inverses of positive real functions and     *)
(* integrals against a density measure with a positive density (signed       *)
(* real and complex integrands), and integrals equal componentwise.          *)
(* Copies of local lemmas of spectralcusplift.ml: l175_zmmul,                *)
(* l175_zminv, l175_zmeq, l175_zdr, l175_ztr and l175_zdc.                   *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_LIFT_O_INV_OF_POS = prove
 (`!(m:A measure_space) (g:A->real).
        measure_measurable m (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 < g x)
        ==> measure_measurable m (lift o (\x. inv(g x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `t:real^1->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `{y:real^1 | y IN {z:real^1 | &0 < drop z} /\ lift(inv(drop y)) IN
      t}` o
    REWRITE_RULE[measure_measurable]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\y:real^1. lift(inv(drop y))) = lift o inv o drop`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_INV THEN
      REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID; IN_ELIM_THM] THEN
      MESON_TAC[REAL_LT_IMP_NZ];
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; LIFT_DROP] THEN
    ASM_MESON_TAC[]]);;

let MEASURE_INTEGRAL_EQ_OF_COMPONENTS = prove
 (`!(m1:A measure_space) (m2:A measure_space) (h1:A->real^N) (h2:A->real^N).
        (!i. 1 <= i /\ i <= dimindex(:N)
             ==> (measure_real_integrable m1 (\x. h1 x$i) <=>
                  measure_real_integrable m2 (\x. h2 x$i)) /\
                 measure_real_integral m1 (\x. h1 x$i) =
                 measure_real_integral m2 (\x. h2 x$i))
        ==> measure_integral m1 h1 = measure_integral m2 h2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable (m1:A measure_space) (h1:A->real^N) <=>
                measure_integrable (m2:A measure_space) (h2:A->real^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The continuous members form a complex subspace, and right convolution     *)
(* by a continuous compactly supported function is exactly additive and      *)
(* homogeneous on continuous functions.                                      *)
(* ------------------------------------------------------------------------- *)

let CONT_MEMBER_SUBMODULE_ZERO_ADD_CMUL = prove
 (`!(k:A ring)
    (s:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
    (xi:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex).
     (\x. Cx(&0)) IN cont_member_submodule k s xi /\
     (!f g. f IN cont_member_submodule k s xi /\
            g IN cont_member_submodule k s xi
            ==> (\x. f x + g x) IN cont_member_submodule k s xi) /\
     (!(a:complex) f. f IN cont_member_submodule k s xi
                      ==> (\x. a * f x) IN cont_member_submodule k s xi)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cont_member_submodule; member_submodule; IN_ELIM_THM;
              AUTOMORPHIC_FUNCTION_EQ_LS_XI_MEASURE_LP_2;
              is_ls_xi_function] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_RZERO; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
                IN_UNIV; measure_lp; IN_ELIM_THM; MEASURE_MEASURABLE_CONST;
                COMPLEX_NORM_0; RPOW_ZERO] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB; MEASURE_LP_2_ADD; ETA_AX;
                 CONTINUOUS_MAP_VECTOR_ADD];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_LP_2_COMPLEX_LMUL; CONTINUOUS_MAP_COMPLEX_MUL;
                 CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

let CONV_OP_ADD_CMUL_OF_CONTINUOUS = prove
 (`!(k:A ring)
    (g:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
    u v (a:complex).
     number_field k /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology k),
                     euclidean) g /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
      ((general_linear_topology (adele_ring k) (adele_topology k)) closure_of
       {x | x IN topspace (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) /\
            ~(g x = Cx(&0))}) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology k),
                     euclidean) u /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology k),
                     euclidean) v
     ==> conv_op k g (\y. u y + v y) =
         (\x. conv_op k g u x + conv_op k g v x) /\
         conv_op k g (\y. a * u y) = (\x. a * conv_op k g u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w x. continuous_map (general_linear_topology (adele_ring (k:A ring))
                           (adele_topology k),euclidean) w /\
          x IN group_carrier(general_linear_group(adele_ring k))
          ==> measure_integrable
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               (\y. w(group_mul (general_linear_group(adele_ring k)) x y) *
                    (g:((((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                       ->complex) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (general_linear_topology (adele_ring (k:A ring))
                        (adele_topology k),euclidean)
        (\y. (w:((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                ->complex)
             (group_mul (general_linear_group(adele_ring k)) x y))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\y. (w:((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                ->complex)
             (group_mul (general_linear_group(adele_ring (k:A ring))) x y)) =
        w o (\y. group_mul (general_linear_group(adele_ring k)) x y)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
                    (adele_topology k):((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                    topology` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
                   CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN CONJ_TAC THENL
     [MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
      EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
                    (adele_topology k):((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                    topology` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `g:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex`;
           `g:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex`;
           `group_id(general_linear_group(adele_ring (k:A ring))):
             ((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
           `&0:real`]
           HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
        ASM_SIMP_TAC[GROUP_ID];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MP_TAC(ISPECL [`k:A ring`; `g:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex`;
           `\y. (w:((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                ->complex)
             (group_mul (general_linear_group(adele_ring (k:A ring))) x y)`]
        MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[conv_op; right_convolution; FUN_EQ_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_RZERO] THENL
   [REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ADD]
     `!m (f:B->real^N) h.
        measure_integrable m f /\ measure_integrable m h
        ==> measure_integral m (\x. f x + h x) =
            measure_integral m f + measure_integral m h`) THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* Right convolution by a continuous compactly supported function maps       *)
(* continuous members to continuous members.                                 *)
(* ------------------------------------------------------------------------- *)

let CONV_OP_IN_CONT_MEMBER_SUBMODULE = prove
 (`!(k:A ring) (alpha:real) (beta:real)
    (s:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
    (sg:real)
    (xi:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)
    (g:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
    ph.
     number_field k /\ is_slab_fundamental_domain k alpha beta s /\
     group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
     has_modulus k xi sg /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology k),
                     euclidean) g /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
      ((general_linear_topology (adele_ring k) (adele_topology k)) closure_of
       {x | x IN topspace (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) /\
            ~(g x = Cx(&0))}) /\
     ph IN cont_member_submodule k s xi
     ==> conv_op k g ph IN cont_member_submodule k s xi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`;
    `sg:real`; `xi:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex`;
    `g:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex`]
    EXISTS_NORM_TO_CARRIER_RIGHT_CONV_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPEC
    `ph:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex` o
    CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(ph:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) IN
       cont_member_submodule k s xi` THEN
  REWRITE_TAC[cont_member_submodule; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `right_convolution (general_linear_group(adele_ring (k:A ring)))
      (@m. haar_measure (general_linear_group(adele_ring k))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)
      (ph:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
      g` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; conv_op] THEN BETA_TAC THEN
    SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_RIGHT_CONV_OF_CONTINUOUS_OF_HAS_COMPACT_SUPPORT THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of a matrix over a product ring is the pair of the        *)
(* determinants of its two component matrices.                               *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_PROD_RING = prove
 (`!(r:A ring) (r':B ring) (m:(A#B)^N^N).
     ring_matrix (prod_ring r r') m
     ==> ring_matrix_det (prod_ring r r') m =
         (ring_matrix_det r (ring_matrix_map FST m),
          ring_matrix_det r' (ring_matrix_map SND m))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_DET_MAP THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent translates q |-> f(n(q) g) of a continuous function f on    *)
(* adelic GL2 are continuous in q, hence integrable over the normalized      *)
(* adelic box (the integrands of constant terms).                            *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_GL2_UNIPOTENT_MUL_COMPOSE = prove
 (`!(k:A ring)
   (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)
       (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)).
     number_field k /\
     continuous_map (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k),euclidean) f /\
     g IN group_carrier(general_linear_group(adele_ring (k:A ring)))
     ==> continuous_map (adele_topology k,euclidean)
          (\q:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)). f(group_mul (general_linear_group(adele_ring (k:A
              ring)))
             (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\q:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)). (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring
         (k:A ring)))
       (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) g)) =
    f o (\q:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)). group_mul (general_linear_group(adele_ring (k:A ring)))
       (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) g)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology (adele_ring (k:A ring)) (adele_topology
    k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_CONST;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2]);;

let MEASURE_INTEGRABLE_ADELIC_BOX_UNIPOTENT_MUL = prove
 (`!(k:A ring)
   (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)
       (g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)).
     number_field k /\
     continuous_map (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k),euclidean) f /\
     g IN group_carrier(general_linear_group(adele_ring (k:A ring)))
     ==> measure_integrable (measure_scale (inv(measure_value (@h.
       haar_measure (ring_additive_group(adele_ring (k:A ring)))
         (adele_topology k) h) (adelic_box (k:A ring) (@w. free_basis
           (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
             (extension_degree (subfield_generated k {},k) I) w))))
               (restrict_measure (@h. haar_measure
                 (ring_additive_group(adele_ring (k:A ring))) (adele_topology
                   k) h) (adelic_box (k:A ring) (@w. free_basis
                     (integer_ring,ring_of_integers (k:A ring)) (ring_of_int
                       k) (extension_degree (subfield_generated k {},k) I) w))))
          (\q:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)). f(group_mul (general_linear_group(adele_ring (k:A
              ring)))
             (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `haar_measure (ring_additive_group(adele_ring (k:A ring)))
      (adele_topology k) (@h. haar_measure (ring_additive_group(adele_ring
        (k:A ring))) (adele_topology k) h)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS]; ALL_TAC]
       THEN
  SUBGOAL_THEN `free_basis (integer_ring,ring_of_integers (k:A ring))
      (ring_of_int k)
      (extension_degree (subfield_generated k {},k) I)
      (@w. free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
         (extension_degree (subfield_generated k {},k) I) w)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[RING_OF_INTEGERS_FREE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(@w. free_basis (integer_ring,ring_of_integers (
      k:A ring)) (ring_of_int k) (extension_degree (subfield_generated k
      {},k) I) w)`;
        `(@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)`;
            `(measure_scale (inv(measure_value (@h. haar_measure
              (ring_additive_group(adele_ring (k:A ring))) (adele_topology k)
                h) (adelic_box (k:A ring) (@w. free_basis
                  (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
                    (extension_degree (subfield_generated k {},k) I)
                      w)))) (restrict_measure (@h. haar_measure
                        (ring_additive_group(adele_ring (k:A ring)))
                          (adele_topology k) h) (adelic_box (k:A ring) (@w.
                            free_basis (integer_ring,ring_of_integers (k:A
                              ring)) (ring_of_int k) (extension_degree
                                (subfield_generated k {},k) I) w))))`]
                                  ADELIC_BOX_HAAR_MEASURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`adele_topology(k:A ring)`;
    `K:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->bool`] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_UNIPOTENT_MUL_COMPOSE] THEN
  REWRITE_TAC[GSYM INTER] THEN ASM_SIMP_TAC[]);;

the_interface := spectralcuspliftconv_saved_interface;;
