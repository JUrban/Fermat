(* ========================================================================= *)
(* Operators on the cuspidal spectrum of adelic GL2: a Cauchy-Schwarz        *)
(* bound for right convolution, moduli of central characters of              *)
(* automorphic functions and cuspidal constituents, slab fundamental         *)
(* domains, the adjoint of right translation for the                         *)
(* weighted pairing and right translation of cuspidal members.               *)
(*                                                                           *)
(* No new definitions, overloads, infix or priority changes.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/spectralcarrier.ml";;
needs "FLT/exactfundomain.ml";;
needs "FLT/idelecharnorm.ml";;
needs "FLT/lsxi.ml";;
needs "FLT/spectralcusp.ml";;

(* ------------------------------------------------------------------------- *)
(* The group GL2 of a number field is countable.                             *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_GL2_NUMBER_FIELD =
  prove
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
    MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The slab of adelic GL2 where the idele norm of the determinant lies       *)
(* in [alpha,beta] is measurable for every Haar measure on adelic GL2.       *)
(* ------------------------------------------------------------------------- *)

let DET_NORM_SLAB_HAAR_MEASURABLE =
  prove
   (`!(k:A ring) (alpha:real) (beta:real)
    (h:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space).
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) h
        ==> det_norm_slab k alpha beta IN measure_sets h`,
    REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN REWRITE_TAC[det_norm_slab] THEN
    MP_TAC(ISPECL
     [`\g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)`;
      `general_linear_topology (adele_ring k) (adele_topology (k:A ring))
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `euclideanreal`; `real_interval[alpha:real,beta]`]
     CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET; GSYM REAL_CLOSED_IN;
                 REAL_CLOSED_REAL_INTERVAL; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 IN_REAL_INTERVAL]);;

(* ------------------------------------------------------------------------- *)
(* A complex-valued function is in L2 of a measure space iff it is           *)
(* measurable and the square of its norm is integrable.                      *)
(* ------------------------------------------------------------------------- *)

let IN_MEASURE_LP_2_COMPLEX =
  prove
     (`!(m:A measure_space) (f:A->complex).
          f IN measure_lp m (&2) <=>
          measure_measurable m f /\ measure_real_integrable m (\x. norm(f x)
              pow
            2)`,
      REWRITE_TAC[measure_lp; IN_ELIM_THM; RPOW_POW]);;

(* ------------------------------------------------------------------------- *)
(* A continuous member of the carrier whose image in the carrier vanishes    *)
(* almost everywhere for the weighted measure vanishes on all of adelic      *)
(* GL2.                                                                      *)
(* ------------------------------------------------------------------------- *)

let EQ_ZERO_OF_TO_CARRIER_EQ_ZERO =
  let idnorm1_l = prove
   (`!(k:A ring) (r:real).
          number_field k /\ &0 < r
          ==> ?z. ring_unit (adele_ring k) z /\
                  SND z = ring_1(finite_adele_ring(ring_of_integers k)) /\
                  idele_norm k z = r`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
                   GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `r:real`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING;
                   REAL_RING_CLAUSES; IN_UNIV; REAL_LT_IMP_NZ];
      ASM_MESON_TAC[]]) in
  let borel_o_cont_l = prove
   (`!(top:C topology) (top1:D topology) (m:C measure_space) (h:C->D)
      (f:D->real^N).
       radon_measure top m /\ continuous_map (top,top1) h /\
       borel_measurable_map (top1,euclidean) f
       ==> measure_measurable m (\x. f(h x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `borel_measurable_map (top,euclidean) ((f:D->real^N) o (h:C->D))`
    MP_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `top1:D topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
      ALL_TAC] THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; measure_measurable; o_THM;
                GSYM OPEN_IN] THEN
    STRIP_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_SIMP_TAC[]) in
  let max_rpow_cont_l = prove
   (`!(a:real) (t:real).
          &0 < a
          ==> !y:real^1. (\v:real^1. lift(max a (drop v) rpow t)) continuous
              at y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\v:real^1. lift(max a (drop v) rpow t)) =
                  lift o ((\x:real. x rpow t) o (\x:real. max a x)) o drop`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
    REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN
      REWRITE_TAC[REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_AT_ID];
      MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN BETA_TAC THEN
      ASM_REAL_ARITH_TAC]) in
  let norm_det_meas_l = prove
   (`!(k:A ring)
      (h:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space).
          number_field k /\
          haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k) (adele_topology k)) h
          ==> measure_measurable h
                (lift o (\g. idele_norm k (ring_matrix_det (adele_ring k) g)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology (adele_ring k) (adele_topology (k:A ring))
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `euclideanreal`;
      `h:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
      `\g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)`;
      `lift`] borel_o_cont_l) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure]) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET;
                   CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_LIFT];
      SIMP_TAC[o_DEF]]) in
  let restrict_meas_l = prove
   (`!(m:A measure_space) (s:A->bool) (f:A->real^N) (g:A->real^N).
          s IN measure_sets m /\ measure_measurable m g /\
          (!x. x IN s ==> f x = g x)
          ==> measure_measurable (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:A | x IN s /\ (f:A->real^N) x IN u} =
                  s INTER {x | x IN measure_carrier m /\ (g:A->real^N) x IN u}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[measure_measurable]) THEN ASM_SIMP_TAC[]) in
  let open_pos_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (h:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space) xi
      (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
       number_field k /\ &0 < alpha /\ alpha < beta /\
       haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) h /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       (!a g. a IN {x | ring_unit (adele_ring k) x} /\
              g IN group_carrier(general_linear_group(adele_ring k))
              ==> w(ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k) a) g) = xi a * w g) /\
       continuous_map (general_linear_topology (adele_ring k) (adele_topology
           k),
                       (euclidean:(complex)topology)) w /\
       measure_null h {x | x IN det_norm_slab k alpha beta /\ ~(w x = Cx(&0))}
       ==> !g. g IN group_carrier(general_linear_group(adele_ring k))
               ==> w g = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    ABBREV_TAC `t = ((alpha:real) + beta) / &2` THEN
    SUBGOAL_THEN `&0 < (t:real) /\ alpha < t /\ t < beta` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `d = idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
         (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` THEN
    SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring))
        (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
                  ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) y)`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                   group_carrier(general_linear_group(adele_ring (k:A ring)))`
                       THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (d:real)` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `sqrt((t:real) / d)`]
      idnorm1_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring k) (a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
      ring_unit (adele_ring k) (ring_matrix_det (adele_ring k)
        (ring_matrix_scalar (adele_ring k) a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) /\
      (ring_matrix_scalar (adele_ring k) a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))`
      STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
        (INST_TYPE [`:2`,`:N`] IN_GENERAL_LINEAR_GROUP_SCALAR)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC `y' = ring_matrix_mul (adele_ring (k:A ring))
                       (ring_matrix_scalar (adele_ring k)
                           (a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    SUBGOAL_THEN
     `(y':(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
           group_carrier(general_linear_group(adele_ring (k:A ring)))`
      ASSUME_TAC THENL
     [EXPAND_TAC "y'" THEN
      SUBGOAL_THEN `!b c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) b c =
                       group_mul (general_linear_group(adele_ring k)) b c`
        (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt((t:real) / d) pow 2 * d = t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_DIV_RMUL;
                   REAL_LT_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
         (y':(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) = t`
      ASSUME_TAC THENL
     [EXPAND_TAC "y'" THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL;
                   IDELE_NORM_RING_MATRIX_DET_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit complex_ring ((xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a)`
           ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (unit_group(adele_ring (k:A ring)),
                     unit_group complex_ring) (xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) y' =
           Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "y'" THEN ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_ENTIRE] THEN
      UNDISCH_TAC `ring_unit complex_ring ((xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a)` THEN
      REWRITE_TAC[ring_unit; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[COMPLEX_MUL_LZERO; CX_INJ; REAL_ARITH `~(&0 = (&1:real))`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~measure_null (h:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
        ({x | x IN topspace(general_linear_topology (adele_ring (k:A ring))
                              (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) /\
              (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x IN
           (:complex) DIFF {Cx(&0)}} INTER
         {x | x IN topspace(general_linear_topology (adele_ring k)
                              (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) /\
              idele_norm k (ring_matrix_det (adele_ring k) x) IN
                real_interval(alpha,beta)})`
      MP_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
      EXISTS_TAC `general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
      EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
                    (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THENL
         [EXISTS_TAC `euclidean:(complex)topology` THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[GSYM OPEN_IN] THEN
          SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING];
          EXISTS_TAC `euclideanreal` THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET] THEN
          REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL]];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC
            `y':(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
        ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING;
                        TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_REAL_INTERVAL]];
      REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `{x | x IN det_norm_slab (k:A ring) alpha beta /\
                       ~((w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_REAL_INTERVAL;
                  det_norm_slab] THEN
      MESON_TAC[REAL_LT_IMP_LE]]) in
  let fd_null_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (h:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space).
       number_field k /\
       haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) h /\
       s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure h (det_norm_slab k alpha beta)) s /\
       (!c g. c IN group_carrier(general_linear_group k:(A^2^2)group) /\
              g IN group_carrier(general_linear_group(adele_ring k))
              ==> w(ring_matrix_mul (adele_ring k)
                       (ring_matrix_map (adele_map k) c) g) = w g) /\
       measure_null h {x | x IN s /\ ~(w x = Cx(&0))}
       ==> measure_null h
            {x | x IN det_norm_slab k alpha beta /\ ~(w x = Cx(&0))}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain; measure_ae] THEN
    BETA_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN
                  measure_sets (h:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
           ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    UNDISCH_TAC `measure_null (restrict_measure (h:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
                   (det_norm_slab (k:A ring) alpha beta)) n` THEN
    ASM_SIMP_TAC[MEASURE_NULL_RESTRICT] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `group_carrier(general_linear_group (k:A ring):(A^2^2)group)`
      COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[COUNTABLE_GL2_NUMBER_FIELD] THEN REWRITE_TAC[GSYM
         MEMBER_NOT_EMPTY] THEN
      MESON_TAC[GROUP_ID];
      DISCH_THEN(X_CHOOSE_TAC `f:num->A^2^2`)] THEN
    SUBGOAL_THEN `!i. (f:num->A^2^2) i IN
                      group_carrier(general_linear_group (k:A ring))`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN group_carrier(general_linear_group (k:A ring):(A^2^2)group)
          ==> (ring_matrix_map (adele_map k) c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
              group_carrier(general_linear_group(adele_ring k))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_homomorphism (general_linear_group (k:A ring):(A^2^2)group,
          general_linear_group(adele_ring k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
          (ring_matrix_map (adele_map k))` MP_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `left_invariant_measure (general_linear_group(adele_ring k))
                    (h:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
           MP_TAC THENL
     [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `(n:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) UNION
      UNIONS {{x | x IN group_carrier(general_linear_group(adele_ring k)) /\
                   group_mul (general_linear_group(adele_ring k))
                     (ring_matrix_map (adele_map (k:A ring))
                        ((f:num->A^2^2) i)) x IN
                   {x | x IN s /\ ~((w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))}} |
              i IN (:num)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_UNION THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
      X_GEN_TAC `i:num` THEN BETA_TAC THEN REWRITE_TAC[measure_null] THEN
      USE_THEN "inv" (MP_TAC o SPECL
       [`ring_matrix_map (adele_map (k:A ring)) ((f:num->A^2^2)
           i):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `{x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN s /\
           ~((w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))}`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `s SUBSET det_norm_slab (k:A ring) alpha beta` THEN
        REWRITE_TAC[det_norm_slab; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[GSYM measure_null] THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN STRIP_TAC
           THEN
      ASM_CASES_TAC `(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN n` THEN
           ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
           group_carrier(general_linear_group(adele_ring k))`
        ASSUME_TAC THENL
       [UNDISCH_TAC `(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN det_norm_slab
           (k:A ring) alpha beta` THEN
        SIMP_TAC[det_norm_slab; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?z. z IN IMAGE (ring_matrix_map (adele_map k))
                  (group_carrier(general_linear_group k:(A^2^2)group)) /\
            ring_matrix_mul (adele_ring (k:A ring)) z
                (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN s`
        MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RESTRICT_MEASURE];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `c:A^2^2` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `?i. (c:A^2^2) = (f:num->A^2^2) i` (X_CHOOSE_THEN `i:num`
          SUBST_ALL_TAC)
      THENL
       [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group (k:A
           ring))`
        THEN ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `i:num` THEN
      SUBGOAL_THEN `!a b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. group_mul
           (general_linear_group(adele_ring k)) a b =
                           ring_matrix_mul (adele_ring (k:A ring)) a b`
        (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[]]) in
  prove
   (`!(k:A ring) (alpha:real) (beta:real) s (sg:real) xi phi.
     number_field k /\
     group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
     is_slab_fundamental_domain k alpha beta s /\
     phi IN cont_member_submodule k s xi /\
     measure_ae (weighted_measure k s sg)
       (\x. spectrum_to_carrier k s sg xi phi x = Cx(&0))
     ==> !g. g IN group_carrier(general_linear_group(adele_ring k))
             ==> phi g = Cx(&0)`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
                         `sg:real`; `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
           `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `spectrum_to_carrier (k:A ring) s sg xi
        (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) = w`
      SUBST_ALL_TAC THENL
     [REWRITE_TAC[spectrum_to_carrier] THEN
      FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS) THEN
      SIMP_TAC[cont_member_submodule; IN_ELIM_THM]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[is_slab_fundamental_domain; cont_member_submodule;
                member_submodule; IN_ELIM_THM; automorphic_function;
                weighted_measure] THEN
    ABBREV_TAC `H = @m. haar_measure (general_linear_group(adele_ring (k:A
        ring)))
                      (general_linear_topology (adele_ring k) (adele_topology
                          k))
                      (m:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
           THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A ring)))
                    (general_linear_topology (adele_ring k) (adele_topology k))
                    (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
           ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN
                  measure_sets (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
           ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    SUBGOAL_THEN `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets (restrict_measure
                      (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
           (det_norm_slab (k:A ring) alpha beta))`
        MP_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN s
          ==> alpha <= idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
              x) /\
              idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
      ASSUME_TAC THENL
     [UNDISCH_TAC `s SUBSET det_norm_slab (k:A ring) alpha beta` THEN
      REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
                    {x | x IN s /\ ~((w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))}`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `measure_ae (restrict_measure (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space) s)
                      (\x. (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))` MP_TAC THENL
       [UNDISCH_TAC `measure_ae (density_measure (restrict_measure
           (H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space) s)
           (spectrum_weight (k:A ring) sg))
           (\x. (w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))` THEN
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC MEASURE_AE_DENSITY_POS THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC restrict_meas_l THEN
          EXISTS_TAC
           `(\v:real^1. lift(max alpha (drop v) rpow (--sg))) o
            (lift o (\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
               idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)))` THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN CONJ_TAC
               THENL
             [MATCH_MP_TAC norm_det_meas_l THEN ASM_REWRITE_TAC[];
              MATCH_MP_TAC max_rpow_cont_l THEN ASM_REWRITE_TAC[]];
            X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
            REWRITE_TAC[o_THM; spectrum_weight; LIFT_DROP] THEN
            ASM_SIMP_TAC[REAL_ARITH `(a:real) <= y ==> max a y = y`]];
          ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC
              `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
          DISCH_TAC THEN REWRITE_TAC[spectrum_weight] THEN
          MATCH_MP_TAC RPOW_POS_LT THEN
          ASM_SMT_TAC[REAL_LTE_TRANS]];
        REWRITE_TAC[measure_ae] THEN
        ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; RESTRICT_MEASURE] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
           STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC
            `n:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC open_pos_l THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
        `H:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
                          `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC fd_null_l THEN EXISTS_TAC `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A continuous automorphic function that is nonzero somewhere forces        *)
(* the central character xi to have a modulus.                               *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAS_MODULUS_OF_IS_AUTOMORPHIC_FN_AT_OF_CONTINUOUS =
  let sc_inv_l = prove
   (`!(r:A ring) (c:A). ring_unit r c
       ==> ring_matrix_inv r (ring_matrix_scalar r c:A^N^N) =
           ring_matrix_scalar r (ring_inv r c)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                   `ring_matrix_scalar r (c:A):A^N^N`;
                   `ring_matrix_scalar r (ring_inv r (c:A)):A^N^N`]
           GROUP_RINV_EQ) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; RING_UNIT_INV;
        GENERAL_LINEAR_GROUP;
                 RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER; RING_INV;
                 RING_MUL_LINV; RING_MATRIX_SCALAR_1]) in
  let sc_cont_l = prove
   (`!k:A ring. number_field k
       ==> continuous_map (idele_topology k,(general_linear_topology
           (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology))
                          (ring_matrix_scalar (adele_ring k))`,
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
                 IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN ASM_CASES_TAC `i:num =
         j` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION; CONTINUOUS_MAP_CONST;
                   TOPSPACE_ADELE_TOPOLOGY; RING_0];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. (ring_matrix_scalar (adele_ring k)
                        (ring_inv (adele_ring k) x):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j` THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; sc_inv_l;
                   RING_MATRIX_SCALAR_COMPONENT] THEN
      ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_ADELE_TOPOLOGY; RING_0] THEN
      SUBGOAL_THEN
       `continuous_map (idele_topology k,adele_topology k)
          ((\x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool). x) o
           (\x. group_inv (unit_group(adele_ring (k:A ring))) x))`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `idele_topology (k:A ring)` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_ID];
        REWRITE_TAC[o_DEF; UNIT_GROUP; ETA_AX]]]) in
  prove
   (`!(k:A ring) d xi phi.
 number_field k /\ group_homomorphism (unit_group(adele_ring k),unit_group
     complex_ring) xi /\
 automorphic_function k (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) d {x |
            ring_unit (adele_ring k) x} xi phi /\
 continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),(euclidean:(complex)topology)) phi /\
 (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\ ~(phi g =
     Cx(&0)))
 ==> ?sg:real. has_modulus k xi sg`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `d:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                        `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`] THEN
    REWRITE_TAC[automorphic_function; IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[has_modulus] THEN
    MATCH_MP_TAC HECKE_CHARACTER_NORM_EQ_IDELE_NORM_RPOW THEN
    ASM_REWRITE_TAC[hecke_character] THEN
    SUBGOAL_THEN
     `!z. ring_unit (adele_ring k) z
          ==> (xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z =
              f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z)
                       (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) / f g`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `~((f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g =
           Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o SPECL [`a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
           `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
          THEN
      ASM_SIMP_TAC[RING_UNIT_ADELE_MAP] THEN
      SUBGOAL_THEN
       `ring_matrix_scalar (adele_ring k) (adele_map k
           (y:A)):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 =
        ring_matrix_map (adele_map k) (ring_matrix_scalar k y)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP;
            COMPLEX_DIV_REFL]];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\z. (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k) z)
                   (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) / f g` THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
      REWRITE_TAC[complex_div] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
      SUBGOAL_THEN `topological_group (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`
           ASSUME_TAC THENL
       [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
        MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
        ASM_REWRITE_TAC[topological_ring];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
           `idele_topology (k:A ring)`;
                     `ring_matrix_scalar (adele_ring (k:A
                         ring)):((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                     `(\z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
           (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`]
           CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_SIMP_TAC[sc_cont_l; CONTINUOUS_MAP_CONST;
                   TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `continuous_map (idele_topology k,euclidean)
          ((f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) o
           (\z. ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring (k:A ring)) z)
                     (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
           `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[o_DEF]]]);;

(* ------------------------------------------------------------------------- *)
(* The global points of GL2 have a fundamental domain inside the slab        *)
(* of adelic GL2 where the idele norm of the determinant lies in the         *)
(* closed interval [alpha,beta] (local lemmas: an exact fundamental          *)
(* domain for the discrete subgroup and its trace on the slab).              *)
(* ------------------------------------------------------------------------- *)

let EXISTS_FUNDAMENTAL_DOMAIN_GLOBAL_POINTS_IDELE_NORM_DET_ICC =
  let fd26_l = prove
   (`!(k:A ring) (alpha:real) (beta:real).
       number_field k /\
       (?V. open_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) V /\
            V INTER IMAGE (ring_matrix_map (adele_map k))
                      (group_carrier(general_linear_group k:(A^2^2)group)) =
            {group_id (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)})
       ==> ?s. s SUBSET det_norm_slab k alpha beta /\
               fundamental_domain
                (IMAGE (ring_matrix_map (adele_map k))
                       (group_carrier(general_linear_group k:(A^2^2)group)))
                (\a g. ring_matrix_mul (adele_ring k) a g)
                (restrict_measure (@m. haar_measure
                    (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
                                  (det_norm_slab k alpha beta)) s`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `V:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
           STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `hh = IMAGE (ring_matrix_map (adele_map (k:A ring)))
                      (group_carrier(general_linear_group k:(A^2^2)group))` THEN
    ABBREV_TAC `mu = @m:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m` THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
           (mu:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
    ASSUME_TAC THENL
     [EXPAND_TAC "mu" THEN CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `det_norm_slab k alpha beta IN measure_sets (mu:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[DET_NORM_SLAB_HAAR_MEASURABLE]; ALL_TAC]
        THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hh:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           subgroup_of (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [EXPAND_TAC "hh" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `general_linear_group k:(A^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
          CARRIER_SUBGROUP_OF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2). z IN
           (hh:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) /\ x IN
           det_norm_slab k alpha beta
            ==> ring_matrix_mul (adele_ring (k:A ring)) z x IN
                det_norm_slab k alpha beta`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN EXPAND_TAC "hh" THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
        [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
             GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `q:A^2^2` o CONJUNCT1 o
                 REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
                     (ring_matrix_map (adele_map k) (q:A^2^2)) x IN
                    group_carrier (general_linear_group(adele_ring (k:A
                        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
       [MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `ring_matrix_map (adele_map k) (q:A^2^2)`;
                       `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
        ALL_TAC] THEN
      SUBGOAL_THEN `idele_norm k (ring_matrix_det (adele_ring k)
                     (ring_matrix_map (adele_map k) (q:A^2^2))) = &1`
      ASSUME_TAC THENL [ASM_SIMP_TAC[IDELE_NORM_DET_GLOBAL_POINTS]; ALL_TAC]
          THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL; REAL_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
           `hh:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
           EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
        MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
        ASM_REWRITE_TAC[topological_ring];
        MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
        ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SECOND_COUNTABLE_ADELE_TOPOLOGY];
        EXISTS_TAC `V:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
           ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
           (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `U:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
        (X_CHOOSE_THEN `W:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))))
      (LABEL_TAC "uniq"))) THEN
    SUBGOAL_THEN `(D:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets mu` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (can (find_term (fun t ->
        is_const t && fst(dest_const t) = "borel_in")) o concl)) THEN
      EXPAND_TAC "D" THEN MATCH_MP_TAC BOREL_IN_UNIONS THEN
      REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN GEN_TAC THEN
      MATCH_MP_TAC BOREL_IN_DIFF THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    EXISTS_TAC `(D:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) INTER
           det_norm_slab k alpha beta` THEN
    REWRITE_TAC[INTER_SUBSET] THEN
    SUBGOAL_THEN `(\a g. ring_matrix_mul (adele_ring k) a g) = group_mul
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX]; ALL_TAC] THEN
    ASM_SIMP_TAC[fundamental_domain; RESTRICT_MEASURE; IN_ELIM_THM;
                 INTER_SUBSET; MEASURE_SETS_INTER] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
      SUBGOAL_THEN `(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
       [UNDISCH_TAC `(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN det_norm_slab
           k alpha beta` THEN
        REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "uniq" (MP_TAC o SPEC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC
           o CONJUNCT1) THEN
      EXISTS_TAC `z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           ASM_REWRITE_TAC[IN_INTER] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
           THEN
    MATCH_MP_TAC(MESON[MEASURE_NULL_EMPTY]
     `s = {} ==> measure_null (mm:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
           s`) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
           STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `(hh:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           subgroup_of (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ b IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
                  z IN group_carrier (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ w IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[det_norm_slab; IN_ELIM_THM]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_mul
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_inv
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) w) z) a = b`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
      SUBGOAL_THEN `group_mul (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) z a =
           group_mul (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) w b`
           SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    USE_THEN "uniq" (MP_TAC o SPEC `a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_id (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `group_mul (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_inv
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) w) z`] o
           CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV; GROUP_MUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM `group_mul (general_linear_group(adele_ring
        (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) w`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID;
                 GROUP_MUL_RID] THEN
    ASM_MESON_TAC[]) in
  let disc26_l = prove
   (`!(k:A ring).
       number_field k
       ==> ?V. open_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) V /\
               V INTER IMAGE (ring_matrix_map (adele_map k))
                      (group_carrier(general_linear_group k:(A^2^2)group)) =
               {group_id (general_linear_group(adele_ring (k:A
                   ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)}`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ABBREV_TAC `imk = IMAGE (adele_map (k:A ring)) (ring_carrier k)` THEN
    SUBGOAL_THEN
     `!x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool). x IN imk
               ==> ?u. open_in (adele_topology (k:A ring)) u /\
                       u INTER imk = {x}`
    (LABEL_TAC "disc") THENL
     [MP_TAC(SPEC `k:A ring` ADELE_MAP_CLOSED_DISCRETE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`adele_topology (k:A ring)`; `imk:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
                     `{x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)}`]
           OPEN_IN_SUBTOPOLOGY) THEN
      ASM_REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SING_SUBSET] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_1(adele_ring k) IN (imk:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) /\
      ring_0(adele_ring (k:A ring)) IN imk`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "imk" THEN REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_1; RING_0];
      ALL_TAC] THEN
    USE_THEN "disc" (MP_TAC o C MP
      (ASSUME `ring_0(adele_ring (k:A ring)) IN (imk:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`) o
      SPEC `ring_0(adele_ring (k:A ring)):((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    USE_THEN "disc" (MP_TAC o C MP
      (ASSUME `ring_1(adele_ring (k:A ring)) IN (imk:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`) o
      SPEC `ring_1(adele_ring (k:A ring)):((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o MATCH_MP (SET_RULE
       `!u s a:B. u INTER s = {a} ==> a IN u /\ !x. x IN u /\ x IN s ==> x =
           a`))))
    THEN STRIP_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o MATCH_MP (SMT[]
       `!u s a:B. u INTER s = {a} ==> a IN u /\ !x. x IN u /\ x IN s ==> x =
           a`))))
    THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j u. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2 /\
              open_in (adele_topology (k:A ring)) u
              ==> open_in (general_linear_topology (adele_ring (k:A ring))
                  (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
           {g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | g IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$i$j
           IN u}`
    (LABEL_TAC "ent") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
                     `i:num`; `j:num`]
        (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) o
        CONJUNCT1) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `{g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | g IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$1$1
           IN u1 /\ g$2$2 IN u1 /\
                 g$1$2 IN u0 /\ g$2$1 IN u0}` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `{g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | g IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$1$1
           IN u1 /\ g$2$2 IN u1 /\
                   g$1$2 IN u0 /\ g$2$1 IN u0} =
        ({g | g IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$1$1
           IN u1} INTER
         {g | g IN group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$2$2
           IN u1}) INTER
        ({g | g IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$1$2
           IN u0} INTER
         {g | g IN group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ g$2$1
           IN u0})`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC) THEN
      USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; IN_SING; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `h:A^2^2`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      SUBGOAL_THEN `!i j. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
                          ==> (h:A^2^2)$i$j IN ring_carrier k`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(h:A^2^2) IN group_carrier(general_linear_group (k:A ring))` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                    DIMINDEX_2] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!i j. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
                          ==> adele_map k ((h:A^2^2)$i$j) IN
                              (imk:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "imk" THEN REWRITE_TAC[IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      STRIP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MATRIX_MAP_COMPONENT;
               RING_MATRIX_1_COMPONENT; ARITH] THEN
      ASM_SMT_TAC[ARITH_RULE `1 <= (1:num) /\ 1 <= (2:num) /\ (2:num) <= 2`];
      REWRITE_TAC[SING_SUBSET; IN_INTER; IN_ELIM_THM; GROUP_ID] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
        SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `group_id(general_linear_group (k:A ring)):A^2^2` THEN
        REWRITE_TAC[GROUP_ID] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
        ASM_MESON_TAC[RING_MATRIX_MAP_1]]]) in
  prove
   (`!(k:A ring) (alpha:real) (beta:real).
 number_field k
 ==> ?s. s SUBSET det_norm_slab k alpha beta /\
 fundamental_domain
   (IMAGE (ring_matrix_map (adele_map k))
          (group_carrier(general_linear_group k:(A^2^2)group)))
   (\a g. ring_matrix_mul (adele_ring k) a g)
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) s`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC fd26_l THEN
    ASM_SMT_TAC[disc26_l]);;

(* ------------------------------------------------------------------------- *)
(* Slab fundamental domains exist.                                           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN =
  prove
   (`!(k:A ring). number_field k
 ==> ?(alpha:real) (beta:real) s. is_slab_fundamental_domain k alpha beta s`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `&1:real`; `&2:real`]
      EXISTS_FUNDAMENTAL_DOMAIN_GLOBAL_POINTS_IDELE_NORM_DET_ICC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`) THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `&2:real`; `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[is_slab_fundamental_domain] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For an L-S xi function, right translation by y in adelic GL2 is           *)
(* adjoint, for the weighted pairing on a slab fundamental domain, to        *)
(* right translation by the inverse of y (local lemmas: the fundamental      *)
(* domain translates, the change of variables on the slab, L2 and            *)
(* measurability facts for the weighted measure).                            *)
(* The local lemma fdr39_l repeats ACM_FD_REAL of                            *)
(* adelicpoisson.ml.                                                         *)
(* ------------------------------------------------------------------------- *)

let RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION =
  let l202_gdm_measurable_norm_pow2 = prove
     (`!(m:A measure_space) (f:A->real^N).
            measure_measurable m f
            ==> measure_measurable m (lift o (\x. norm(f x) pow 2))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `lift o (\x:A. norm((f:A->real^N) x) pow 2) =
        (\y:real^N. lift(norm y pow 2)) o (f:A->real^N)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
        THEN
      X_GEN_TAC `y:real^N` THEN MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
        REWRITE_TAC[CONTINUOUS_AT_ID]) in
  let fdr39_l = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real).
         group_action H (measure_carrier m) act /\
         COUNTABLE(group_carrier H) /\
         (!z. z IN group_carrier H
              ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
         fundamental_domain (group_carrier H) act m s /\
         fundamental_domain (group_carrier H) act m t /\
         measure_measurable m (lift o f) /\
         (!z x. z IN group_carrier H /\ x IN measure_carrier m
                ==> f(act z x) = f x)
         ==> (measure_real_integrable (restrict_measure m s) f <=>
              measure_real_integrable (restrict_measure m t) f) /\
             measure_real_integral (restrict_measure m s) f =
             measure_real_integral (restrict_measure m t) f`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
     `s:A->bool`; `t:A->bool`; `\x:A. max (--(f:A->real) x) (&0)`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
   MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
     `s:A->bool`; `t:A->bool`; `\x:A. max ((f:A->real) x) (&0)`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
   ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                MEASURE_MEASURABLE_REAL_CONST; ETA_AX;
                REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
   DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
   DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
   SUBGOAL_THEN
    `!e. e IN measure_sets m
         ==> ((measure_real_integrable (restrict_measure m e) (f:A->real) <=>
               measure_real_integrable (restrict_measure m e)
                 (\x. max (f x) (&0)) /\
               measure_real_integrable (restrict_measure m e)
                 (\x. max (--f x) (&0))) /\
              (measure_real_integrable (restrict_measure m e) f
               ==> measure_real_integral (restrict_measure m e) f =
                   measure_real_integral (restrict_measure m e)
                     (\x. max (f x) (&0)) -
                   measure_real_integral (restrict_measure m e)
                     (\x. max (--f x) (&0))))`
   ASSUME_TAC THENL
    [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
     SUBGOAL_THEN
       `measure_measurable (restrict_measure m e) (lift o (f:A->real))`
     ASSUME_TAC THENL
      [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                    MEASURE_MEASURABLE_REAL_CASES_ZERO];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`]
       MEASURE_REAL_INTEGRAL_POSNEG) THEN
     MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`;
       `\x:A. max ((f:A->real) x) (&0)`; `\x:A. max (--(f:A->real) x) (&0)`]
       MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
     ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`;
       REAL_ARITH `x:real = max x (&0) - max (--x) (&0)`] THEN
     SMT_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN
     `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN measure_sets m`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
   SUBGOAL_THEN
    `measure_real_integrable (restrict_measure m s) (f:A->real) <=>
     measure_real_integrable (restrict_measure m t) f`
   ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC
     `measure_real_integrable (restrict_measure m t) (f:A->real)` THENL
    [ASM_SMT_TAC[]; ASM_REWRITE_TAC[measure_real_integral]]) in
  let fdc39_l = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->complex).
         group_action H (measure_carrier m) act /\
         COUNTABLE(group_carrier H) /\
         (!z. z IN group_carrier H
              ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
         fundamental_domain (group_carrier H) act m s /\
         fundamental_domain (group_carrier H) act m t /\
         measure_measurable m f /\
         (!z x. z IN group_carrier H /\ x IN measure_carrier m
                ==> f(act z x) = f x)
         ==> (measure_integrable (restrict_measure m s) f <=>
              measure_integrable (restrict_measure m t) f) /\
             measure_integral (restrict_measure m s) f =
             measure_integral (restrict_measure m t) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> measure_measurable m (lift o (\x. (f:A->complex) x$i))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      UNDISCH_TAC `measure_measurable m (f:A->complex)` THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1; DIMINDEX_2;
                  o_THM] THEN
      DISCH_TAC THEN X_GEN_TAC `j:num` THEN X_GEN_TAC `r:real` THEN
      STRIP_TAC THEN SUBGOAL_THEN `j = 1` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[LIFT_COMPONENT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> (measure_real_integrable (restrict_measure m s)
                 (\x. (f:A->complex) x$i) <=>
               measure_real_integrable (restrict_measure m t) (\x. f x$i)) /\
              measure_real_integral (restrict_measure m s) (\x. f x$i) =
              measure_real_integral (restrict_measure m t) (\x. f x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC fdr39_l THEN
      MAP_EVERY EXISTS_TAC [`H:B group`; `act:B->A->A`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (restrict_measure m s) (f:A->complex) <=>
      measure_integrable (restrict_measure m t) f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    ASM_SMT_TAC[]) in
  let cn39_l = prove
   (`!(k:A ring) (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ y IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> ?c. ring_unit (adele_ring k) c /\
               idele_norm k c pow 2 =
               idele_norm k (ring_matrix_det (adele_ring k) y)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `s:real->((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC o
      MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
    SUBGOAL_THEN `!r. &0 < r ==> ring_unit (adele_ring k)
        ((s:real->((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) r)`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
          THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING;
                   REAL_RING_CLAUSES; IN_UNIV; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < idele_norm k (ring_matrix_det (adele_ring k)
        (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(s:real->((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (sqrt(idele_norm k (ring_matrix_det (adele_ring k)
          (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))))` THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]) in
  let rtr39_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->real).
       right_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G x a IN s <=> x IN t))
       ==> (measure_real_integrable (restrict_measure m t)
              (\x. f(group_mul G x a)) <=>
            measure_real_integrable (restrict_measure m s) f) /\
           measure_real_integral (restrict_measure m t)
              (\x. f(group_mul G x a)) =
           measure_real_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x:A. if x IN s then (f:A->real) x else &0`]
      RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. if group_mul G x a IN s then (f:A->real)(group_mul G x a)
             else &0`;
      `\x:A. if x IN t then (f:A->real)(group_mul G x a) else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [right_invariant_measure]) THEN
      ASM_SIMP_TAC[];
      SMT_TAC[]]) in
  let rtc39_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->complex).
       right_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G x a IN s <=> x IN t))
       ==> (measure_integrable (restrict_measure m t)
              (\x. f(group_mul G x a)) <=>
            measure_integrable (restrict_measure m s) f) /\
           measure_integral (restrict_measure m t)
              (\x. f(group_mul G x a)) =
           measure_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> (measure_real_integrable (restrict_measure m t)
                 (\x. (f:A->complex)(group_mul G x a)$i) <=>
               measure_real_integrable (restrict_measure m s) (\x. f x$i)) /\
              measure_real_integral (restrict_measure m t)
                 (\x. f(group_mul G x a)$i) =
              measure_real_integral (restrict_measure m s) (\x. f x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `s:A->bool`;
                     `t:A->bool`; `\x:A. (f:A->complex) x$i`] rtr39_l) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (restrict_measure m t)
        (\x. (f:A->complex)(group_mul G x a)) <=>
      measure_integrable (restrict_measure m s) f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    ASM_SMT_TAC[]) in
  let ltr39_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->real).
       left_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
       ==> (measure_real_integrable (restrict_measure m t)
              (\x. f(group_mul G a x)) <=>
            measure_real_integrable (restrict_measure m s) f) /\
           measure_real_integral (restrict_measure m t)
              (\x. f(group_mul G a x)) =
           measure_real_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x:A. if x IN s then (f:A->real) x else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. if group_mul G a x IN s then (f:A->real)(group_mul G a x)
             else &0`;
      `\x:A. if x IN t then (f:A->real)(group_mul G a x) else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      ASM_SIMP_TAC[];
      SMT_TAC[]]) in
  let ltc39_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->complex).
       left_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
       ==> (measure_integrable (restrict_measure m t)
              (\x. f(group_mul G a x)) <=>
            measure_integrable (restrict_measure m s) f) /\
           measure_integral (restrict_measure m t)
              (\x. f(group_mul G a x)) =
           measure_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> (measure_real_integrable (restrict_measure m t)
                 (\x. (f:A->complex)(group_mul G a x)$i) <=>
               measure_real_integrable (restrict_measure m s) (\x. f x$i)) /\
              measure_real_integral (restrict_measure m t)
                 (\x. f(group_mul G a x)$i) =
              measure_real_integral (restrict_measure m s) (\x. f x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `s:A->bool`;
                     `t:A->bool`; `\x:A. (f:A->complex) x$i`] ltr39_l) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (restrict_measure m t)
        (\x. (f:A->complex)(group_mul G a x)) <=>
      measure_integrable (restrict_measure m s) f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    ASM_SMT_TAC[]) in
  let fdt39_l = prove
   (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (n:A measure_space)
      (p:A->A) (s:A->bool).
       fundamental_domain h act m s /\
       (!x. x IN measure_carrier n ==> p x IN measure_carrier m) /\
       pushforward_measure p (measure_carrier m) n = m /\
       (!z x. z IN h /\ x IN measure_carrier n
              ==> act z x IN measure_carrier n /\ p(act z x) = act z (p x))
       ==> fundamental_domain h act n {x | x IN measure_carrier n /\ p x IN s}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                   `n:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `fundamental_domain (h:B->bool) (act:B->A->A) m s` THEN
    REWRITE_TAC[fundamental_domain] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                     `n:A measure_space`;
                     `\x:A. ?z:B. z IN h /\ (act:B->A->A) z x IN s`]
        MEASURE_AE_PUSHFORWARD) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[measure_ae; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `{x:A | x IN measure_carrier n /\
                         p x IN IMAGE ((act:B->A->A) z) s INTER
                                IMAGE (act w) s}` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`z:B`; `w:B`]) THEN
        ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[]]]) in
  let pfr39_l = prove
   (`!(m:A measure_space) (n:B measure_space) (p:A->B) (s:B->bool).
       (!x. x IN measure_carrier m ==> p x IN measure_carrier n) /\
       pushforward_measure p (measure_carrier n) m = n /\
       s IN measure_sets n
       ==> pushforward_measure p s
             (restrict_measure m {x | x IN measure_carrier m /\ p x IN s}) =
           restrict_measure n s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `measure_carrier(n:B measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s SUBSET measure_carrier(n:B measure_space) /\
      {x | x IN measure_carrier m /\ (p:A->B) x IN s} IN measure_sets m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->bool) IN measure_sets n` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
       `{x | x IN measure_carrier m /\ (p:A->B) x IN s}`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `s:B->bool`;
       `restrict_measure m {x | x IN measure_carrier m /\ (p:A->B) x IN s}`]
       PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SIMP_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`n:B measure_space`; `s:B->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[EXTENSION] THEN
    CONJ_TAC THENL
     [ALL_TAC; CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM]]] THEN
    X_GEN_TAC `t:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(t:B->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    (SUBGOAL_THEN
     `t SUBSET measure_carrier(n:B measure_space) /\
      {x | (x IN measure_carrier m /\ (p:A->B) x IN s) /\ p x IN t} =
      {x | x IN measure_carrier m /\ p x IN t} /\
      {x | x IN measure_carrier m /\ (p:A->B) x IN t} SUBSET
      {x | x IN measure_carrier m /\ p x IN s}`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]])) in
  let pre39_l = prove
   (`!(m:A measure_space) (n:B measure_space) (p:A->B) (s:B->bool).
       (!x. x IN measure_carrier m ==> p x IN measure_carrier n) /\
       pushforward_measure p (measure_carrier n) m = n /\
       s IN measure_sets n
       ==> {x | x IN measure_carrier m /\ p x IN s} IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `measure_carrier(n:B measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(s:B->bool) IN measure_sets n` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]) in
  let fdp39_l = prove
   (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (p:A->A) S s T.
       fundamental_domain h act (restrict_measure m S) s /\
       S IN measure_sets m /\
       (!x. x IN measure_carrier m ==> p x IN measure_carrier m) /\
       pushforward_measure p (measure_carrier m) m = m /\
       T = {x | x IN measure_carrier m /\ p x IN S} /\
       (!z x. z IN h /\ x IN T ==> act z x IN T /\ p(act z x) = act z (p x))
       ==> T IN measure_sets m /\
           fundamental_domain h act (restrict_measure m T)
             {x | x IN T /\ p x IN s}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (p:A->A) x IN S} IN measure_sets m`
    ASSUME_TAC THENL
     [MATCH_MP_TAC (ISPECL [`m:A measure_space`; `m:A measure_space`] pre39_l)
      THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`h:B->bool`; `act:B->A->A`; `restrict_measure m (S:A->bool)`;
       `restrict_measure m {x | x IN measure_carrier m /\ (p:A->A) x IN S}`;
       `p:A->A`; `s:A->bool`] fdt39_l) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`] pfr39_l) THEN
    ASM_REWRITE_TAC[]) in
  let mres39_l = prove
   (`!(m:A measure_space) (e:A->bool) (f:A->real^N).
       e IN measure_sets m /\ measure_measurable m f
       ==> measure_measurable (restrict_measure m e) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    UNDISCH_TAC `measure_measurable (m:A measure_space) (f:A->real^N)` THEN
    ASM_REWRITE_TAC[measure_measurable; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN e /\ (f:A->real^N) x IN u} =
      e INTER {x | x IN measure_carrier m /\ f x IN u}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET]]) in
  let rr39_l = prove
   (`!(m:A measure_space) (s:A->bool) (t:A->bool).
       s IN measure_sets m /\ t IN measure_sets m /\ s SUBSET t
       ==> restrict_measure (restrict_measure m t) s = restrict_measure m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets(restrict_measure m t)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[EXTENSION] THEN
    CONJ_TAC THENL
     [ALL_TAC; CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM]]] THEN
    X_GEN_TAC `u:A->bool` THEN ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(u:A->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET t` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[SUBSET_TRANS]) in
  let tra39_l = prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (S:A->bool) (s:A->bool)
      (y:A) (c:A) (f:A->complex).
       left_invariant_measure G m /\ right_invariant_measure G m /\
       gam subgroup_of G /\ COUNTABLE gam /\ S IN measure_sets m /\
       (!z x. z IN gam /\ x IN S ==> group_mul G z x IN S) /\
       fundamental_domain gam (group_mul G) (restrict_measure m S) s /\
       y IN group_carrier G /\ c IN group_carrier G /\
       (!x. x IN group_carrier G ==> group_mul G c x = group_mul G x c) /\
       (!x. x IN group_carrier G
            ==> (group_mul G x (group_inv G y) IN S <=>
                 group_mul G (group_inv G c) x IN S)) /\
       measure_measurable m f /\
       (!z x. z IN gam /\ x IN group_carrier G ==> f(group_mul G z x) = f x)
       ==> (measure_integrable (restrict_measure m s)
              (\x. f(group_mul G x y)) <=>
            measure_integrable (restrict_measure m s)
              (\x. f(group_mul G c x))) /\
           measure_integral (restrict_measure m s) (\x. f(group_mul G x y)) =
           measure_integral (restrict_measure m s) (\x. f(group_mul G c x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier m = group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN group_carrier G
          ==> pushforward_measure (\x. group_mul G x a) (group_carrier G) m =
              m /\
              pushforward_measure (group_mul G a) (group_carrier G) m =
              (m:A measure_space)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[left_invariant_measure; right_invariant_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `gam SUBSET group_carrier(G:A group) /\
      (!z. z IN gam ==> group_inv G z IN gam)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN `s IN measure_sets m /\ (s:A->bool) SUBSET S`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                      (restrict_measure m S) (s:A->bool)`) THEN
      REWRITE_TAC[fundamental_domain] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> group_mul G (group_inv G c) x =
              group_mul G x (group_inv G (c:A))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_INV THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `Sy = {x | x IN group_carrier G /\
                group_mul G x (group_inv G (y:A)) IN S}` THEN
    SUBGOAL_THEN
     `(!z. z IN gam ==> (z:A) IN group_carrier G) /\
      (!x. x IN Sy ==> (x:A) IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!z x. z IN gam /\ x IN Sy ==> group_mul G z x IN (Sy:A->bool)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `(x:A) IN Sy` THEN EXPAND_TAC "Sy" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G z x) (group_inv G y) =
        group_mul G z (group_mul G x (group_inv G (y:A)))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
        ASM_SIMP_TAC[GROUP_INV];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN gam /\ x IN group_carrier G
            ==> group_mul G (group_inv G c) (group_mul G z x) =
                group_mul G z (group_mul G (group_inv G c) (x:A))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; ASSUME `(z:A) IN group_carrier G`;
               ASSUME `(x:A) IN group_carrier G`;
               ASSUME `(c:A) IN group_carrier G`] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN gam /\ x IN Sy
            ==> group_mul G (group_mul G z x) (group_inv G y) =
                group_mul G z (group_mul G x (group_inv G (y:A)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`gam:A->bool`; `group_mul(G:A group)`; `m:A measure_space`;
       `\x. group_mul G x (group_inv G (y:A))`; `S:A->bool`; `s:A->bool`;
       `Sy:A->bool`] fdp39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN NO_TAC;
             X_GEN_TAC `z:A` THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
             CONJ_TAC THEN ASM_MESON_TAC[];
             EXPAND_TAC "Sy" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
             ASM_MESON_TAC[]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`gam:A->bool`; `group_mul(G:A group)`; `m:A measure_space`;
       `group_mul G (group_inv G (c:A))`; `S:A->bool`; `s:A->bool`;
       `Sy:A->bool`] fdp39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN NO_TAC;
             X_GEN_TAC `z:A` THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
             CONJ_TAC THEN ASM_MESON_TAC[];
             EXPAND_TAC "Sy" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
             ASM_SMT_TAC[]];
      STRIP_TAC] THEN
    RULE_ASSUM_TAC BETA_RULE THEN
    SUBGOAL_THEN
     `group_action (subgroup_generated G gam) (Sy:A->bool) (group_mul G)`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_action] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN gam
          ==> pushforward_measure (group_mul G z) Sy (restrict_measure m Sy) =
              restrict_measure m (Sy:A->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                     `group_mul G (z:A)`; `Sy:A->bool`] pfr39_l) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN Sy /\ group_mul G x (group_inv G y) IN s} IN measure_sets m /\
      {x | x IN Sy /\ group_mul G x (group_inv G y) IN s} SUBSET (Sy:A->bool) /\
      {x | x IN Sy /\ group_mul G (group_inv G c) x IN s} IN measure_sets m /\
      {x | x IN Sy /\ group_mul G (group_inv G c) x IN (s:A->bool)} SUBSET Sy`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `fundamental_domain gam (group_mul G) (restrict_measure m
         Sy)
        {x | x IN Sy /\ group_mul G x (group_inv G (y:A)) IN s}`) THEN
      MP_TAC(ASSUME `fundamental_domain gam (group_mul G) (restrict_measure m
          Sy)
        {x | x IN Sy /\ group_mul G (group_inv G (c:A)) x IN s}`) THEN
      REWRITE_TAC[fundamental_domain] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (gam:A->bool)`; `group_mul(G:A group)`;
       `restrict_measure m (Sy:A->bool)`;
       `{x | x IN Sy /\ group_mul G x (group_inv G (y:A)) IN s}`;
       `{x | x IN Sy /\ group_mul G (group_inv G (c:A)) x IN s}`;
       `f:A->complex`] fdc39_l) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICT_MEASURE;
                 mres39_l; rr39_l] THEN
    (ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] ORELSE
     ALL_TAC) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `y:A`;
       `{x | x IN Sy /\ group_mul G x (group_inv G (y:A)) IN s}`; `s:A->bool`;
       `f:A->complex`] rtc39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXPAND_TAC "Sy" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
               GROUP_INV; ASSUME `(x:A) IN group_carrier G`;
               ASSUME `(y:A) IN group_carrier G`] THEN
      ASM SET_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A`;
       `{x | x IN Sy /\ group_mul G (group_inv G (c:A)) x IN s}`; `s:A->bool`;
       `f:A->complex`] ltc39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXPAND_TAC "Sy" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `group_mul G (group_inv G c) (group_mul G c x) = (x:A)`
      ASSUME_TAC THENL
       [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV;
                 ASSUME `(x:A) IN group_carrier G`;
                 ASSUME `(c:A) IN group_carrier G`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G c x) (group_inv G y) IN S <=> (x:A) IN S`
      SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN ASM SET_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[]) in
  let trr39_l = prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (S:A->bool) (s:A->bool)
      (y:A) (c:A) (f:A->real).
       left_invariant_measure G m /\ right_invariant_measure G m /\
       gam subgroup_of G /\ COUNTABLE gam /\ S IN measure_sets m /\
       (!z x. z IN gam /\ x IN S ==> group_mul G z x IN S) /\
       fundamental_domain gam (group_mul G) (restrict_measure m S) s /\
       y IN group_carrier G /\ c IN group_carrier G /\
       (!x. x IN group_carrier G ==> group_mul G c x = group_mul G x c) /\
       (!x. x IN group_carrier G
            ==> (group_mul G x (group_inv G y) IN S <=>
                 group_mul G (group_inv G c) x IN S)) /\
       measure_measurable m (lift o f) /\
       (!z x. z IN gam /\ x IN group_carrier G ==> f(group_mul G z x) = f x)
       ==> (measure_real_integrable (restrict_measure m s)
              (\x. f(group_mul G x y)) <=>
            measure_real_integrable (restrict_measure m s)
              (\x. f(group_mul G c x))) /\
           measure_real_integral (restrict_measure m s) (\x. f(group_mul G x
               y)) =
           measure_real_integral (restrict_measure m s) (\x. f(group_mul G c
               x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier m = group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN group_carrier G
          ==> pushforward_measure (\x. group_mul G x a) (group_carrier G) m =
              m /\
              pushforward_measure (group_mul G a) (group_carrier G) m =
              (m:A measure_space)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[left_invariant_measure; right_invariant_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `gam SUBSET group_carrier(G:A group) /\
      (!z. z IN gam ==> group_inv G z IN gam)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN `s IN measure_sets m /\ (s:A->bool) SUBSET S`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                      (restrict_measure m S) (s:A->bool)`) THEN
      REWRITE_TAC[fundamental_domain] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> group_mul G (group_inv G c) x =
              group_mul G x (group_inv G (c:A))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_INV THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `Sy = {x | x IN group_carrier G /\
                group_mul G x (group_inv G (y:A)) IN S}` THEN
    SUBGOAL_THEN
     `(!z. z IN gam ==> (z:A) IN group_carrier G) /\
      (!x. x IN Sy ==> (x:A) IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!z x. z IN gam /\ x IN Sy ==> group_mul G z x IN (Sy:A->bool)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `(x:A) IN Sy` THEN EXPAND_TAC "Sy" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G z x) (group_inv G y) =
        group_mul G z (group_mul G x (group_inv G (y:A)))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
        ASM_SIMP_TAC[GROUP_INV];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN gam /\ x IN group_carrier G
            ==> group_mul G (group_inv G c) (group_mul G z x) =
                group_mul G z (group_mul G (group_inv G c) (x:A))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; ASSUME `(z:A) IN group_carrier G`;
               ASSUME `(x:A) IN group_carrier G`;
               ASSUME `(c:A) IN group_carrier G`] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN gam /\ x IN Sy
            ==> group_mul G (group_mul G z x) (group_inv G y) =
                group_mul G z (group_mul G x (group_inv G (y:A)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`gam:A->bool`; `group_mul(G:A group)`; `m:A measure_space`;
       `\x. group_mul G x (group_inv G (y:A))`; `S:A->bool`; `s:A->bool`;
       `Sy:A->bool`] fdp39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN NO_TAC;
             X_GEN_TAC `z:A` THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
             CONJ_TAC THEN ASM_MESON_TAC[];
             EXPAND_TAC "Sy" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
             ASM_MESON_TAC[]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`gam:A->bool`; `group_mul(G:A group)`; `m:A measure_space`;
       `group_mul G (group_inv G (c:A))`; `S:A->bool`; `s:A->bool`;
       `Sy:A->bool`] fdp39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN NO_TAC;
             X_GEN_TAC `z:A` THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
             CONJ_TAC THEN ASM_MESON_TAC[];
             EXPAND_TAC "Sy" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
             ASM_SMT_TAC[]];
      STRIP_TAC] THEN
    RULE_ASSUM_TAC BETA_RULE THEN
    SUBGOAL_THEN
     `group_action (subgroup_generated G gam) (Sy:A->bool) (group_mul G)`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_action] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN gam
          ==> pushforward_measure (group_mul G z) Sy (restrict_measure m Sy) =
              restrict_measure m (Sy:A->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                     `group_mul G (z:A)`; `Sy:A->bool`] pfr39_l) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN Sy /\ group_mul G x (group_inv G y) IN s} IN measure_sets m /\
      {x | x IN Sy /\ group_mul G x (group_inv G y) IN s} SUBSET (Sy:A->bool) /\
      {x | x IN Sy /\ group_mul G (group_inv G c) x IN s} IN measure_sets m /\
      {x | x IN Sy /\ group_mul G (group_inv G c) x IN (s:A->bool)} SUBSET Sy`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `fundamental_domain gam (group_mul G) (restrict_measure m
         Sy)
        {x | x IN Sy /\ group_mul G x (group_inv G (y:A)) IN s}`) THEN
      MP_TAC(ASSUME `fundamental_domain gam (group_mul G) (restrict_measure m
          Sy)
        {x | x IN Sy /\ group_mul G (group_inv G (c:A)) x IN s}`) THEN
      REWRITE_TAC[fundamental_domain] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (gam:A->bool)`; `group_mul(G:A group)`;
       `restrict_measure m (Sy:A->bool)`;
       `{x | x IN Sy /\ group_mul G x (group_inv G (y:A)) IN s}`;
       `{x | x IN Sy /\ group_mul G (group_inv G (c:A)) x IN s}`;
       `f:A->real`] fdr39_l) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICT_MEASURE;
                 mres39_l; rr39_l] THEN
    (ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] ORELSE
     ALL_TAC) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `y:A`;
       `{x | x IN Sy /\ group_mul G x (group_inv G (y:A)) IN s}`; `s:A->bool`;
       `f:A->real`] rtr39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXPAND_TAC "Sy" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
               GROUP_INV; ASSUME `(x:A) IN group_carrier G`;
               ASSUME `(y:A) IN group_carrier G`] THEN
      ASM SET_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A`;
       `{x | x IN Sy /\ group_mul G (group_inv G (c:A)) x IN s}`; `s:A->bool`;
       `f:A->real`] ltr39_l) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXPAND_TAC "Sy" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `group_mul G (group_inv G c) (group_mul G c x) = (x:A)`
      ASSUME_TAC THENL
       [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV;
                 ASSUME `(x:A) IN group_carrier G`;
                 ASSUME `(c:A) IN group_carrier G`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G c x) (group_inv G y) IN S <=> (x:A) IN S`
      SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN ASM SET_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[]) in
  let nd39_l = prove
   (`!(k:A ring) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ x IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ y IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> idele_norm k (ring_matrix_det (adele_ring k)
                          (ring_matrix_mul (adele_ring k) x y)) =
           idele_norm k (ring_matrix_det (adele_ring k) x) *
           idele_norm k (ring_matrix_det (adele_ring k) y)`,
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL]) in
  let gl39c_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
       number_field k /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
            (det_norm_slab k alpha beta)) s /\
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
           ring_unit (adele_ring k) c /\
       idele_norm k c pow 2 = idele_norm k (ring_matrix_det (adele_ring k) y) /\
       measure_measurable (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) f /\
       (!q x. q IN group_carrier(general_linear_group k) /\
              x IN group_carrier (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
              ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) q) x) = f x)
       ==> (measure_integrable (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k) x y)) <=>
            measure_integrable (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) c) x))) /\
           measure_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k) x y)) =
           measure_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) c) x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN group_carrier(general_linear_group k:(A^2^2)group)
          ==> ring_matrix_map (adele_map k) q IN group_carrier
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
        GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\a g. ring_matrix_mul (adele_ring k) a g):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring (k:A ring))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`; `@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m`;
      `IMAGE (ring_matrix_map (adele_map k))
             (group_carrier(general_linear_group k:(A^2^2)group))`;
      `det_norm_slab (k:A ring) alpha beta`; `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `ring_matrix_scalar (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
     tra39_l) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure];
      MATCH_MP_TAC ADELE_GL2_HAAR_RIGHT_INVARIANT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `general_linear_group k:(A^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
          CARRIER_SUBGROUP_OF];
      MATCH_MP_TAC COUNTABLE_IMAGE THEN
          ASM_SIMP_TAC[COUNTABLE_GL2_NUMBER_FIELD];
      MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN X_GEN_TAC
          `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[nd39_l; IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
          THEN ASM_SIMP_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_SMT_TAC[ring_unit];
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
      SUBGOAL_THEN
       `group_inv (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        ring_matrix_scalar (adele_ring k) c IN group_carrier
            (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        group_inv (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) x (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y)) y = x /\
        ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) c)
          (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring (k:A
                 ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x) = x /\
        ring_matrix_mul (adele_ring k) x (group_inv
            (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y) IN
        group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        ring_matrix_mul (adele_ring k)
          (group_inv (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x IN
        group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
           GENERAL_LINEAR_GROUP)))] THEN REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
          ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID];
          ASM_SIMP_TAC[GROUP_MUL];
          ASM_SIMP_TAC[GROUP_MUL]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (group_inv
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y)`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
        nd39_l) THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_matrix_scalar (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
        nd39_l) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[IDELE_NORM_RING_MATRIX_DET_SCALAR;
               ASSUME `number_field (k:A ring)`;
               ASSUME `ring_unit (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `&0 < idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
          (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `y IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `idele_norm k (ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k) x (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) =
        idele_norm k (ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`idele_norm k (ring_matrix_det (adele_ring k)
            (ring_matrix_mul (adele_ring k) x (group_inv
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y)))`;
          `idele_norm k (ring_matrix_det (adele_ring k)
            (ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x))`;
          `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
              (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`]
         REAL_EQ_MUL_RCANCEL) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[REAL_MUL_SYM];
        ALL_TAC] THEN
      REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]]) in
  let gl39r_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real).
       number_field k /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
            (det_norm_slab k alpha beta)) s /\
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
           ring_unit (adele_ring k) c /\
       idele_norm k c pow 2 = idele_norm k (ring_matrix_det (adele_ring k) y) /\
       measure_measurable (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (lift o f) /\
       (!q x. q IN group_carrier(general_linear_group k) /\
              x IN group_carrier (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
              ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) q) x) = f x)
       ==> (measure_real_integrable (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k) x y)) <=>
            measure_real_integrable (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) c) x))) /\
           measure_real_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k) x y)) =
           measure_real_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) c) x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN group_carrier(general_linear_group k:(A^2^2)group)
          ==> ring_matrix_map (adele_map k) q IN group_carrier
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
        GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\a g. ring_matrix_mul (adele_ring k) a g):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring (k:A ring))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`; `@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m`;
      `IMAGE (ring_matrix_map (adele_map k))
             (group_carrier(general_linear_group k:(A^2^2)group))`;
      `det_norm_slab (k:A ring) alpha beta`; `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `ring_matrix_scalar (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real`]
     trr39_l) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure];
      MATCH_MP_TAC ADELE_GL2_HAAR_RIGHT_INVARIANT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `general_linear_group k:(A^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
          CARRIER_SUBGROUP_OF];
      MATCH_MP_TAC COUNTABLE_IMAGE THEN
          ASM_SIMP_TAC[COUNTABLE_GL2_NUMBER_FIELD];
      MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN X_GEN_TAC
          `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[nd39_l; IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
          THEN ASM_SIMP_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_SMT_TAC[ring_unit];
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
      SUBGOAL_THEN
       `group_inv (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        ring_matrix_scalar (adele_ring k) c IN group_carrier
            (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        group_inv (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) x (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y)) y = x /\
        ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) c)
          (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring (k:A
                 ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x) = x /\
        ring_matrix_mul (adele_ring k) x (group_inv
            (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y) IN
        group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        ring_matrix_mul (adele_ring k)
          (group_inv (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x IN
        group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
           GENERAL_LINEAR_GROUP)))] THEN REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
          ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID];
          ASM_SIMP_TAC[GROUP_MUL];
          ASM_SIMP_TAC[GROUP_MUL]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (group_inv
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y)`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
        nd39_l) THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_matrix_scalar (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
        nd39_l) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[IDELE_NORM_RING_MATRIX_DET_SCALAR;
               ASSUME `number_field (k:A ring)`;
               ASSUME `ring_unit (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `&0 < idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
          (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `y IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `idele_norm k (ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k) x (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) =
        idele_norm k (ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`idele_norm k (ring_matrix_det (adele_ring k)
            (ring_matrix_mul (adele_ring k) x (group_inv
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y)))`;
          `idele_norm k (ring_matrix_det (adele_ring k)
            (ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) c)) x))`;
          `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
              (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`]
         REAL_EQ_MUL_RCANCEL) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[REAL_MUL_SYM];
        ALL_TAC] THEN
      REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]]) in
  let cm39_l = prove
   (`!(top:C topology) (m:C measure_space) (f:C->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) f
       ==> measure_measurable m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_IMP_BOREL_MEASURABLE_MAP) THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; measure_measurable;
                GSYM OPEN_IN] THEN
    STRIP_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_SIMP_TAC[]) in
  let cw39_l = prove
   (`!(k:A ring) (t:real).
       number_field k
       ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean)
            (\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
           (ring_matrix_det (adele_ring k) g)
                          rpow t))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm
           (k:A ring) (ring_matrix_det (adele_ring k) g)
                   rpow t)) =
      (\w:real^1. Cx(drop w rpow t)) o
      (\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. lift(idele_norm
           k (ring_matrix_det (adele_ring k) g)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology euclidean (IMAGE lift {x:real | &0 < x})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. lift(idele_norm
           (k:A ring)
                      (ring_matrix_det (adele_ring k) g))) =
          lift o (\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. idele_norm k
           (ring_matrix_det (adele_ring k) g))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `euclideanreal` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_IDELE_NORM_DET];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
        THEN X_GEN_TAC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
                      (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_POS THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      SUBGOAL_THEN
       `(\w:real^1. Cx(drop w rpow t)) =
        (\w:real^1. Cx(drop w)) o (lift o (\x. x rpow t) o drop)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_CONTINUOUS_ON] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
        REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL];
        MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; COMPLEX_CMUL;
                    CX_MUL]]]) in
  let mf39_l = prove
   (`!(k:A ring) (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (t:real).
       number_field k /\ Y IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) u /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) v
       ==> radon_measure (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) /\
           (!h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex.
           continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) h
               ==> continuous_map ((general_linear_topology (adele_ring (k:A
                   ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean)
                     (\x. h(ring_matrix_mul (adele_ring k) x Y))) /\
           measure_measurable (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
            (\x. u x * cnj(v(ring_matrix_mul (adele_ring k) x Y)) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k)
                      (ring_matrix_mul (adele_ring k) x Y)) rpow t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN
     `continuous_map ((general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),(general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology))
        (\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) x Y)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) x Y) =
        (\x. group_mul (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x Y)`
           SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex.
           continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) h
        ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean)
              (\x. h(ring_matrix_mul (adele_ring (k:A ring)) x Y))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
          (ring_matrix_mul (adele_ring (k:A ring)) x Y)) =
        h o (\x. ring_matrix_mul (adele_ring k) x Y)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
           ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC cm39_l THEN EXISTS_TAC `(general_linear_topology (adele_ring
        (k:A ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
           ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN FIRST_X_ASSUM
         MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm
           (k:A ring) (ring_matrix_det (adele_ring k) g)
                     rpow t)`) THEN
      ASM_SIMP_TAC[cw39_l]]) in
  let inv39_l = prove
   (`!(k:A ring) (xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (t:real)
           (q:A^2^2) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       Y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
       q IN group_carrier(general_linear_group k) /\ x IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> u(ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q)
               x) *
           cnj(v(ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_map (adele_map k) q) x) Y)) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_map (adele_map k) q) x) Y)) rpow t) =
           u x * cnj(v(ring_matrix_mul (adele_ring k) x Y)) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k)
                (ring_matrix_mul (adele_ring k) x Y)) rpow t)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
        GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring (k:A ring))
        (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                  group_carrier (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k)
            (q:A^2^2))
           (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q)
        (ring_matrix_mul (adele_ring k) x Y)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
                     `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
           GROUP_MUL_ASSOC) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[is_ls_xi_function]) THEN
    ASM_SIMP_TAC[nd39_l; IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID]) in
  let pt39_l = prove
   (`!(k:A ring) (xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) (sg:real)
           (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
           (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
           ring_unit (adele_ring k) c /\
       idele_norm k c pow 2 = idele_norm k (ring_matrix_det (adele_ring k) y) /\
       x IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) x y)
             (group_inv (general_linear_group(adele_ring (k:A
                 ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y) = x /\
           u(ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
               c)
               x) *
           cnj(v(ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k) c) x)
                  (group_inv (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k) c) x)
                  (group_inv (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) rpow
           --sg) =
           Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow sg) *
           (u x * cnj(v(ring_matrix_mul (adele_ring k) x (group_inv
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `Y = group_inv (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    SUBGOAL_THEN `(Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [EXPAND_TAC "Y" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_scalar (adele_ring (k:A ring)) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC]
        THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring (k:A ring))
        (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                  group_carrier (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) = x /\
      ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) = x /\
      ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k)
           (ring_matrix_scalar (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
           (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) c)
        (ring_matrix_mul (adele_ring k) x Y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
         THEN
      EXPAND_TAC "Y" THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
        (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) c)
           (ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))) =
      idele_norm k (ring_matrix_det (adele_ring k) x)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_matrix_mul (adele_ring (k:A ring))
         (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] nd39_l) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
         `ring_matrix_scalar (adele_ring (k:A ring)) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)):(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
         `ring_matrix_mul (adele_ring (k:A ring)) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (Y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
         nd39_l) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IDELE_NORM_RING_MATRIX_DET_SCALAR] THEN
      MATCH_ACCEPT_TAC REAL_MUL_SYM;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[is_ls_xi_function; has_modulus]) THEN
    SUBGOAL_THEN `(c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN {x | ring_unit
           (adele_ring (k:A ring)) x}`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (fun th -> can (find_term ((=) `idele_norm (k:A ring) c pow 2`))
                           (concl th))) THEN
    REWRITE_TAC[REAL_POW_2; RPOW_MUL] THEN
    SUBGOAL_THEN `idele_norm (k:A ring) c rpow sg =
        norm((xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) c)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `(xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) c`
           COMPLEX_MUL_CNJ) THEN
    REWRITE_TAC[CX_MUL; CNJ_MUL] THEN CONV_TAC COMPLEX_RING) in
  let c339_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           (xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (sg:real) (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\
       s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
            (det_norm_slab k alpha beta)) s /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) u /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) v /\
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> measure_integral (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
            (\x. u(ring_matrix_mul (adele_ring k) x y) * cnj(v x) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --sg)) =
           Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow sg) *
           measure_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
            (\x. u x * cnj(v(ring_matrix_mul (adele_ring k) x
                                (group_inv (general_linear_group(adele_ring
                                    (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --sg))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] cn39_l) THEN
           ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `group_inv (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN
                  measure_sets (@m. haar_measure
                      (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
           ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets
          (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
              (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
             (det_norm_slab (k:A ring) alpha beta))`
      MP_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN s ==> x IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [UNDISCH_TAC `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) SUBSET
           det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x *
         cnj((v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
           complex)(ring_matrix_mul (adele_ring (k:A ring)) x
               (group_inv (general_linear_group(adele_ring (k:A
                   ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))) *
         Cx(idele_norm k (ring_matrix_det (adele_ring k)
              (ring_matrix_mul (adele_ring k) x (group_inv
                  (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y))) rpow
           --sg)`]
      gl39c_l) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `group_inv (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`; `--sg:real`]
           mf39_l) THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC inv39_l THEN EXISTS_TAC `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `!a a' b b' (C:complex). a = a' /\ b = C * b' ==> a = b ==> a' = C * b'`)
    THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g. (!x.
           x IN measure_carrier m ==> f x = g x)
         ==> measure_integral m f = measure_integral m g`) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
    MP_TAC(ISPECL [`k:A ring`; `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`; `sg:real`;
      `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      pt39_l) THEN
    ASM_SIMP_TAC[]) in
  let lp39_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           (xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\
       s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
            (det_norm_slab k alpha beta)) s /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) u /\
       u IN measure_lp (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
           (&2) /\
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> (\x. u(ring_matrix_mul (adele_ring k) x y)) IN
           measure_lp (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
           (&2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] cn39_l) THEN
           ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `group_inv (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN
                  measure_sets (@m. haar_measure
                      (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
           ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets
          (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
              (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
             (det_norm_slab (k:A ring) alpha beta))`
      MP_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN s ==> x IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [UNDISCH_TAC `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) SUBSET
           det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `&0:real`]
           mf39_l) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
           `u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
           IN_MEASURE_LP_2_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC mres39_l THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC cm39_l THEN EXISTS_TAC `(general_linear_topology
          (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
           ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
           `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           norm((u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x) pow
           2`]
      gl39r_l) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC l202_gdm_measurable_norm_pow2 THEN
        MATCH_MP_TAC cm39_l THEN EXISTS_TAC `(general_linear_topology
            (adele_ring (k:A ring)) (adele_topology
            k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
           ASM_REWRITE_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[is_ls_xi_function]) THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
      `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           norm((u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_scalar (adele_ring k) (c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) x)) pow 2`;
      `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           norm((xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) c) pow 2 *
                 norm((u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x) pow
           2`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [is_ls_xi_function]) THEN
      DISCH_THEN(MP_TAC o SPECL [`c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_NORM_MUL; REAL_POW_MUL];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
           `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           norm((u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x) pow
           2`;
      `norm((xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) c) pow 2`]
           MEASURE_REAL_INTEGRAL_LMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]) in
  prove
   (`!(k:A ring) (alpha:real) (beta:real) s xi (sg:real) u v y.
 number_field k /\ &0 < alpha /\
 s SUBSET det_norm_slab k alpha beta /\
 fundamental_domain
   (IMAGE (ring_matrix_map (adele_map k))
          (group_carrier(general_linear_group k:(A^2^2)group)))
   (\a g. ring_matrix_mul (adele_ring k) a g)
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) s /\
 group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
     has_modulus k xi sg /\
 is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
     is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
 continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),(euclidean:(complex)topology)) u /\
 continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),(euclidean:(complex)topology)) v /\
 u IN measure_lp (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s) (&2)
            /\
 v IN measure_lp (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s) (&2)
            /\
 y IN group_carrier(general_linear_group(adele_ring k))
 ==> (\x. u(ring_matrix_mul (adele_ring k) x y)) IN measure_lp
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s) (&2)
            /\
     (\x. v(ring_matrix_mul (adele_ring k) x
         (group_inv (general_linear_group(adele_ring k)) y))) IN measure_lp
             (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s) (&2)
            /\
     measure_integral (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
      (\x. u(ring_matrix_mul (adele_ring k) x y) * cnj(v x) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)) =
     Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow sg) *
     measure_integral (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
      (\x. u x * cnj(v(ring_matrix_mul (adele_ring k) x
         (group_inv (general_linear_group(adele_ring k)) y))) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_inv (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC lp39_l THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
          `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC lp39_l THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
          `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC c339_l THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
          `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Right translation by an element of adelic GL2 maps the cuspidal           *)
(* member submodule into itself (local lemmas: smoothness, cuspidality,      *)
(* continuity and L2 membership of the translate).                           *)
(* The local lemma nuf219_l repeats local lemmas of                          *)
(* spectralcore.ml (the normalized box measure).                             *)
(* ------------------------------------------------------------------------- *)

let RIGHT_TRANSLATE_MEM_CUSP_MEMBER_SUBMODULE =
  let nuf219_l =
    let sc_box_bound = prove
       (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
           z IN infinite_adele_box k w /\ g IN complex_embeddings k
           ==> norm(z g) <=
               sum {i | i < extension_degree (subfield_generated k {},k)
                   I}
                   (\i. norm(g(w i)))`,
        REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
                    COMPLEX_NORM_CX] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC) in
    let sc_box_compact = prove
       (`!(k:A ring) (w:num->A).
           number_field k
           ==> ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
        REPEAT STRIP_TAC THEN
        ABBREV_TAC
         `R = sum (complex_embeddings (k:A ring))
           (\g. sum {i | i < extension_degree (subfield_generated k {},k)
               I}
                    (\i. norm((g:A->complex)((w:num->A) i))))` THEN
        EXISTS_TAC
         `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
               !g. g IN complex_embeddings k ==> norm(z g) <= (R:real)} CROSS
          integral_finite_adeles(ring_of_integers (k:A ring))` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
          REPEAT DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
          MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
          ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                       RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
          ALL_TAC] THEN
        REWRITE_TAC[adelic_box; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                    FST; SND] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
         [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
             [infinite_adele_box])
             THEN
          REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
          EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC
           `sum {i | i < extension_degree (subfield_generated (k:A ring)
                                             {},k) I}
                (\i. norm((g:A->complex)((w:num->A) i)))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC sc_box_bound THEN ASM_REWRITE_TAC[];
            MP_TAC(ISPECL
             [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
              `\g:A->complex.
                 sum {i | i < extension_degree (subfield_generated (k:A ring)
                                                  {},k) I}
                     (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
            ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                         EMPTY_SUBSET;
                         SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]]) in
    let sc_box_pos = prove
       (`!(k:A ring) (w:num->A)
          (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space).
           number_field k /\
           free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                      (extension_degree (subfield_generated k {},k) I) w
                          /\
           haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
           ==> &0 < measure_value m (adelic_box k w)`,
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `!m':(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space.
            haar_measure (ring_additive_group(adele_ring k)) (adele_topology
                k) m'
            ==> adelic_box (k:A ring) w IN measure_sets m'`
        ASSUME_TAC THENL
         [REWRITE_TAC[haar_measure; radon_measure] THEN
          ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `w:num->A`]
          ADELIC_BOX_HAAR_MEASURE_NORMALIZED) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN
         `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`k:A ring`;
         `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space`;
         `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space`]
          ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `adelic_box (k:A ring) w`) THEN
        ASM_SIMP_TAC[REAL_MUL_RID]) in
    prove
     (`!(k:A ring) (w:num->A)
        (ha:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)) measure_space) nu.
         number_field k /\
         free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
           (extension_degree (subfield_generated k {},k) I) w /\
         haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
             ha /\
         nu = measure_scale (inv(measure_value ha (adelic_box k w)))
                (restrict_measure ha (adelic_box k w))
         ==> measure_carrier nu = adelic_box k w /\
             adelic_box k w SUBSET topspace(adele_topology k) /\
             (!u. open_in (adele_topology k) u
                  ==> adelic_box k w INTER u IN measure_sets nu) /\
             adelic_box k w IN measure_finite nu /\
             sigma_finite_measure nu /\
             ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `w:num->A`] sc_box_compact) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
       `K:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 < measure_value ha (adelic_box (k:A ring) w)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC sc_box_pos THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_sets ha` ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
          MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[] THEN NO_TAC);
        ALL_TAC] THEN
      SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_finite ha` ASSUME_TAC
          THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC
         `K:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool` THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[sigma_finite_measure] THEN
      ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_INV; RESTRICT_MEASURE] THEN
      REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; INTER_SUBSET] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
        REWRITE_TAC[adelic_box; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
        EXISTS_TAC `{adelic_box (k:A ring) w}` THEN
        ASM_REWRITE_TAC[COUNTABLE_SING; UNIONS_1; SING_SUBSET; EMPTY_SUBSET;
                        IN_ELIM_THM;
                        SUBSET_REFL];
        ASM_MESON_TAC[]]) in
  let nm219_l = prove
   (`!(k:A ring) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       x IN finite_adelic_gl_subgroup k /\ y IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> group_mul (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_mul
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_inv
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y) x) y IN
           finite_adelic_gl_subgroup k`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `!g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. g IN
           finite_adelic_gl_subgroup (k:A ring) <=>
                g IN group_carrier (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
                ring_matrix_map FST g =
                group_id(general_linear_group(infinite_adele_ring k))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; GENERAL_LINEAR_GROUP;
                  ring_matrix_1; ring_matrix_map] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN SMT_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(CONJUNCT1(SPEC `k:A ring` GROUP_HOMOMORPHISM_GL_ADELE_PARTS)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RID; GROUP_MUL_LINV]) in
  let ks219_l = prove
   (`!(k:A ring) (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ y IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
           is_kf_smooth k f
       ==> is_kf_smooth k (right_translate k y f)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[is_kf_smooth] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
           STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `!a b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) a b =
                              group_mul (general_linear_group(adele_ring (k:A
                                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) a b`
    (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    ABBREV_TAC `c = \x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. group_mul
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_mul
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_inv
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y) x) y`
           THEN
    SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),(general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology))
           (c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
          THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    EXISTS_TAC `{x | x IN topspace(subtopology (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
                       (finite_adelic_gl_subgroup (k:A ring))) /\
                     (c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x IN v}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `subtopology (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
           (finite_adelic_gl_subgroup (k:A ring))` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        EXPAND_TAC "c" THEN SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC nm219_l THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "c" THEN
        ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_INV]];
      MAP_EVERY X_GEN_TAC [`h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      STRIP_TAC THEN REWRITE_TAC[right_translate] THEN
      SUBGOAL_THEN `!a b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) a b =
                                group_mul (general_linear_group(adele_ring
                                    (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) a b`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`group_mul
          (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) h y`;
           `(c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x`]) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN EXPAND_TAC "c" THEN
      SUBGOAL_THEN `group_mul (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) (group_mul
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) h y)
           (group_inv (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y) = h`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]]]) in
  let ct219_l = prove
   (`!(k:A ring) (nu:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
           (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
       (!q. q IN measure_carrier nu ==> q IN ring_carrier(adele_ring k)) /\
       cuspidal_fn (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) nu
         (\x. ring_mat2 (ring_1(adele_ring k)) x
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))) f
       ==> cuspidal_fn (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) nu
             (\x. ring_mat2 (ring_1(adele_ring k)) x
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
             (right_translate k y f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!q. q IN measure_carrier (nu:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
          ==> ring_mat2 (ring_1(adele_ring (k:A ring))) q
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
              group_carrier (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [X_GEN_TAC `q:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(q:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
           ring_carrier(adele_ring(k:A ring))` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2;
               RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
               RING_UNIT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cuspidal_fn (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (nu:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
        (\x. ring_mat2 (ring_1(adele_ring (k:A ring))) x
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
        (\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
           complex)(group_mul (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x y))`
    MP_TAC THENL
     [MATCH_MP_TAC CUSPIDAL_FN_RIGHT_TRANSLATE THEN ASM_SIMP_TAC[]; ALL_TAC]
         THEN
    REWRITE_TAC[cuspidal_fn; constant_term] THEN DISCH_TAC THEN
    X_GEN_TAC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
           ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) g. (!x. x IN
           measure_carrier m ==> f x = g x)
            ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `q:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
           BETA_TAC THEN
    ASM_SIMP_TAC[right_translate; GROUP_MUL] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP]) in
  let lpe219_l = prove
   (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
           (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
       number_field k /\
       s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
                (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
            (det_norm_slab k alpha beta)) s /\
       g IN measure_lp (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
           (&2) /\
       (!x. x IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) ==> g x =
           h x)
       ==> h IN measure_lp (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) s)
           (&2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN
                  measure_sets (@m. haar_measure
                      (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
           ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) IN
           measure_sets
          (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
              (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
             (det_norm_slab (k:A ring) alpha beta))`
      MP_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN s ==> x IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [UNDISCH_TAC `(s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) SUBSET
           det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN
           measure_carrier
        (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
            (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool))
        ==> (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x = h x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    UNDISCH_TAC `(g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) IN
           measure_lp
       (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)) (&2)` THEN
    REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
           ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`restrict_measure (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
           (s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
        `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           norm((g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x) rpow
           &2`;
        `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           norm((h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x) rpow
           &2`]
       MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ASM_SIMP_TAC[]]) in
  let cn219_l = prove
   (`!(k:A ring). number_field k
       ==> !q. q IN measure_carrier
    (measure_scale
    (inv(measure_value
    (@h. haar_measure (ring_additive_group(adele_ring k))
    (adele_topology k) h)
    (adelic_box k
    (@w. free_basis (integer_ring,ring_of_integers k)
    (ring_of_int k)
    (extension_degree
    (subfield_generated k {},k) I)
    w))))
    (restrict_measure
    (@h. haar_measure (ring_additive_group(adele_ring k))
    (adele_topology k) h)
    (adelic_box k
    (@w. free_basis (integer_ring,ring_of_integers k)
    (ring_of_int k)
    (extension_degree
    (subfield_generated k {},k) I)
    w))))
               ==> q IN ring_carrier(adele_ring k)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `haar_measure (ring_additive_group(adele_ring (k:A ring)))
         (adele_topology k)
       (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
        (extension_degree (subfield_generated k {},k) I)
       (@w. free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int
           k)
          (extension_degree (subfield_generated k {},k) I) w)`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[RING_OF_INTEGERS_FREE]; ALL_TAC]
         THEN
    MP_TAC(ISPECL [`k:A ring`; `(@w. free_basis (integer_ring,ring_of_integers
        (k:A ring)) (ring_of_int k)
          (extension_degree (subfield_generated k {},k) I) w)`; `(@h.
              haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)`;
     `  (measure_scale
    (inv(measure_value
    (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
    (adele_topology k) h)
    (adelic_box k
    (@w. free_basis (integer_ring,ring_of_integers k)
    (ring_of_int k)
    (extension_degree
    (subfield_generated k {},k) I)
    w))))
    (restrict_measure
    (@h. haar_measure (ring_additive_group(adele_ring k))
    (adele_topology k) h)
    (adelic_box k
    (@w. free_basis (integer_ring,ring_of_integers k)
    (ring_of_int k)
    (extension_degree
    (subfield_generated k {},k) I)
    w))))`] nuf219_l) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o CONJUNCT1)) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SUBSET]) in
  let rc219_l = prove
   (`!(k:A ring) (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ y IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) f
       ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean)
             (\x. f(ring_matrix_mul (adele_ring k) x y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN
     `(\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring)) x y)) =
      f o (\x. group_mul (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x y)`
           SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
        `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
        k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) in
  prove
   (`!(k:A ring) (alpha:real) (beta:real) s xi y phi.
 number_field k /\ is_slab_fundamental_domain k alpha beta s /\
     group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
 y IN group_carrier(general_linear_group(adele_ring k)) /\ phi IN
     cusp_member_submodule k s xi
 ==> right_translate k y phi IN cusp_member_submodule k s xi`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
           `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`] THEN
    REWRITE_TAC[cusp_member_submodule; IN_ELIM_THM; adelic_cusp_form;
                automorphic_function; is_slab_fundamental_domain;
                GSYM cuspidal_fn] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
                ==> right_translate (k:A ring) y (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
                    f(ring_matrix_mul (adele_ring k) x y)`
    ASSUME_TAC THENL [SIMP_TAC[right_translate]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. a IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ b IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
                  ==> ring_matrix_mul (adele_ring (k:A ring)) a b IN
                      group_carrier (general_linear_group(adele_ring (k:A
                          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        a IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ b IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        c IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
        ==> ring_matrix_mul (adele_ring (k:A ring))
              (ring_matrix_mul (adele_ring k) a b) c =
            ring_matrix_mul (adele_ring k) a (ring_matrix_mul (adele_ring k) b
                c)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
           `a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
           GROUP_MUL_ASSOC) THEN
      ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
           THEN
      SUBGOAL_THEN
       `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
          GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
           `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
           THEN
      SUBGOAL_THEN
       `ring_matrix_scalar (adele_ring (k:A ring)) (a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC]
          THEN
      ASM_SIMP_TAC[];
      ASM_CASES_TAC
       `?g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. g IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
           ~((f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g =
           Cx(&0))`
      THENL
       [MP_TAC(ISPECL [`k:A ring`; `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
          `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
          EXISTS_HAS_MODULUS_OF_IS_AUTOMORPHIC_FN_AT_OF_CONTINUOUS) THEN
        ASM_REWRITE_TAC[automorphic_function; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_TAC `sg:real`) THEN
        MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
            `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
          `xi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`; `sg:real`;
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
           RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION)
        THEN ASM_REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        MATCH_MP_TAC lpe219_l THEN
        MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
          `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
             (ring_matrix_mul (adele_ring (k:A ring)) x y)`] THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC lpe219_l THEN
        MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
            `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM;
          TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC ct219_l THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC cn219_l THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ks219_l THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                    (ring_matrix_mul (adele_ring (k:A ring)) x y)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
        MATCH_MP_TAC rc219_l THEN ASM_REWRITE_TAC[]]]);;
