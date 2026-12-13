(* ========================================================================= *)
(* Fourier uniqueness on the shape rings mixed_shape_ring rpl cpl of         *)
(* FLT/infinite_adele_mixed.ml (stage (b) of the route to Poisson summation  *)
(* by periodization).                                                        *)
(* SHAPE_REAL_SPLIT_HAAR: for i0 IN rpl the split x -> (x i0, the other real *)
(* coordinates, the complex part) is a group isomorphism and a homeomorphism *)
(* onto R x (R^(rpl - {i0}) x C^cpl), and it carries a Haar measure of the   *)
(* shape ring to a Haar measure of the product.                              *)
(* SHAPE_REAL_SPLIT_INTEGRAL: for finite rpl and cpl and Haar measures m (on *)
(* the shape ring), m1 (on R) and m2 (on the shape ring of rpl - {i0}, cpl)  *)
(* there is c > 0 such that for every continuous integrable f almost every   *)
(* slice at the coordinate i0 is integrable and the integral of f is c times *)
(* the iterated integral (Fubini through the split).                         *)
(* SHAPE_PERIODIC_FOURIER_UNIQUE: for finite rpl, a Haar measure m on the    *)
(* shape ring of rpl and {}, and h continuous and 1-periodic in every real   *)
(* coordinate, if the Fourier coefficients of h at all integer points, taken *)
(* with the tent weight product(max 0 (1 - abs x_v)), vanish, then h(0) = 0  *)
(* (induction on rpl: the split at a new coordinate, Fejer means in one      *)
(* variable and the inductive hypothesis on the slices).                     *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/linepoisson.ml";;
needs "FLT/measureconv.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/adelichaar.ml";;

(* ------------------------------------------------------------------------- *)
(* Splitting off one real coordinate of a shape ring.                        *)
(* ------------------------------------------------------------------------- *)

let SHAPE_REAL_SPLIT_HAAR =
  let mrs_inv = prove
   (`!(r:I->bool) (s:I->bool) (i0:I).
        i0 IN r
        ==> (!x. x IN cartesian_product r (\v. (:real)) CROSS
                      cartesian_product s (\v. (:complex))
                 ==> (FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x) IN
                     (:real) CROSS
                     (cartesian_product (r DELETE i0) (\v. (:real)) CROSS
                      cartesian_product s (\v. (:complex))) /\
                     (RESTRICTION r
                       (\v. if v = i0 then FST x i0
                            else RESTRICTION (r DELETE i0) (FST x) v),
                      SND x) = x) /\
            (!y. y IN (:real) CROSS
                      (cartesian_product (r DELETE i0) (\v. (:real)) CROSS
                       cartesian_product s (\v. (:complex)))
                 ==> (RESTRICTION r
                       (\v. if v = i0 then FST y else FST(SND y) v),
                      SND(SND y)) IN
                     cartesian_product r (\v. (:real)) CROSS
                     cartesian_product s (\v. (:complex)) /\
                     (RESTRICTION r
                       (\v. if v = i0 then FST y else FST(SND y) v) i0,
                      RESTRICTION (r DELETE i0)
                       (RESTRICTION r
                         (\v. if v = i0 then FST y else FST(SND y) v)),
                      SND(SND y)) = y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT; IN_UNIV;
                PAIR_EQ; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_DELETE; EXTENSIONAL;
                IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN ASM_SMT_TAC[]) in
  let mrs_iso = prove
   (`!(r:I->bool) (s:I->bool) (i0:I).
        i0 IN r
        ==> group_isomorphism
             (prod_group (product_group r (\v. ring_additive_group real_ring))
                         (product_group s
                           (\v. ring_additive_group complex_ring)),
              prod_group (ring_additive_group real_ring)
               (prod_group
                 (product_group (r DELETE i0)
                                (\v. ring_additive_group real_ring))
                 (product_group s (\v. ring_additive_group complex_ring))))
             (\x. FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:I->bool`; `s:I->bool`; `i0:I`]
           mrs_inv) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; PROD_GROUP;
                PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_DELETE] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN ASM_SMT_TAC[];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      X_GEN_TAC `y:real#(I->real)#(I->complex)` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN
        EXISTS_TAC
         `RESTRICTION r
           (\v. if v = i0
                then FST(y:real#(I->real)#(I->complex))
                else FST(SND y) v),
          SND(SND y)` THEN
        REWRITE_TAC[FST; SND] THEN ASM_SMT_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:(I->real)#(I->complex)`;
                           `y:(I->real)#(I->complex)`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `x:(I->real)#(I->complex)` th) THEN
        MP_TAC(SPEC `y:(I->real)#(I->complex)` th)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]) in
  let mrs_projf = prove
   (`!(top:B topology) (X:K->A topology) k i.
        i IN k
        ==> continuous_map (prod_topology (product_topology k X) top,X i)
                           (\x. FST x i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x:(K->A)#B. FST x i) = (\y. y i) o FST` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology k (X:K->A topology)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_PRODUCT_PROJECTION]) in
  let mrs_projr = GEN_ALL(REWRITE_RULE[]
    (ISPECL [`top:B topology`; `\v:I. euclideanreal`] mrs_projf)) in
  let mrs_homeo = prove
   (`!(r:I->bool) (s:I->bool) (i0:I).
        i0 IN r
        ==> homeomorphic_map
             (prod_topology (product_topology r (\v. euclideanreal))
                       (product_topology s (\v. (euclidean:complex topology))),
              prod_topology euclideanreal
               (prod_topology
                 (product_topology (r DELETE i0) (\v. euclideanreal))
                 (product_topology s (\v. (euclidean:complex topology)))))
             (\x. FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:I->bool`; `s:I->bool`; `i0:I`]
           mrs_inv) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC
     `\y:real#(I->real)#(I->complex).
        RESTRICTION r (\v. if v = i0 then FST y else FST(SND y) v),
        SND(SND y)` THEN
    REWRITE_TAC[homeomorphic_maps; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                TOPSPACE_EUCLIDEANREAL] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[mrs_projr];
        REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `v:I` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_DELETE] THEN ASM_SIMP_TAC[mrs_projr];
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
      REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `v:I` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        ASM_CASES_TAC `v:I = i0` THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
        SUBGOAL_THEN
         `(\y:real#(I->real)#(I->complex). FST(SND y) v) =
          (\z. FST z v) o SND`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `prod_topology (product_topology (r DELETE i0)
                                          (\v:I. euclideanreal))
           (product_topology s (\v:I. (euclidean:complex topology)))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_SND] THEN MATCH_MP_TAC mrs_projr THEN
        ASM_REWRITE_TAC[IN_DELETE];
        SUBGOAL_THEN
         `(\y:real#(I->real)#(I->complex). SND(SND y)) =
          SND o SND`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `prod_topology (product_topology (r DELETE i0)
                                          (\v:I. euclideanreal))
           (product_topology s (\v:I. (euclidean:complex topology)))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]];
      REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[]]) in
  prove
   (`!(rpl:I->bool) (cpl:I->bool) (i0:I)
      (m:((I->real)#(I->complex))measure_space).
         i0 IN rpl /\
         haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                      (mixed_shape_topology rpl cpl) m
         ==> group_isomorphism
              (ring_additive_group(mixed_shape_ring rpl cpl),
               prod_group (ring_additive_group real_ring)
                (prod_group
                  (product_group (rpl DELETE i0)
                                 (\v. ring_additive_group real_ring))
                  (product_group (cpl)
                                 (\v. ring_additive_group complex_ring))))
              (\x. FST x i0,
                   RESTRICTION (rpl DELETE i0) (FST x),
                   SND x) /\
             homeomorphic_map
              (mixed_shape_topology rpl cpl,
               prod_topology euclideanreal
                (prod_topology
                  (product_topology (rpl DELETE i0)
                                    (\v. euclideanreal))
                  (product_topology (cpl)
                                    (\v. (euclidean:complex topology)))))
              (\x. FST x i0,
                   RESTRICTION (rpl DELETE i0) (FST x),
                   SND x) /\
             haar_measure
              (prod_group (ring_additive_group real_ring)
                (prod_group
                  (product_group (rpl DELETE i0)
                                 (\v. ring_additive_group real_ring))
                  (product_group (cpl)
                                 (\v. ring_additive_group complex_ring))))
              (prod_topology euclideanreal
                (prod_topology
                  (product_topology (rpl DELETE i0)
                                    (\v. euclideanreal))
                  (product_topology (cpl)
                                    (\v. (euclidean:complex topology)))))
              (pushforward_measure
                (\x. FST x i0,
                     RESTRICTION (rpl DELETE i0) (FST x),
                     SND x)
                ((:real) CROSS
                 (cartesian_product (rpl DELETE i0)
                                    (\v. (:real)) CROSS
                  cartesian_product (cpl)
                                    (\v. (:complex))))
                m)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING;
                RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `cpl:I->bool`; `i0:I`]
                  mrs_iso) THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `cpl:I->bool`; `i0:I`]
                  mrs_homeo) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_carrier
       (prod_group (ring_additive_group real_ring)
         (prod_group
           (product_group ((rpl:I->bool) DELETE (i0:I))
                          (\v. ring_additive_group real_ring))
           (product_group (cpl:I->bool)
                          (\v. ring_additive_group complex_ring)))) =
      (:real) CROSS
      (cartesian_product ((rpl:I->bool) DELETE i0)
                         (\v. (:real)) CROSS
       cartesian_product (cpl:I->bool) (\v. (:complex)))`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[PROD_GROUP; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                  COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES];
      ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM]]);;

let SHAPE_REAL_SPLIT_INTEGRAL =
  let srsi_scr = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  let mrs_inv = prove
   (`!(r:I->bool) (s:I->bool) (i0:I).
        i0 IN r
        ==> (!x. x IN cartesian_product r (\v. (:real)) CROSS
                      cartesian_product s (\v. (:complex))
                 ==> (FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x) IN
                     (:real) CROSS
                     (cartesian_product (r DELETE i0) (\v. (:real)) CROSS
                      cartesian_product s (\v. (:complex))) /\
                     (RESTRICTION r
                       (\v. if v = i0 then FST x i0
                            else RESTRICTION (r DELETE i0) (FST x) v),
                      SND x) = x) /\
            (!y. y IN (:real) CROSS
                      (cartesian_product (r DELETE i0) (\v. (:real)) CROSS
                       cartesian_product s (\v. (:complex)))
                 ==> (RESTRICTION r
                       (\v. if v = i0 then FST y else FST(SND y) v),
                      SND(SND y)) IN
                     cartesian_product r (\v. (:real)) CROSS
                     cartesian_product s (\v. (:complex)) /\
                     (RESTRICTION r
                       (\v. if v = i0 then FST y else FST(SND y) v) i0,
                      RESTRICTION (r DELETE i0)
                       (RESTRICTION r
                         (\v. if v = i0 then FST y else FST(SND y) v)),
                      SND(SND y)) = y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT; IN_UNIV;
                PAIR_EQ; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_DELETE; EXTENSIONAL;
                IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN ASM_SMT_TAC[]) in
  let mrs_projf = prove
   (`!(top:B topology) (X:K->A topology) k i.
        i IN k
        ==> continuous_map (prod_topology (product_topology k X) top,X i)
                           (\x. FST x i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x:(K->A)#B. FST x i) = (\y. y i) o FST` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology k (X:K->A topology)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_PRODUCT_PROJECTION]) in
  let mrs_projr = GEN_ALL(REWRITE_RULE[]
    (ISPECL [`top:B topology`; `\v:I. euclideanreal`] mrs_projf)) in
  let mrs_homeos = prove
   (`!(r:I->bool) (s:I->bool) (i0:I).
        i0 IN r
        ==> homeomorphic_maps
             (prod_topology (product_topology r (\v. euclideanreal))
                       (product_topology s (\v. (euclidean:complex topology))),
              prod_topology euclideanreal
               (prod_topology
                 (product_topology (r DELETE i0) (\v. euclideanreal))
                 (product_topology s (\v. (euclidean:complex topology)))))
             ((\x. FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x),
              (\y:real#(I->real)#(I->complex).
                RESTRICTION r (\v. if v = i0 then FST y else FST(SND y) v),
                SND(SND y)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:I->bool`; `s:I->bool`; `i0:I`]
           mrs_inv) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[homeomorphic_maps; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                TOPSPACE_EUCLIDEANREAL] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[mrs_projr];
        REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `v:I` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_DELETE] THEN ASM_SIMP_TAC[mrs_projr];
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
      REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `v:I` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        ASM_CASES_TAC `v:I = i0` THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
        SUBGOAL_THEN
         `(\y:real#(I->real)#(I->complex). FST(SND y) v) =
          (\z. FST z v) o SND`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `prod_topology (product_topology (r DELETE i0)
                                          (\v:I. euclideanreal))
           (product_topology s (\v:I. (euclidean:complex topology)))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_SND] THEN MATCH_MP_TAC mrs_projr THEN
        ASM_REWRITE_TAC[IN_DELETE];
        SUBGOAL_THEN
         `(\y:real#(I->real)#(I->complex). SND(SND y)) =
          SND o SND`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `prod_topology (product_topology (r DELETE i0)
                                          (\v:I. euclideanreal))
           (product_topology s (\v:I. (euclidean:complex topology)))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]];
      REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[]]) in
  let afp_ric = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
       REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  let afp_pscale = prove
   (`!(m:B measure_space) m' a (g:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
       (!x. x IN measure_carrier m ==> &0 <= g x)
       ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
           measure_real_integral m' g = a * measure_real_integral m g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. ({x | x IN measure_carrier m /\ t < (g:B->real) x} IN
           measure_finite m' <=>
           {x | x IN measure_carrier m /\ t < g x} IN measure_finite m) /\
          measure_value m' {x | x IN measure_carrier m /\ t < g x} =
          a * measure_value m {x | x IN measure_carrier m /\ t < g x}`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (lift o (g:B->real))`;
                             `measure_measurable m (lift o (g:B->real))`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:B->real) x`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (g:B->real) <=> measure_real_integrable m g`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[afp_ric];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (g:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (g:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:B measure_space`; `g:B->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in

  let afp_rscale = prove
   (`!(m:B measure_space) m' a (f:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
       ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
           measure_real_integral m' f = a * measure_real_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:B->real.
        measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x)
        ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
            measure_real_integral m' g = a * measure_real_integral m g`
    (LABEL_TAC "pos") THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_pscale THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (f:B->real) <=> measure_real_integrable m f`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
       ASM_REWRITE_TAC[] THEN
      USE_THEN "pos" (MP_TAC o SPEC `\x. abs((f:B->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (f:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (f:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m':B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max (--((f:B->real) x)) (&0)`) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max ((f:B->real) x) (&0)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB]) in

  let afp_vscale = prove
   (`!(m:B measure_space) m' a (f:B->real^N).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m f /\ measure_measurable m' f
       ==> (measure_integrable m' f <=> measure_integrable m f) /\
           measure_integral m' f = a % measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
              measure_measurable m' (lift o (\x. f x$i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (f:B->real^N)`;
                             `measure_measurable m (f:B->real^N)`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
               measure_real_integrable m (\x. f x$i)) /\
              measure_real_integral m' (\x. f x$i) =
              a * measure_real_integral m (\x. f x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_rscale THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m' (f:B->real^N) <=> measure_integrable m f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]) in
  let afp_cmeas = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in
  prove
   (`!(rpl:I->bool) (cpl:I->bool) (i0:I)
      (m:((I->real)#(I->complex))measure_space) (m1:real measure_space)
      (m2:((I->real)#(I->complex))measure_space).
        FINITE rpl /\ FINITE cpl /\ i0 IN rpl /\
        haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                     (mixed_shape_topology rpl cpl) m /\
        haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
        haar_measure
         (ring_additive_group(mixed_shape_ring (rpl DELETE i0) cpl))
         (mixed_shape_topology (rpl DELETE i0) cpl) m2
        ==> ?c. &0 < c /\
                !f:(I->real)#(I->complex)->complex.
                  continuous_map (mixed_shape_topology rpl cpl,
                                  (euclidean:complex topology)) f /\
                  measure_integrable m f
                  ==> measure_ae m1
                       (\t. measure_integrable m2
                             (\y. f(RESTRICTION rpl
                                     (\v. if v = i0 then t else FST y v),
                                    SND y))) /\
                      measure_integral m f =
                      Cx c * measure_integral m1
                       (\t. measure_integral m2
                             (\y. f(RESTRICTION rpl
                                     (\v. if v = i0 then t else FST y v),
                                    SND y)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`;
                   `m:((I->real)#(I->complex))measure_space`]
                  SHAPE_REAL_SPLIT_HAAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`] mrs_inv) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`] mrs_homeos) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING;
                RING_ADDITIVE_GROUP_PRODUCT_RING]) THEN
    REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `!(s:I->bool) (t:I->bool).
        FINITE s /\ FINITE t
        ==> second_countable
             (prod_topology (product_topology s (\v. euclideanreal))
                (product_topology t (\v. (euclidean:complex topology))))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
      CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; srsi_scr;
                   SECOND_COUNTABLE_EUCLIDEAN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure
       (prod_group (ring_additive_group real_ring)
         (prod_group
           (product_group ((rpl:I->bool) DELETE (i0:I))
                          (\v:I. ring_additive_group real_ring))
           (product_group (cpl:I->bool)
                          (\v:I. ring_additive_group complex_ring))))
       (prod_topology euclideanreal
         (prod_topology
           (product_topology ((rpl:I->bool) DELETE (i0:I))
                             (\v:I. euclideanreal))
           (product_topology (cpl:I->bool)
                             (\v:I. (euclidean:complex topology)))))
       (prod_measure (m1:real measure_space)
                     (m2:((I->real)#(I->complex))measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN
      ASM_SIMP_TAC[srsi_scr; FINITE_DELETE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`prod_group (ring_additive_group real_ring)
        (prod_group
          (product_group ((rpl:I->bool) DELETE (i0:I))
                         (\v:I. ring_additive_group real_ring))
          (product_group (cpl:I->bool)
                         (\v:I. ring_additive_group complex_ring)))`;
      `prod_topology euclideanreal
        (prod_topology
          (product_topology ((rpl:I->bool) DELETE (i0:I))
                            (\v:I. euclideanreal))
          (product_topology (cpl:I->bool)
                            (\v:I. (euclidean:complex topology))))`;
      `prod_measure (m1:real measure_space)
                    (m2:((I->real)#(I->complex))measure_space)`;
      `pushforward_measure
        (\x:(I->real)#(I->complex).
           FST x i0,RESTRICTION ((rpl:I->bool) DELETE (i0:I)) (FST x),SND x)
        ((:real) CROSS
         (cartesian_product ((rpl:I->bool) DELETE (i0:I)) (\v. (:real)) CROSS
          cartesian_product (cpl:I->bool) (\v. (:complex))))
        (m:((I->real)#(I->complex))measure_space)`]
     HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
      ASM_SIMP_TAC[srsi_scr; FINITE_DELETE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:(I->real)#(I->complex)->complex` THEN STRIP_TAC THEN
    ABBREV_TAC
     `g = \z:real#(I->real)#(I->complex).
            (f:(I->real)#(I->complex)->complex)
             (RESTRICTION (rpl:I->bool)
               (\v. if v = (i0:I) then FST z else FST(SND z) v),
              SND(SND z))` THEN
    SUBGOAL_THEN
     `!(t:real) (y:(I->real)#(I->complex)).
        (g:real#(I->real)#(I->complex)->complex)(t,y) =
        (f:(I->real)#(I->complex)->complex)
         (RESTRICTION (rpl:I->bool)
           (\v. if v = (i0:I) then t else FST y v),SND y)`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[FST; SND]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map
       (prod_topology euclideanreal
         (prod_topology
           (product_topology ((rpl:I->bool) DELETE (i0:I))
                             (\v:I. euclideanreal))
           (product_topology (cpl:I->bool)
                             (\v:I. (euclidean:complex topology)))),
        (euclidean:complex topology))
       (g:real#(I->real)#(I->complex)->complex)`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC
       `prod_topology (product_topology (rpl:I->bool) (\v:I. euclideanreal))
         (product_topology (cpl:I->bool)
                           (\v:I. (euclidean:complex topology)))` THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[homeomorphic_maps]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (m:((I->real)#(I->complex))measure_space) =
      cartesian_product (rpl:I->bool) (\v. (:real)) CROSS
      cartesian_product (cpl:I->bool) (\v. (:complex))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
      ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                      o_DEF; TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x:(I->real)#(I->complex).
         FST x i0,RESTRICTION ((rpl:I->bool) DELETE (i0:I)) (FST x),SND x`;
      `(:real) CROSS
       (cartesian_product ((rpl:I->bool) DELETE (i0:I)) (\v. (:real)) CROSS
        cartesian_product (cpl:I->bool) (\v. (:complex)))`;
      `m:((I->real)#(I->complex))measure_space`;
      `g:real#(I->real)#(I->complex)->complex`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`;
      `(g:real#(I->real)#(I->complex)->complex) o
       (\x:(I->real)#(I->complex).
         FST x i0,RESTRICTION ((rpl:I->bool) DELETE (i0:I)) (FST x),SND x)`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`prod_measure (m1:real measure_space)
                    (m2:((I->real)#(I->complex))measure_space)`;
      `pushforward_measure
        (\x:(I->real)#(I->complex).
           FST x i0,RESTRICTION ((rpl:I->bool) DELETE (i0:I)) (FST x),SND x)
        ((:real) CROSS
         (cartesian_product ((rpl:I->bool) DELETE (i0:I)) (\v. (:real)) CROSS
          cartesian_product (cpl:I->bool) (\v. (:complex))))
        (m:((I->real)#(I->complex))measure_space)`;
      `a:real`; `g:real#(I->real)#(I->complex)->complex`] afp_vscale) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      ASM_SMT_TAC[haar_measure; afp_cmeas];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`m1:real measure_space`;
                   `m2:((I->real)#(I->complex))measure_space`;
                   `g:real#(I->real)#(I->complex)->complex`]
                  PROD_FUBINI_VECTOR) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM COMPLEX_CMUL] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fourier uniqueness for periodic functions on a real shape ring.           *)
(* ------------------------------------------------------------------------- *)

let SHAPE_PERIODIC_FOURIER_UNIQUE =
  let srsi_scr = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  let afp_ric = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
       REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  let afp_pscale = prove
   (`!(m:B measure_space) m' a (g:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
       (!x. x IN measure_carrier m ==> &0 <= g x)
       ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
           measure_real_integral m' g = a * measure_real_integral m g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. ({x | x IN measure_carrier m /\ t < (g:B->real) x} IN
           measure_finite m' <=>
           {x | x IN measure_carrier m /\ t < g x} IN measure_finite m) /\
          measure_value m' {x | x IN measure_carrier m /\ t < g x} =
          a * measure_value m {x | x IN measure_carrier m /\ t < g x}`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (lift o (g:B->real))`;
                             `measure_measurable m (lift o (g:B->real))`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:B->real) x`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (g:B->real) <=> measure_real_integrable m g`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[afp_ric];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (g:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (g:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:B measure_space`; `g:B->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in

  let afp_rscale = prove
   (`!(m:B measure_space) m' a (f:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
       ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
           measure_real_integral m' f = a * measure_real_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:B->real.
        measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x)
        ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
            measure_real_integral m' g = a * measure_real_integral m g`
    (LABEL_TAC "pos") THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_pscale THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (f:B->real) <=> measure_real_integrable m f`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
       ASM_REWRITE_TAC[] THEN
      USE_THEN "pos" (MP_TAC o SPEC `\x. abs((f:B->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (f:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (f:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m':B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max (--((f:B->real) x)) (&0)`) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max ((f:B->real) x) (&0)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB]) in

  let afp_vscale = prove
   (`!(m:B measure_space) m' a (f:B->real^N).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m f /\ measure_measurable m' f
       ==> (measure_integrable m' f <=> measure_integrable m f) /\
           measure_integral m' f = a % measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
              measure_measurable m' (lift o (\x. f x$i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (f:B->real^N)`;
                             `measure_measurable m (f:B->real^N)`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
               measure_real_integrable m (\x. f x$i)) /\
              measure_real_integral m' (\x. f x$i) =
              a * measure_real_integral m (\x. f x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_rscale THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m' (f:B->real^N) <=> measure_integrable m f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]) in
  let afp_cmeas = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in
  let AU3_TENT_INTEGRAL =
    let CONT = prove
     (`!q:real->complex s.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x)) continuous_on s`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF]) in
    let TRANSL = prove
     (`!q:real->complex a b c.
         (!x:real. (q --> q x) (atreal x))
         ==> ((\x:real^1. q(drop x + c)) has_integral
              integral (interval[lift(a + c),lift(b + c)])
                (\y:real^1. q(drop y)))
             (interval[lift a,lift b])`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\x:real^1. (q:real->complex)(drop x + c)) =
                    (\x. (\y:real^1. q(drop y)) (lift c + x))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; DROP_ADD; LIFT_DROP] THEN
        REWRITE_TAC[REAL_ADD_AC];
        ALL_TAC] THEN
      REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION] THEN
      REWRITE_TAC[GSYM LIFT_ADD] THEN
      SUBGOAL_THEN `c + a:real = a + c /\ c + b:real = b + c`
       (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONT THEN ASM_REWRITE_TAC[]) in
    let LINC = prove
     (`!r s x:real. ((\t:real. Cx(r + s * t)) --> Cx(r + s * x)) (atreal x)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
      MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX]) in
    let INTQ = prove
     (`!q:real->complex a b.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x)) integrable_on interval[lift a,lift b]`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONT THEN ASM_REWRITE_TAC[]) in
    let INTL = prove
     (`!q:real->complex a b r s.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x) * Cx(r + s * drop x)) integrable_on
              interval[lift a,lift b]`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(r + s * t)`;
                     `a:real`; `b:real`] INTQ) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LINC]) in
    prove
     (`!q:real->complex.
         (!x:real. (q --> q x) (atreal x)) /\ (!x:real. q(x + &1) = q x)
         ==> integral (interval[lift(--(&1)),lift(&1)])
               (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
             integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
               (\x:real^1. q(drop x))`,
      GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x:real. (q:real->complex)(x + --(&1)) = q x` ASSUME_TAC
        THENL
       [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x + --(&1):real`) THEN
        REWRITE_TAC[REAL_ARITH `(x + --(&1)) + &1 = x:real`] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(--(&1)),lift(&1)])
          (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
        integral (interval[lift(--(&1)),lift(&0)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) +
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_COMBINE THEN
        EXISTS_TAC `lift(&0)` THEN REWRITE_TAC[LIFT_DROP] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_INTEGRAL_EQ THENL
         [EXISTS_TAC `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop
           x)`;
          EXISTS_TAC
           `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + --(&1) * drop x)`]
             THEN
        REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
        ASM_SIMP_TAC[INTL; IN_INTERVAL_1; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(--(&1)),lift(&0)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) =
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&0 + &1 * drop x))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
        MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(&1 + &1 * t)`;
                       `&0:real`; `&1:real`; `--(&1):real`] TRANSL) THEN
        ASM_REWRITE_TAC[LINC] THEN ANTS_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LINC];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_ARITH `&0 + --(&1) = --(&1):real /\
          &1 + --(&1) = &0:real`] THEN
        REWRITE_TAC[REAL_ARITH `&1 + &1 * (y + --(&1)) = &0 + &1 * (y:real)`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(&0),lift(&1)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&0 + &1 * drop x)) +
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x)) =
        integral (interval[lift(&0),lift(&1)]) (\x:real^1. q(drop x))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM INTEGRAL_ADD; INTL] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
        REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
        REWRITE_TAC[REAL_ARITH `(&0 + &1 * y) +
          (&1 + --(&1) * y) = &1:real`] THEN
        REWRITE_TAC[COMPLEX_MUL_RID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                     `lift(&0)`; `lift(&1)`; `lift(&1 / &2)`] INTEGRAL_COMBINE)
                       THEN
      MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                     `lift(--(&1 / &2))`; `lift(&1 / &2)`; `lift(&0)`]
                    INTEGRAL_COMBINE) THEN
      ASM_SIMP_TAC[INTQ; LIFT_DROP] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      MP_TAC(ISPECL [`q:real->complex`; `--(&1 / &2):real`; `&0:real`;
        `&1:real`] TRANSL) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2) + &1 = &1 / &2:real /\
        &0 + &1 = &1:real`] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ADD_AC]) in
  let AU3_TENT_COEFF_ZERO = prove
   (`!g:real->complex.
       (!x:real. (g --> g x) (atreal x)) /\ (!x:real. g(x + &1) = g x) /\
       (!r:real. integer r
          ==> integral (interval[lift(--(&1)),lift(&1)])
                (\x:real^1. g(drop x) *
                   cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r))) *
                   Cx(max (&0) (&1 - abs(drop x)))) = Cx(&0))
       ==> g(&0) = Cx(&0)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!r x:real. ((\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))) -->
                  cexp(--(Cx(&2 * pi) * ii * Cx(x * r)))) (atreal x)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`cexp`; `atreal x`;
                     `\t:real. --(Cx(&2 * pi) * ii * Cx(t * r))`;
                     `--(Cx(&2 * pi) * ii * Cx(x * r))`]
                    LIM_CONTINUOUS_FUNCTION) THEN
      REWRITE_TAC[CONTINUOUS_AT_CEXP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!r x:real. integer r
         ==> cexp(--(Cx(&2 * pi) * ii * Cx((x + &1) * r))) =
             cexp(--(Cx(&2 * pi) * ii * Cx(x * r)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `--(Cx(&2 * pi) * ii * Cx((x + &1) * r)) =
        --(Cx(&2 * pi) * ii * Cx(x * r)) + Cx(&2 * --r * pi) * ii`
      SUBST1_TAC THENL
       [REWRITE_TAC[CX_MUL; CX_NEG; CX_ADD] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      REWRITE_TAC[CEXP_ADD] THEN
      SUBGOAL_THEN `cexp(Cx(&2 * --r * pi) * ii) = Cx(&1)` SUBST1_TAC THENL
       [MATCH_MP_TAC CEXP_INTEGER_2PI THEN ASM_SIMP_TAC[INTEGER_CLOSED];
        REWRITE_TAC[COMPLEX_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k:int. integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
                (\x:real^1. g(drop x) *
                   cexp(--(Cx(&2 * pi) * ii * Cx(drop x * real_of_int k)))) =
              Cx(&0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPEC `\t:real. (g:real->complex) t *
                       cexp(--(Cx(&2 * pi) * ii * Cx(t * real_of_int k)))`
                   AU3_TENT_INTEGRAL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN GEN_TAC THENL
         [MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[INTEGER_REAL_OF_INT]];
        DISCH_THEN(SUBST1_TAC o SYM) THEN
          REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[INTEGER_REAL_OF_INT]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `g:real->complex` PERIODIC_FEJER_CESARO_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `zfold (\k:int. Cx(&0)) = \n:num. vec 0` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; zfold; COMPLEX_VEC_0; COMPLEX_ADD_LID; COND_ID];
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_0; VECTOR_MUL_RZERO] THEN
    REWRITE_TAC[LIM_CONST_EQ; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMPLEX_VEC_0]) in
  let AU3_HAAR_REAL_BRIDGE = prove
   (`!m1:real measure_space.
       haar_measure (ring_additive_group real_ring) euclideanreal m1
       ==> ?c. &0 < c /\
               !w:real->complex.
                 (!x:real. (w --> w x) (atreal x)) /\
                 (!x:real. &1 <= abs x ==> w x = Cx(&0))
                 ==> measure_integrable m1 w /\
                     measure_integral m1 w =
                     Cx c * integral (interval[lift(--(&1)),lift(&1)])
                                     (\x:real^1. w(drop x))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `haar_measure (ring_additive_group real_ring) euclideanreal
        (pushforward_measure drop
          (group_carrier(ring_additive_group real_ring))
          (lebesgue_measure:(real^1)measure_space))`
    ASSUME_TAC THENL
     [ABBREV_TAC `G = group((:real^1),vec 0,(\x:real^1. --x),
                              (\x y:real^1. x + y))` THEN
        SUBGOAL_THEN
         `group_carrier G = (:real^1) /\ group_id G = vec 0 /\
          group_inv G = (\x:real^1. --x) /\
          group_mul G = (\x y:real^1. x + y)`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(fst(EQ_IMP_RULE(ISPEC
           `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
           (CONJUNCT2 group_tybij)))) THEN
          ASM_REWRITE_TAC[IN_UNIV] THEN
          ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
          SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
          ALL_TAC] THEN
        MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
        MAP_EVERY EXISTS_TAC [`G:(real^1)group`;
          `euclidean:(real^1)topology`] THEN
        REPEAT CONJ_TAC THENL
         [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
          REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `lift` THEN
          ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                          RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                          IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                          LIFT_NUM; LIFT_NEG; LIFT_ADD];
          REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
          REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                      CONTINUOUS_MAP_DROP; LIFT_DROP]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group real_ring`; `euclideanreal`;
      `pushforward_measure drop (group_carrier(ring_additive_group real_ring))
         (lebesgue_measure:(real^1)measure_space)`;
      `m1:real measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_REWRITE_TAC[srsi_scr] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x:real^1. (w:real->complex)(drop x)) continuous_on
      (:real^1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      UNDISCH_THEN `!x:real. ((w:real->complex) --> w x) (atreal x)`
       (MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (euclideanreal,euclidean) (w:real->complex)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(w:real->complex) = (\x:real^1. w(drop x)) o lift`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:real->complex) o drop =
      (\x:real^1. if x IN interval[lift(--(&1)),lift(&1)] then w(drop x)
                  else vec 0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_DEF; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `x:real^1` THEN COND_CASES_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (lebesgue_measure:(real^1)measure_space)
        ((w:real->complex) o drop)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_INTEGRABLE_LEBESGUE;
                      ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`drop`; `group_carrier(ring_additive_group real_ring)`;
      `lebesgue_measure:(real^1)measure_space`; `w:real->complex`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; IN_UNIV] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`pushforward_measure drop (group_carrier(ring_additive_group real_ring))
         (lebesgue_measure:(real^1)measure_space)`;
      `m1:real measure_space`; `a:real`; `w:real->complex`] afp_vscale) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      ASM_SMT_TAC[haar_measure; afp_cmeas];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_CMUL] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `measure_integral lebesgue_measure ((w:real->complex) o drop) =
      integral (:real^1) (w o drop)`
    MP_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_LEBESGUE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]]) in
  let AU3_HAAR_TENT_COEFF_ZERO = prove
   (`!m1 g:real->complex.
       haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
       (!x:real. (g --> g x) (atreal x)) /\ (!x:real. g(x + &1) = g x) /\
       (!r:real. integer r
          ==> measure_integral m1
                (\t:real. g t * cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                          Cx(max (&0) (&1 - abs t))) = Cx(&0))
       ==> g(&0) = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AU3_HAAR_REAL_BRIDGE) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC AU3_TENT_COEFF_ZERO THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\t:real. (g:real->complex) t *
               cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
               Cx(max (&0) (&1 - abs t))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `x:real` THENL
       [MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`cexp`; `atreal x`;
                         `\t:real. --(Cx(&2 * pi) * ii * Cx(t * r))`;
                         `--(Cx(&2 * pi) * ii * Cx(x * r))`]
                        LIM_CONTINUOUS_FUNCTION) THEN
          REWRITE_TAC[CONTINUOUS_AT_CEXP] THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
          REWRITE_TAC[LIM_CONST] THEN
          MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
          REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
          REWRITE_TAC[LIM_CONST] THEN
          MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
          REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX];
          MP_TAC(ISPECL [`atreal x`; `\t:real. &0:real`; `\t:real. &1 - abs t`;
                         `&0:real`; `&1 - abs(x:real)`] REALLIM_MAX) THEN
          REWRITE_TAC[REALLIM_CONST] THEN ANTS_TAC THENL
           [MP_TAC(ISPECL [`atreal x`; `\t:real. &1:real`; `\t:real. abs t`;
                           `&1:real`; `abs(x:real)`] REALLIM_SUB) THEN
            REWRITE_TAC[REALLIM_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
            MP_TAC(ISPECL [`atreal x`; `\t:real. t`; `x:real`] REALLIM_ABS) THEN
            REWRITE_TAC[REALLIM_ATREAL_ID];
            REWRITE_TAC[REALLIM_COMPLEX; o_DEF]]];
        DISCH_TAC THEN
        SUBGOAL_THEN `max (&0) (&1 - abs x) = &0:real` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_RZERO]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]) in
  let AU3_SHAPE_HAAR_EXISTS = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl /\ FINITE cpl
       ==> ?m. haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                            (mixed_shape_topology rpl cpl) m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING; RING_ADDITIVE_GROUP_PRODUCT_RING]
    THEN
    X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `\v:I. ring_additive_group real_ring`;
                   `\v:I. euclideanreal`; `\v:I. mr:real measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[srsi_scr] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:(I->real)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`cpl:I->bool`;
                   `\v:I. ring_additive_group complex_ring`;
                   `\v:I. (euclidean:complex topology)`;
                   `\v:I. mc:complex measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:(I->complex)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `prod_measure (m1:(I->real)measure_space)
                             (m2:(I->complex)measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; srsi_scr; SECOND_COUNTABLE_EUCLIDEAN]) in
  let AU3_CONT_COMPACT_INTEGRABLE =
    let au3_l51_l2 = prove
   (`!m (f:A->real) k C.
          measure_measurable m (lift o f) /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> abs(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = &0)
          ==> measure_real_integrable m f /\
              abs(measure_real_integral m f) <= C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `C:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `\x:A. if x IN k then (C:real) else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0; REAL_LE_REFL];
      STRIP_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC) in
    let au3_l3 = prove
   (`!m (f:A->complex) k C.
          measure_measurable m f /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> norm(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = Cx(&0))
          ==> measure_integrable m f /\
              norm(measure_integral m f) <= &2 * C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> measure_real_integrable m (\x:A. (f:A->complex) x$i) /\
              abs(measure_real_integral m (\x. f x$i)) <=
              C * measure_value m k`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC au3_l51_l2 THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\x:A. f x$i) = (\v:complex. lift(v$i)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
        ASM_MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (f:A->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `measure_integral m (f:A->complex)` COMPLEX_NORM_LE_RE_IM) THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `2:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `1:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `1:num` th) THEN MP_TAC(SPEC `2:num` th)) THEN
    REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC) in
    prove
     (`!(top:A topology) (m:A measure_space) (f:A->complex) k.
         radon_measure top m /\ continuous_map (top,euclidean) f /\
         compact_in top k /\
         (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
         ==> measure_integrable m f`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `?B. !x:A. x IN k ==> norm((f:A->complex) x) <= B`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `compact(IMAGE (f:A->complex) k)` MP_TAC THENL
         [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
          MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
          REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `k:A->bool`; `B:real`]
                    au3_l3) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[afp_cmeas];
        ASM_SMT_TAC[radon_measure];
        ASM_MESON_TAC[];
        ASM_SMT_TAC[radon_measure]]) in
  let AU3_SPFU_BASE = prove
   (`!(m:((I->real)#(I->complex))measure_space)
     (h:(I->real)#(I->complex)->complex).
       haar_measure (ring_additive_group (mixed_shape_ring ({}:I->bool) {}))
                    (mixed_shape_topology ({}:I->bool) {}) m /\
       measure_integral m h = Cx(&0)
       ==> h(ring_0 (mixed_shape_ring ({}:I->bool) {})) = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier (mixed_shape_ring ({}:I->bool) {}) =
      {ring_0 (mixed_shape_ring ({}:I->bool) {})}`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                  CARTESIAN_PRODUCT_EMPTY; CROSS_SING; IMAGE_CLAUSES] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN
     `measure_carrier (m:((I->real)#(I->complex))measure_space) =
      {ring_0 (mixed_shape_ring ({}:I->bool) {})}`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (m:((I->real)#(I->complex))measure_space) IN
      measure_finite m`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check
        (fun th -> can (find_term ((=)
          `compact_in:((I->real)#(I->complex))topology->
                      ((I->real)#(I->complex)->bool)->bool`))
          (concl th))) THEN
      MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
      ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE; FINITE_SING; SUBSET_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
                   `h:(I->real)#(I->complex)->complex`;
                   `\x:(I->real)#(I->complex).
                      (h:(I->real)#(I->complex)->complex)
                      (ring_0 (mixed_shape_ring ({}:I->bool) {}))`]
                  MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_SING; TOPSPACE_MIXED_SHAPE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
                   `(h:(I->real)#(I->complex)->complex)
                      (ring_0 (mixed_shape_ring ({}:I->bool) {}))`]
                  MEASURE_INTEGRAL_CONST) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_EQ_0] THEN
    SUBGOAL_THEN
     `~(measure_value (m:((I->real)#(I->complex))measure_space)
         (measure_carrier m) = &0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~measure_null (m:((I->real)#(I->complex))measure_space)
         (group_carrier
           (ring_additive_group (mixed_shape_ring ({}:I->bool) {})))` THEN
      REWRITE_TAC[measure_null; RING_ADDITIVE_GROUP] THEN
      SUBGOAL_THEN
       `ring_carrier (mixed_shape_ring ({}:I->bool) {}) =
        measure_carrier (m:((I->real)#(I->complex))measure_space)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `a ==> ~(a /\ b) ==> ~b`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> REWRITE_TAC[th])]) in
  let au3_cmul = prove
   (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_ADD;
                 CONTINUOUS_MAP_REAL_MUL]) in
  let au3_ccx = prove
   (`!top (w:A->real).
          continuous_map (top,euclideanreal) w
          ==> continuous_map (top,euclidean) (\x. Cx(w x))`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
    SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; ETA_AX]) in
  let AU3_PARAM_INTEGRAL_CONT = prove
   (`!(top:B topology) (m:B measure_space) (G:real->B->complex) (w:B->real)
      (k:B->bool).
       radon_measure top m /\
       continuous_map (prod_topology euclideanreal top,
                       (euclidean:complex topology))
                      (\z. G (FST z) (SND z)) /\
       continuous_map (top,euclideanreal) w /\ compact_in top k /\
       (!y. y IN topspace top /\ ~(y IN k) ==> w y = &0)
       ==> !t0. ((\t. measure_integral m (\y. G t y * Cx(w y))) -->
                 measure_integral m (\y. G t0 y * Cx(w y))) (atreal t0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier m = topspace(top:B topology)` ASSUME_TAC THENL
     [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN topspace top
          ==> continuous_map (euclideanreal,(euclidean:complex topology))
                             (\t. (G:real->B->complex) t y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\t. (G:real->B->complex) t y) =
                    (\z. G (FST z) (SND z)) o (\t:real. (t,y))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology euclideanreal (top:B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. continuous_map (top,(euclidean:complex topology))
                         (\y:B. (G:real->B->complex) t y * Cx((w:B->real) y))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC au3_cmul THEN ASM_SIMP_TAC[au3_ccx] THEN
      REWRITE_TAC[ETA_AX] THEN
      SUBGOAL_THEN `(G:real->B->complex) t =
                    (\z. G (FST z) (SND z)) o (\y:B. (t,y))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology euclideanreal (top:B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t. measure_integrable m
                    (\y:B. (G:real->B->complex) t y * Cx((w:B->real) y))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`top:B topology`; `k:B->bool`] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `t0:real` THEN
    REWRITE_TAC[LIM_ATREAL_AT] THEN ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
    REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY; o_DEF; LIFT_DROP] THEN
    X_GEN_TAC `x:num->real^1` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `limit euclideanreal (\n. drop((x:num->real^1) n)) t0 sequentially`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`sequentially`; `euclidean:(real^1)topology`;
                     `euclideanreal`; `x:num->real^1`; `drop`; `lift t0`]
                    CONTINUOUS_MAP_LIMIT) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_DROP; LIMIT_EUCLIDEAN; o_DEF; LIFT_DROP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?B. &0 < B /\
          !t y. t IN t0 INSERT IMAGE (\n. drop((x:num->real^1) n)) (:num) /\
                y IN k ==> norm((G:real->B->complex) t y) <= B`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `compact(IMAGE (\z. (G:real->B->complex) (FST z) (SND z))
                      ((t0 INSERT IMAGE (\n. drop((x:num->real^1) n)) (:num))
                       CROSS k))`
      MP_TAC THENL
       [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `prod_topology euclideanreal (top:B topology)` THEN
        ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN DISJ2_TAC THEN DISJ2_TAC THEN
        MATCH_MP_TAC COMPACT_IN_SEQUENCE_WITH_LIMIT THEN
        EXISTS_TAC `\n. drop((x:num->real^1) n)` THEN
        ASM_REWRITE_TAC[SUBSET_REFL; TOPSPACE_EUCLIDEANREAL; SUBSET_UNIV];
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; FORALL_PAIR_THM;
          IN_CROSS] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_DOMINATED_CONVERGENCE THEN
    EXISTS_TAC `\y:B. B * abs((w:B->real) y)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`top:B topology`; `m:B measure_space`;
                     `\y:B. Cx(B * abs((w:B->real) y))`; `k:B->bool`]
                    AU3_CONT_COMPACT_INTEGRABLE) THEN
      ASM_SIMP_TAC[REAL_ABS_0; REAL_MUL_RZERO] THEN ANTS_TAC THENL
       [MATCH_MP_TAC au3_ccx THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
        REWRITE_TAC[GSYM RE_DEF; RE_CX] THEN SIMP_TAC[]];
      GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      ASM_CASES_TAC `(y:B) IN k` THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
        SUBGOAL_THEN `(w:B->real) y = &0` SUBST1_TAC THENL
         [ASM_SMT_TAC[]; REAL_ARITH_TAC]];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(ISPECL [`sequentially`; `euclideanreal`;
                     `euclidean:complex topology`;
                     `\n. drop((x:num->real^1) n)`;
                     `\t. (G:real->B->complex) t y`; `t0:real`]
                    CONTINUOUS_MAP_LIMIT) THEN
      ASM_SIMP_TAC[o_DEF; LIMIT_EUCLIDEAN] THEN ASM_SMT_TAC[]]) in
  let au3_qcont = prove
   (`!(s:I->bool) (cpl:I->bool) (a:I).
       continuous_map
        (prod_topology euclideanreal (mixed_shape_topology s cpl),
         mixed_shape_topology (a INSERT s) cpl)
        (\y:real#(I->real)#(I->complex).
            RESTRICTION (a INSERT s)
              (\v. if v = a then FST y else FST(SND y) v),
            SND(SND y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_topology] THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `v:I` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_CASES_TAC `v:I = a` THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
      SUBGOAL_THEN
       `(\y:real#(I->real)#(I->complex). FST(SND y) v) =
        (\x:I->real. x v) o FST o SND`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology s (\v:I. euclideanreal)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `prod_topology (product_topology s (\v:I. euclideanreal))
           (product_topology cpl (\v:I. (euclidean:complex topology)))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_FST];
        MP_TAC(ISPECL [`\v:I. euclideanreal`; `s:I->bool`; `v:I`]
                      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
        ASM_MESON_TAC[IN_INSERT]];
      SUBGOAL_THEN
       `(\y:real#(I->real)#(I->complex). SND(SND y)) = SND o SND`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `prod_topology (product_topology s (\v:I. euclideanreal))
         (product_topology cpl (\v:I. (euclidean:complex topology)))` THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND]]) in
  let au3_cexpc = prove
   (`!top (r:A->real).
       continuous_map (top,euclideanreal) r
       ==> continuous_map (top,(euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii * Cx(r x))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. cexp(--(Cx(&2 * pi) * ii * Cx(r x)))) =
      (\z. cexp(--(Cx(&2 * pi) * ii * z))) o (\x. Cx(r x))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(euclidean:complex topology)` THEN
    ASM_SIMP_TAC[au3_ccx; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    SUBGOAL_THEN
     `(\z. cexp(--(Cx(&2 * pi) * ii * z))) =
      cexp o (\z. --(Cx(&2 * pi) * ii * z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_CONST;
             CONTINUOUS_ON_ID]) in
  let au3_projc = prove
   (`!(rpl:I->bool) (cpl:I->bool) v.
       v IN rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
                          (\x. FST x v)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `(\x:(I->real)#(I->complex). FST x v) = (\f:I->real. f v) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology rpl (\v:I. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:I. euclideanreal`; `rpl:I->bool`; `v:I`]
                  CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]) in
  let au3_econt = prove
   (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,
                           (euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * kk v)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC au3_cexpc THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
    ASM_SIMP_TAC[au3_projc]) in
  let au3_pcont = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
            (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_SIMP_TAC[au3_projc]) in
  let au3_boxc = prove
   (`!(rpl:I->bool).
       compact_in (mixed_shape_topology rpl {})
        (cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex)))`,
    GEN_TAC THEN REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; NOT_IN_EMPTY;
                COMPACT_IN_EUCLIDEANREAL_INTERVAL]) in
  let au3_tent0 = prove
   (`!(rpl:I->bool) x.
       FINITE rpl /\ x IN topspace(mixed_shape_topology rpl {}) /\
       ~(x IN cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
              cartesian_product {} (\v:I. (:complex)))
       ==> product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY; FST; SND;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_DEF; TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  let au3_qcarr = prove
   (`!(s:I->bool) (cpl:I->bool) (a:I) (t:real) (y:(I->real)#(I->complex)).
       y IN ring_carrier(mixed_shape_ring s cpl)
       ==> (RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),SND y)
           IN ring_carrier(mixed_shape_ring (a INSERT s) cpl)`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS; FST; SND;
                IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]) in
  let au3_qper = prove
   (`!(s:I->bool) (a:I) (t:real) (y:(I->real)#(I->complex)).
       (RESTRICTION (a INSERT s)
         (\v. if v = a then t + &1 else FST y v),SND y) =
       (RESTRICTION (a INSERT s)
         (\w. if w = a
              then FST (RESTRICTION (a INSERT s)
                         (\v. if v = a then t else FST y v),SND y) w + &1
              else FST (RESTRICTION (a INSERT s)
                         (\v. if v = a then t else FST y v),SND y) w),
        SND (RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),
             SND y)) /\
       (!v. v IN s /\ ~(a IN s)
            ==> (RESTRICTION (a INSERT s)
                  (\u. if u = a then t
                       else FST (RESTRICTION s (\w. if w = v then FST y w + &1
                                                    else FST y w),SND y) u),
                 SND (RESTRICTION s (\w. if w = v then FST y w + &1
                                         else FST y w),SND y)) =
                (RESTRICTION (a INSERT s)
                  (\w. if w = v
                       then FST (RESTRICTION (a INSERT s)
                                  (\u. if u = a then t else FST y u),SND y) w +
                            &1
                       else FST (RESTRICTION (a INSERT s)
                                  (\u. if u = a then t else FST y u),SND y) w),
                 SND (RESTRICTION (a INSERT s)
                       (\u. if u = a then t else FST y u),SND y)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION;
                                      IN_INSERT; FST; SND] THEN
    X_GEN_TAC `w:I` THEN ASM_CASES_TAC `w:I = a` THEN ASM_REWRITE_TAC[] THEN
    TRY(COND_CASES_TAC THEN ASM_MESON_TAC[]) THEN
    ASM_CASES_TAC `(w:I) IN s` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `w:I = v` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) in
  let au3_q0 = prove
   (`!(s:I->bool) (cpl:I->bool) (a:I).
       (RESTRICTION (a INSERT s)
         (\v. if v = a then &0 else FST(ring_0(mixed_shape_ring s cpl)) v),
        SND(ring_0(mixed_shape_ring s cpl))) =
       ring_0(mixed_shape_ring (a INSERT s) cpl)`,
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                PAIR_EQ; FUN_EQ_THM; RESTRICTION; IN_INSERT; FST; SND] THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `x:I = a` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[]) in
  let au3_qsum = prove
   (`!(s:I->bool) (a:I) (t:real) (r:real) (y:(I->real)#(I->complex))
      (kk:(I->real)#(I->complex)).
       FINITE s /\ ~(a IN s)
       ==> sum (a INSERT s)
            (\v. FST (RESTRICTION (a INSERT s)
                       (\v. if v = a then t else FST y v),SND y) v *
                 FST (RESTRICTION (a INSERT s)
                       (\v. if v = a then r else FST kk v),SND kk) v) =
           t * r + sum s (\v. FST y v * FST kk v) /\
           product (a INSERT s)
            (\v. max (&0) (&1 - abs(FST (RESTRICTION (a INSERT s)
                       (\v. if v = a then t else FST y v),SND y) v))) =
           max (&0) (&1 - abs t) *
           product s (\v. max (&0) (&1 - abs(FST y v)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; FST; RESTRICTION; IN_INSERT] THEN
    CONJ_TAC THEN AP_TERM_TAC THENL
     [MATCH_MP_TAC SUM_EQ; MATCH_MP_TAC PRODUCT_EQ] THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(v:I = a)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[]) in
  let au3_fkint = prove
   (`!(r:I->bool) (m:((I->real)#(I->complex))measure_space)
      (h:(I->real)#(I->complex)->complex) (kk:I->real).
       FINITE r /\ radon_measure (mixed_shape_topology r {}) m /\
       continuous_map (mixed_shape_topology r {},(euclidean:complex topology)) h
       ==> continuous_map (mixed_shape_topology r {},(euclidean:complex
         topology))
            (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum r (\v. FST x v * kk v)))) *
                 Cx(product r (\v. max (&0) (&1 - abs(FST x v))))) /\
           measure_integrable m
            (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum r (\v. FST x v * kk v)))) *
                 Cx(product r (\v. max (&0) (&1 - abs(FST x v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC au3_cmul THEN ASM_SIMP_TAC[au3_econt] THEN
      MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont];
      DISCH_TAC THEN MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`mixed_shape_topology (r:I->bool) {}`;
        `cartesian_product (r:I->bool) (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  let au3_gcont = prove
   (`!(s:I->bool) (a:I) (h:(I->real)#(I->complex)->complex) (kk:I->real).
       FINITE s /\
       continuous_map (mixed_shape_topology (a INSERT s) {},
                       (euclidean:complex topology)) h
       ==> continuous_map (prod_topology euclideanreal
         (mixed_shape_topology s {}),
                           (euclidean:complex topology))
            (\z. h(RESTRICTION (a INSERT s)
                    (\v. if v = a then FST z else FST(SND z) v),SND(SND z)) *
                 cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum s (\v. FST(SND z) v * kk v)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC au3_cmul THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\z:real#(I->real)#(I->complex).
           (h:(I->real)#(I->complex)->complex)
            (RESTRICTION (a INSERT s)
              (\v. if v = a then FST z else FST(SND z) v),SND(SND z))) =
        h o (\z. RESTRICTION (a INSERT s)
                   (\v. if v = a then FST z else FST(SND z) v),SND(SND z))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mixed_shape_topology (a INSERT s) ({}:I->bool)` THEN
      ASM_REWRITE_TAC[au3_qcont];
      SUBGOAL_THEN
       `(\z:real#(I->real)#(I->complex).
           cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum s (\v. FST(SND z) v * (kk:I->real) v))))) =
        (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum s (\v. FST x v * kk v))))) o
        SND`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mixed_shape_topology (s:I->bool) {}` THEN
      ASM_SIMP_TAC[au3_econt; CONTINUOUS_MAP_SND]]) in
  let au3_phicont = prove
   (`!(s:I->bool) (a:I) (h:(I->real)#(I->complex)->complex) (kk:I->real)
      (m2:((I->real)#(I->complex))measure_space).
       FINITE s /\ radon_measure (mixed_shape_topology s {}) m2 /\
       continuous_map (mixed_shape_topology (a INSERT s) {},
                       (euclidean:complex topology)) h
       ==> !t0. ((\t. measure_integral m2
                   (\y. (h(RESTRICTION (a INSERT s)
                            (\v. if v = a then t else FST y v),SND y) *
                         cexp(--(Cx(&2 * pi) * ii *
                                 Cx(sum s (\v. FST y v * kk v))))) *
                        Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))) -->
                 measure_integral m2
                   (\y. (h(RESTRICTION (a INSERT s)
                            (\v. if v = a then t0 else FST y v),SND y) *
                         cexp(--(Cx(&2 * pi) * ii *
                                 Cx(sum s (\v. FST y v * kk v))))) *
                        Cx(product s (\v. max (&0) (&1 - abs(FST y v))))))
                (atreal t0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`mixed_shape_topology (s:I->bool) {}`;
      `m2:((I->real)#(I->complex))measure_space`;
      `\t (y:(I->real)#(I->complex)).
         (h:(I->real)#(I->complex)->complex)
          (RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),SND y) *
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (s:I->bool) (\v. FST y v * (kk:I->real) v))))`;
      `\y:(I->real)#(I->complex).
         product (s:I->bool) (\v. max (&0) (&1 - abs(FST y v)))`;
      `cartesian_product (s:I->bool) (\v. real_interval[--(&1),&1]) CROSS
       cartesian_product {} (\v:I. (:complex))`]
     AU3_PARAM_INTEGRAL_CONT) THEN
    ASM_SIMP_TAC[au3_gcont; au3_pcont; au3_boxc; au3_tent0] THEN
    TRY(ANTS_TAC THENL [ASM_MESON_TAC[au3_tent0]; ALL_TAC]) THEN
    SIMP_TAC[]) in
  let au3_cxcancel = prove
   (`!c (x:complex) y. &0 < c /\ x = y ==> Cx c * x = Cx(&0) ==> y = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE;
      CX_INJ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]) in
  let au3_ieq = prove
   (`!m (f:A->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  let au3_slint = prove
   (`!(s:I->bool) (a:I) (h:(I->real)#(I->complex)->complex) (kk:I->real)
      (m2:((I->real)#(I->complex))measure_space) t.
       FINITE s /\ radon_measure (mixed_shape_topology s {}) m2 /\
       continuous_map (mixed_shape_topology (a INSERT s) {},
                       (euclidean:complex topology)) h
       ==> measure_integrable m2
            (\y. (h(RESTRICTION (a INSERT s)
                     (\v. if v = a then t else FST y v),SND y) *
                  cexp(--(Cx(&2 * pi) * ii *
                          Cx(sum s (\v. FST y v * kk v))))) *
                 Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC
     [`mixed_shape_topology (s:I->bool) {}`;
      `cartesian_product (s:I->bool) (\v. real_interval[--(&1),&1]) CROSS
       cartesian_product {} (\v:I. (:complex))`] THEN
    ASM_REWRITE_TAC[au3_boxc] THEN CONJ_TAC THENL
     [MATCH_MP_TAC au3_cmul THEN
      ASM_SIMP_TAC[au3_ccx; au3_pcont] THEN
      MP_TAC(ISPECL [`s:I->bool`; `a:I`; `h:(I->real)#(I->complex)->complex`;
                     `kk:I->real`] au3_gcont) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE o CONJ
       (ISPECL [`mixed_shape_topology (s:I->bool) {}`; `t:real`]
         (prove(`!top (t:real). continuous_map
           (top,prod_topology euclideanreal top)
                      (\y:B. (t,y))`,
           REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID;
                       CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
                         IN_UNIV])))) THEN
      REWRITE_TAC[o_DEF; FST; SND];
      X_GEN_TAC `y:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`s:I->bool`; `y:(I->real)#(I->complex)`] au3_tent0) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  let au3_fq = prove
   (`!(s:I->bool) (a:I) (h:(I->real)#(I->complex)->complex) t r
      (y:(I->real)#(I->complex)) (k:(I->real)#(I->complex)).
       FINITE s /\ ~(a IN s)
       ==> h(RESTRICTION (a INSERT s)
         (\v. if v = a then t else FST y v),SND y) *
           cexp(--(Cx(&2 * pi) * ii *
              Cx(sum (a INSERT s)
                  (\v. FST (RESTRICTION (a INSERT s)
                             (\v. if v = a then t else FST y v),SND y) v *
                       FST (RESTRICTION (a INSERT s)
                             (\v. if v = a then r else FST k v),SND k) v)))) *
           Cx(product (a INSERT s)
               (\v. max (&0) (&1 - abs(FST (RESTRICTION (a INSERT s)
                        (\v. if v = a then t else FST y v),SND y) v)))) =
           (cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
            Cx(max (&0) (&1 - abs t))) *
           ((h(RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),
               SND y) *
             cexp(--(Cx(&2 * pi) * ii * Cx(sum s (\v. FST y v * FST k v))))) *
            Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP au3_qsum th]) THEN
    REWRITE_TAC[CX_ADD; COMPLEX_RING
     `--(c * ii * (x + y)) = --(c * ii * x) + --(c * ii * y)`; CEXP_ADD] THEN
    REWRITE_TAC[CX_MUL] THEN REWRITE_TAC[COMPLEX_MUL_AC]) in
  let au3_phicoef = prove
   (`!(s:I->bool) (a:I) (m:((I->real)#(I->complex))measure_space)
      (m1:real measure_space) (m2:((I->real)#(I->complex))measure_space)
      (h:(I->real)#(I->complex)->complex) (k:(I->real)#(I->complex)) c.
       FINITE s /\ ~(a IN s) /\ &0 < c /\
       haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
       radon_measure (mixed_shape_topology s {}) m2 /\
       radon_measure (mixed_shape_topology (a INSERT s) {}) m /\
       continuous_map (mixed_shape_topology (a INSERT s) {},
                       (euclidean:complex topology)) h /\
       (!p1 p2. (p1,p2) IN ring_carrier(mixed_shape_ring (a INSERT s) {})
                ==> h(RESTRICTION (a INSERT s)
                       (\w. if w = a then p1 w + &1 else p1 w),p2) = h(p1,p2))
                         /\
       (!f. continuous_map (mixed_shape_topology (a INSERT s) {},
                            (euclidean:complex topology)) f /\
            measure_integrable m f
            ==> measure_integral m f =
                Cx c * measure_integral m1
                 (\t. measure_integral m2
                       (\y. f(RESTRICTION (a INSERT s)
                               (\v. if v = a then t else FST y v),SND y)))) /\
       (!kk. kk IN ring_carrier(mixed_shape_ring (a INSERT s) {}) /\
             (!v. v IN a INSERT s ==> integer(FST kk v))
             ==> measure_integral m
                  (\x. h x *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum (a INSERT s) (\v. FST x v * FST kk v)))) *
                       Cx(product (a INSERT s)
                           (\v. max (&0) (&1 - abs(FST x v))))) = Cx(&0)) /\
       k IN ring_carrier(mixed_shape_ring s {}) /\
       (!v. v IN s ==> integer(FST k v))
       ==> measure_integral m2
            (\y. (h(RESTRICTION (a INSERT s)
                     (\v. if v = a then &0 else FST y v),SND y) *
                  cexp(--(Cx(&2 * pi) * ii *
                          Cx(sum s (\v. FST y v * FST k v))))) *
                 Cx(product s (\v. max (&0) (&1 - abs(FST y v))))) = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier m2 = ring_carrier(mixed_shape_ring (s:I->bool) {})`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[radon_measure; TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m1:real measure_space`;
      `\t. measure_integral (m2:((I->real)#(I->complex))measure_space)
            (\y. ((h:(I->real)#(I->complex)->complex)
                   (RESTRICTION (a INSERT s)
                     (\v. if v = a then t else FST y v),SND y) *
                  cexp(--(Cx(&2 * pi) * ii *
                          Cx(sum (s:I->bool)
                               (\v. FST y v *
                                    FST (k:(I->real)#(I->complex)) v))))) *
                 Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))`]
     AU3_HAAR_TENT_COEFF_ZERO) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC au3_phicont THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:real` THEN MATCH_MP_TAC au3_ieq THEN
      X_GEN_TAC `y:(I->real)#(I->complex)` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[CONJUNCT1(SPEC_ALL au3_qper)] THEN
      SUBGOAL_THEN
       `(RESTRICTION (a INSERT s)
          (\v. if v = a then t else FST (y:(I->real)#(I->complex)) v),SND y)
        IN ring_carrier(mixed_shape_ring (a INSERT s) {})`
      MP_TAC THENL [ASM_SIMP_TAC[au3_qcarr]; ALL_TAC] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(fun ph -> SUBST1_TAC(MATCH_MP ph th)))
        THEN
      REWRITE_TAC[];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `(RESTRICTION (a INSERT s)
          (\v. if v = a then r else FST (k:(I->real)#(I->complex)) v),SND k)` o
       check (can (find_term ((=) `integer`)) o concl)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[au3_qcarr] THEN REWRITE_TAC[RESTRICTION; FST;
         IN_INSERT] THEN
        X_GEN_TAC `v:I` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let f = rand(lhs(concl th)) in
        MP_TAC th THEN
        FIRST_X_ASSUM(MP_TAC o SPEC f o
          check (can (find_term ((=) `Cx c`)) o concl))) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC au3_fkint THEN ASM_REWRITE_TAC[FINITE_INSERT];
         ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC au3_cxcancel THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC au3_ieq THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `FINITE (s:I->bool) /\ ~((a:I) IN s)`
       (fun th -> REWRITE_TAC[REWRITE_RULE[] (MATCH_MP au3_fq th)]) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL; au3_slint] THEN
      REWRITE_TAC[COMPLEX_MUL_AC]]) in
  let au3_spfu_step = prove
   (`!(a:I) (s:I->bool).
       FINITE s /\ ~(a IN s) /\
       (!(m:((I->real)#(I->complex))measure_space)
         (h:(I->real)#(I->complex)->complex).
        haar_measure (ring_additive_group(mixed_shape_ring s {}))
                     (mixed_shape_topology s {}) m /\
        continuous_map (mixed_shape_topology s {},
                        (euclidean:complex topology)) h /\
        (!x v. x IN ring_carrier(mixed_shape_ring s {}) /\ v IN s
               ==> h(RESTRICTION s
                      (\w. if w = v then FST x w + &1 else FST x w),
                     SND x) = h x) /\
        (!k. k IN ring_carrier(mixed_shape_ring s {}) /\
             (!v. v IN s ==> integer(FST k v))
             ==> measure_integral m
                  (\x. h x *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum s (\v. FST x v * FST k v)))) *
                       Cx(product s (\v. max (&0) (&1 - abs(FST x v))))) =
                 Cx(&0))
        ==> h(ring_0(mixed_shape_ring s {})) = Cx(&0))
       ==> (!(m:((I->real)#(I->complex))measure_space)
         (h:(I->real)#(I->complex)->complex).
        haar_measure (ring_additive_group(mixed_shape_ring (a INSERT s) {}))
                     (mixed_shape_topology (a INSERT s) {}) m /\
        continuous_map (mixed_shape_topology (a INSERT s) {},
                        (euclidean:complex topology)) h /\
        (!x v. x IN ring_carrier(mixed_shape_ring (a INSERT s) {}) /\ v IN
          (a INSERT s)
               ==> h(RESTRICTION (a INSERT s)
                      (\w. if w = v then FST x w + &1 else FST x w),
                     SND x) = h x) /\
        (!k. k IN ring_carrier(mixed_shape_ring (a INSERT s) {}) /\
             (!v. v IN (a INSERT s) ==> integer(FST k v))
             ==> measure_integral m
                  (\x. h x *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum (a INSERT s) (\v. FST x v * FST k v)))) *
                       Cx(product (a INSERT s) (\v. max (&0)
                         (&1 - abs(FST x v))))) =
                 Cx(&0))
        ==> h(ring_0(mixed_shape_ring (a INSERT s) {})) = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:((I->real)#(I->complex))measure_space`;
                         `h:(I->real)#(I->complex)->complex`] THEN
    STRIP_TAC THEN
    X_CHOOSE_TAC `m1:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    MP_TAC(ISPECL [`s:I->bool`; `{}:I->bool`] AU3_SHAPE_HAAR_EXISTS) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `m2:((I->real)#(I->complex))measure_space`) THEN
    SUBGOAL_THEN
     `radon_measure (mixed_shape_topology (s:I->bool) {}) m2 /\
      radon_measure (mixed_shape_topology ((a:I) INSERT s) {}) m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(a:I) INSERT s`; `{}:I->bool`; `a:I`;
                   `m:((I->real)#(I->complex))measure_space`;
                   `m1:real measure_space`;
                   `m2:((I->real)#(I->complex))measure_space`]
                  SHAPE_REAL_SPLIT_INTEGRAL) THEN
    SUBGOAL_THEN `((a:I) INSERT s) DELETE a = s`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m2:((I->real)#(I->complex))measure_space`;
      `\y:(I->real)#(I->complex).
         (h:(I->real)#(I->complex)->complex)
          (RESTRICTION ((a:I) INSERT s) (\v. if v = a then &0 else FST y v),
           SND y)`]) THEN
    REWRITE_TAC[au3_q0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\y:(I->real)#(I->complex).
           (h:(I->real)#(I->complex)->complex)
            (RESTRICTION ((a:I) INSERT s) (\v. if v = a then &0 else FST y v),
             SND y)) =
        h o (\z. RESTRICTION (a INSERT s)
                  (\v. if v = a then FST z else FST(SND z) v),SND(SND z)) o
            (\y. (&0,y))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mixed_shape_topology ((a:I) INSERT s) {}` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology euclideanreal (mixed_shape_topology
        (s:I->bool) {})` THEN
      REWRITE_TAC[au3_qcont] THEN
      REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      MAP_EVERY X_GEN_TAC [`y:(I->real)#(I->complex)`; `v:I`] THEN
      STRIP_TAC THEN
      MP_TAC(REWRITE_RULE[] (SPECL [`s:I->bool`; `a:I`; `&0:real`;
                                    `y:(I->real)#(I->complex)`] au3_qper)) THEN
      DISCH_THEN(MP_TAC o SPEC `v:I` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FORALL_PAIR_THM]) THEN
      ASM_SIMP_TAC[au3_qcarr; IN_INSERT];
      X_GEN_TAC `k:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`s:I->bool`; `a:I`;
                     `m:((I->real)#(I->complex))measure_space`;
                     `m1:real measure_space`;
                     `m2:((I->real)#(I->complex))measure_space`;
                     `h:(I->real)#(I->complex)->complex`;
                     `k:(I->real)#(I->complex)`; `c:real`] au3_phicoef) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`(p1:I->real,p2:I->complex)`;
            `a:I`]) THEN
          ASM_REWRITE_TAC[IN_INSERT];
          ASM_SIMP_TAC[]];
        REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN SIMP_TAC[]]]) in
  prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
     (h:(I->real)#(I->complex)->complex).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) h /\
       (!x v. x IN ring_carrier(mixed_shape_ring rpl {}) /\ v IN rpl
              ==> h(RESTRICTION rpl
                     (\w. if w = v then FST x w + &1 else FST x w),
                    SND x) = h x) /\
       (!k. k IN ring_carrier(mixed_shape_ring rpl {}) /\
            (!v. v IN rpl ==> integer(FST k v))
            ==> measure_integral m
                 (\x. h x *
                      cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum rpl (\v. FST x v * FST k v)))) *
                      Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
                Cx(&0))
       ==> h(ring_0(mixed_shape_ring rpl {})) = Cx(&0)`,
    SUBGOAL_THEN
     `!rpl:I->bool. FINITE rpl ==> (!(m:((I->real)#(I->complex))measure_space)
             (h:(I->real)#(I->complex)->complex).
            haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                         (mixed_shape_topology rpl {}) m /\
            continuous_map (mixed_shape_topology rpl {},
                            (euclidean:complex topology)) h /\
            (!x v. x IN ring_carrier(mixed_shape_ring rpl {}) /\ v IN rpl
                   ==> h(RESTRICTION rpl
                          (\w. if w = v then FST x w + &1 else FST x w),
                         SND x) = h x) /\
            (!k. k IN ring_carrier(mixed_shape_ring rpl {}) /\
                 (!v. v IN rpl ==> integer(FST k v))
                 ==> measure_integral m
                      (\x. h x *
                           cexp(--(Cx(&2 * pi) * ii *
                                   Cx(sum rpl (\v. FST x v * FST k v)))) *
                           Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
                     Cx(&0))
            ==> h(ring_0(mixed_shape_ring rpl {})) = Cx(&0))`
    (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN
               FIRST_ASSUM(MP_TAC o MATCH_MP th) THEN
               DISCH_THEN(MP_TAC o SPECL
                [`m:((I->real)#(I->complex))measure_space`;
                 `h:(I->real)#(I->complex)->complex`]) THEN
               ANTS_TAC THENL
                [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                 FIRST_ASSUM ACCEPT_TAC;
                 SIMP_TAC[]]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC AU3_SPFU_BASE THEN
      EXISTS_TAC `m:((I->real)#(I->complex))measure_space` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_0(mixed_shape_ring
        ({}:I->bool) {})`) THEN
      REWRITE_TAC[RING_0; NOT_IN_EMPTY; SUM_CLAUSES; PRODUCT_CLAUSES;
                  COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0; COMPLEX_MUL_RID;
                  ETA_AX];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC au3_spfu_step THEN
      ASM_REWRITE_TAC[] THEN TRY(FIRST_ASSUM ACCEPT_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* Periodization of a decaying function on the real shape ring.              *)
(* For finite rpl, f continuous on the shape ring of rpl and {} with         *)
(* norm(f x) <= C * product(1 / (1 + abs x_v)^2), the periodization          *)
(* F x = family_sum over the integer points n of f(x + n) is defined         *)
(* everywhere (SHAPE_PERIODIZATION_USUMMABLE), 1-periodic in every real      *)
(* coordinate (SHAPE_PERIODIZATION_PERIODIC) and continuous                  *)
(* (SHAPE_PERIODIZATION_CONTINUOUS); for a Haar measure m and an integer     *)
(* point k its Fourier coefficient with the tent weight is the Fourier       *)
(* transform of f at k (SHAPE_PERIODIZATION_FOURIER_COEFF: the tent sums     *)
(* over the integer translates form a partition of unity).                   *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_SUM_CARTESIAN_PRODUCT =
  let AU3_CART_INSERT_IMAGE = prove
   (`!a k (s:K->A->bool).
          ~(a IN k)
          ==> cartesian_product (a INSERT k) s =
              IMAGE (\(u,x). \i. if i = a then u else x i)
                    {u,x | u IN s a /\ x IN cartesian_product k s}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; cartesian_product; IN_ELIM_THM;
                EXTENSIONAL; IN_INSERT] THEN
    X_GEN_TAC `y:K->A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(y:K->A) a`;
       `\i. if i = a then ARB else (y:K->A) i`]
      THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[];
        X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
        X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_MESON_TAC[]];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:A`; `x:K->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[]]) in
  prove
   (`!k (s:K->A->bool) (f:K->A->real).
          FINITE k /\ (!i. i IN k ==> FINITE(s i))
          ==> product k (\i. sum (s i) (f i)) =
              sum (cartesian_product k s) (\x. product k (\i. f i (x i)))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_CLAUSES; CARTESIAN_PRODUCT_EMPTY; SUM_SING];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES; AU3_CART_INSERT_IMAGE] THEN
    SUBGOAL_THEN `FINITE(cartesian_product k (s:K->A->bool))` ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `k:K->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FUN_EQ_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:A`; `x:K->A`; `v:A`; `z:K->A`] THEN
      REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `a:K`) THEN REWRITE_TAC[];
        MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
        MAP_EVERY EXISTS_TAC [`k:K->bool`; `s:K->A->bool`] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MP_TAC(ISPECL
     [`(s:K->A->bool) a`; `\u:A. cartesian_product k (s:K->A->bool)`;
      `\u:A x:K->A. (f:K->A->real) a u * product k (\i. f i (x i))`]
     SUM_SUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `x:K->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[]);;

let SHAPE_RING_REPLACE_REAL_IN = prove
 (`!(rpl:I->bool) (x:(I->real)#(I->complex)) (g:I->real).
     x IN ring_carrier(mixed_shape_ring rpl {})
     ==> (RESTRICTION rpl g, SND x) IN ring_carrier(mixed_shape_ring rpl {})`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
              IN_CROSS; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV;
           REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let SHAPE_DECAY_PRODUCT_RESTRICTION = prove
 (`!(s:I->bool) (g:I->real).
     product s (\v. inv((&1 + abs(RESTRICTION s g v)) pow 2)) =
     product s (\v. inv((&1 + abs(g v)) pow 2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION]);;

let SUM_CARTESIAN_PRODUCT_PRODUCT_LE = prove
 (`!(k:I->bool) (w:I->int->real) (B:I->real) (tt:(I->int)->bool).
     FINITE k /\
     (!v i. v IN k ==> &0 <= w v i) /\
     (!v u. v IN k /\ FINITE u ==> sum u (w v) <= B v) /\
     FINITE tt /\ tt SUBSET cartesian_product k (\v. (:int))
     ==> sum tt (\n. product k (\v. w v (n v))) <= product k B`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (cartesian_product k (\v. IMAGE (\n:I->int. n v) tt))
        (\n. product k (\v. (w:I->int->real) v (n v)))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `k:I->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    UNDISCH_TAC `(tt:(I->int)->bool) SUBSET cartesian_product k (\v. (:int))`
        THEN
    REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_SIMP_TAC[]];
   MP_TAC(ISPECL [`k:I->bool`; `\v. IMAGE (\n:I->int. n v) tt`;
                  `w:I->int->real`] PRODUCT_SUM_CARTESIAN_PRODUCT) THEN
   ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `v:I` THEN DISCH_TAC THEN
   ASM_SIMP_TAC[FINITE_IMAGE; SUM_POS_LE]]);;

let SHAPE_TRANSLATION_CONTINUOUS_MAP = prove
 (`!(rpl:I->bool) (c:I->real).
     continuous_map (mixed_shape_topology rpl {},mixed_shape_topology rpl {})
       (\x:(I->real)#(I->complex). (RESTRICTION rpl (\v. FST x v + c v),
                                    SND x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN
  REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `v:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  SUBGOAL_THEN `(\x:(I->real)#(I->complex). FST x v) = (\y:I->real. y v) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `product_topology rpl (\v:I. euclideanreal)` THEN
  REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
  MP_TAC(ISPECL [`\v:I. euclideanreal`; `rpl:I->bool`; `v:I`]
    CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[]);;

let REAL_DECAY_SHIFT_LE = prove
 (`!t i N:real.
     abs t <= N
     ==> inv((&1 + abs(t + i)) pow 2) <=
         (&1 + N) pow 2 * inv((&1 + abs i) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 + abs i <= (&1 + (N:real)) * (&1 + abs(t + i))` ASSUME_TAC
      THENL
  [SUBGOAL_THEN `&0 <= (N:real) * abs(t + i)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
   ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + N) pow 2 * inv((&1 + abs i) pow 2) =
                inv(((&1 + abs i) / (&1 + N)) pow 2)` SUBST1_TAC THENL
  [MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) /\ ~((b:real) = &0)
                 ==> b pow 2 * inv(a pow 2) = inv((a / b) pow 2)`) THEN
   ASM_REAL_ARITH_TAC;
   ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
  [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_DIV THEN
   ASM_REAL_ARITH_TAC;
   MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < &1 + (N:real)` ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LDIV_EQ]] THEN
    ASM_REAL_ARITH_TAC]]);;

let SHAPE_DECAY_PRODUCT_USUMMABLE =
  let AU3_ABS_ONE_ABS = REAL_ARITH `!z:real. abs(&1 + abs z) = &1 + abs z` in
  prove
   (`!(rpl:I->bool) (A:real) (kk:real).
       FINITE rpl /\ &0 <= A /\ &0 <= kk
       ==> family_summable (cartesian_product rpl (\v:I. (:int)))
             (\n. Cx(A * product rpl
                           (\v. kk * inv((&1 + abs(real_of_int(n v))) pow
                               2))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC USUMMABLE_INT_DECAY2 THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV; COMPLEX_NORM_CX;
                REAL_ABS_INV;
                REAL_ABS_POW; AU3_ABS_ONE_ABS] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    EXISTS_TAC `A * product rpl (\v:I. kk * b)` THEN
    X_GEN_TAC `tt:(I->int)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n:I->int. &0 <= product rpl
                  (\v. kk * inv((&1 + abs(real_of_int(n v))) pow 2))`
    ASSUME_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`rpl:I->bool`;
      `\v:I (i:int). kk * inv((&1 + abs(real_of_int i)) pow 2)`;
      `\v:I. (kk:real) * (b:real)`; `tt:(I->int)->bool`]
          SUM_CARTESIAN_PRODUCT_PRODUCT_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
     REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]]);;

let SHAPE_PERIODIZATION_PERIODIC = prove
 (`!(rpl:I->bool) (f:(I->real)#(I->complex)->complex)
   (x:(I->real)#(I->complex)) (w:I).
     w IN rpl
     ==> family_sum (cartesian_product rpl (\v:I. (:int)))
           (\n. f(RESTRICTION rpl
                   (\v. (if v = w then FST x v + &1 else FST x v) +
                        real_of_int(n v)),
                  SND x)) =
         family_sum (cartesian_product rpl (\v:I. (:int)))
           (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                  SND x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\n:I->int. RESTRICTION rpl (\v. if v = w then n v + &1 else n v))
          (cartesian_product rpl (\v:I. (:int))) =
    cartesian_product rpl (\v:I. (:int))`
  ASSUME_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
               IN_ELIM_THM; IN_UNIV] THEN
   X_GEN_TAC `b:I->int` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:I->int` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION];
    DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION rpl (\v. if v = w then (b:I->int) v - &1
                                     else b v)` THEN
    SIMP_TAC[RESTRICTION; FUN_EQ_THM] THEN
    X_GEN_TAC `u:I` THEN ASM_CASES_TAC `(u:I) IN rpl` THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        INT_ARITH_TAC];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n:I->int. RESTRICTION rpl (\v. if v = w then n v + &1 else n v)`;
    `cartesian_product rpl (\v:I. (:int))`;
    `\n:I->int. (f:(I->real)#(I->complex)->complex)
        (RESTRICTION rpl (\v. FST (x:(I->real)#(I->complex)) v +
                              real_of_int(n v)), SND x)`]
   FAMILY_SUM_REINDEX) THEN
  ANTS_TAC THENL
  [MAP_EVERY X_GEN_TAC [`a:I->int`; `b:I->int`] THEN
   REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM; IN_UNIV] THEN
   REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN STRIP_TAC THEN
   X_GEN_TAC `u:I` THEN FIRST_X_ASSUM(MP_TAC o SPEC `u:I`) THEN
   ASM_CASES_TAC `(u:I) IN rpl` THEN ASM_SIMP_TAC[] THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
   ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `n:I->int` THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `u:I` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[int_add_th; int_of_num_th] THEN REAL_ARITH_TAC);;

let SHAPE_PERIODIZATION_USUMMABLE =
  let AU3_ABS_ONE_ABS = REAL_ARITH `!z:real. abs(&1 + abs z) = &1 + abs z` in
  prove
   (`!(rpl:I->bool) (f:(I->real)#(I->complex)->complex) (C:real).
       FINITE rpl /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> !x. x IN ring_carrier(mixed_shape_ring rpl {})
               ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                            SND x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!t:real. ?b. !u. FINITE u
                ==> sum u (\i:int. inv((&1 + abs(t + real_of_int i)) pow 2))
                    <= b`
    MP_TAC THENL
    [X_GEN_TAC `t:real` THEN
     MP_TAC(ISPECL [`\y:real. Cx(inv((&1 + abs y) pow 2))`; `&1:real`]
       LINE_PERIODIZATION_USUMMABLE) THEN
     REWRITE_TAC[COMPLEX_NORM_CX; REAL_MUL_LID; REAL_ABS_INV; REAL_ABS_POW;
                 AU3_ABS_ONE_ABS; REAL_LE_REFL] THEN
     DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
     REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV; COMPLEX_NORM_CX;
                 REAL_ABS_INV;
                 REAL_ABS_POW; AU3_ABS_ONE_ABS];
     REWRITE_TAC[SKOLEM_THM] THEN
     DISCH_THEN(X_CHOOSE_TAC `bb:real->real`)] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    EXISTS_TAC `abs C * product rpl (\v. bb(FST (x:(I->real)#(I->complex)) v))`
        THEN
    X_GEN_TAC `tt:(I->int)->bool` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum tt (\n:I->int. abs C *
         product rpl (\v. inv((&1 + abs(FST (x:(I->real)#(I->complex)) v +
                                        real_of_int(n v))) pow 2)))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `n:I->int` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC
      `(RESTRICTION rpl (\v. FST (x:(I->real)#(I->complex)) v +
                             real_of_int((n:I->int) v)), SND x)`) THEN
     ASM_SIMP_TAC[SHAPE_RING_REPLACE_REAL_IN; SHAPE_DECAY_PRODUCT_RESTRICTION]
         THEN
     MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> (n:real) <= x ==> n <= y`) THEN
     MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
     REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
     REWRITE_TAC[REAL_ABS_POS] THEN
     MP_TAC(ISPECL
      [`rpl:I->bool`;
       `\v (i:int). inv((&1 + abs(FST (x:(I->real)#(I->complex)) v +
                                   real_of_int i)) pow 2)`;
       `\v. bb(FST (x:(I->real)#(I->complex)) v):real`;
       `tt:(I->int)->bool`] SUM_CARTESIAN_PRODUCT_PRODUCT_LE) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
     MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]);;

let SHAPE_PERIODIZATION_CONTINUOUS =
  let AU3_CONT_MAP_LOCAL = prove
   (`!(top:A topology) (top':B topology) (f:A->B).
       (!x. x IN topspace top
            ==> ?u. open_in top u /\ x IN u /\
                    continuous_map (subtopology top u,top') f)
       ==> continuous_map (top,top') f`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC CONTINUOUS_MAP_LOCALLY) in
  let AU3_USUM_MTEST = prove
   (`!(L:B->bool) (g:A->B->complex) (G:B->real) (S:A->bool).
       family_summable L (\n. Cx(G n)) /\
       (!x n. x IN S /\ n IN L ==> norm(g x n) <= G n)
       ==> !e. &0 < e
               ==> ?t. FINITE t /\ t SUBSET L /\
                       !x. x IN S
                           ==> norm(vsum t (g x) - family_sum L (g x)) <= e`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
    REWRITE_TAC[family_sums] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `family_summable L ((g:A->B->complex) x)` ASSUME_TAC THENL
    [UNDISCH_TAC `family_summable L (\n. Cx((G:B->real) n))` THEN
     REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
     X_GEN_TAC `b:real` THEN MATCH_MP_TAC MONO_FORALL THEN
     X_GEN_TAC `u:B->bool` THEN
     DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> y <= b ==> x <= b`) THEN
     MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
     X_GEN_TAC `n:B` THEN DISCH_TAC THEN
     TRANS_TAC REAL_LE_TRANS `(G:B->real) n` THEN
     CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; REAL_ARITH_TAC];
     ALL_TAC] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist] THEN
    MP_TAC(ISPECL [`L:B->bool`; `(g:A->B->complex) x`;
                   `family_sum L ((g:A->B->complex) x)`; `t:B->bool`;
                   `vsum t ((g:A->B->complex) x)`; `e:real`]
                   FAMILY_SUMS_DIST_LE) THEN
    ASM_SIMP_TAC[USUMS_USUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
    TRANS_TAC REAL_LE_TRANS `sum (u DIFF t) (G:B->real)` THEN CONJ_TAC THENL
    [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
     ASM_SMT_TAC[IN_DIFF; SUBSET];
     ASM_SIMP_TAC[SUM_DIFF] THEN
     FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `u:B->bool` th) THEN
                             MP_TAC(SPEC `t:B->bool` th)) THEN
     ASM_REWRITE_TAC[SUBSET_REFL; VSUM_CX; dist] THEN
     SUBGOAL_THEN `sum u (G:B->real) - sum t G <=
                   norm(Cx(sum u G) - Cx(sum t G))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      CONV_TAC NORM_ARITH]]) in
  let AU3_SHAPE_COORD_CONT = prove
   (`!(rpl:I->bool) (cpl:I->bool) (v:I).
       v IN rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
             (\x:(I->real)#(I->complex). FST x v)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN `(\x:(I->real)#(I->complex). FST x v) = (\y:I->real. y v) o
        FST`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology rpl (\v:I. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:I. euclideanreal`; `rpl:I->bool`; `v:I`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(rpl:I->bool) (f:(I->real)#(I->complex)->complex) (C:real).
       FINITE rpl /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> continuous_map (mixed_shape_topology rpl {},
                           (euclidean:complex topology))
            (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                   (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                          SND x)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC AU3_CONT_MAP_LOCAL THEN
    X_GEN_TAC `x0:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    ABBREV_TAC
     `N = sum rpl (\v. abs(FST (x0:(I->real)#(I->complex)) v)) + &1` THEN
    ABBREV_TAC
     `U = {x | x IN topspace(mixed_shape_topology rpl {}) /\
               sum rpl (\v. abs(FST (x:(I->real)#(I->complex)) v)) < N}` THEN
    EXISTS_TAC `U:(I->real)#(I->complex)->bool` THEN
    SUBGOAL_THEN
     `!x:(I->real)#(I->complex) v. x IN U /\ v IN rpl ==> abs(FST x v) <= N`
    ASSUME_TAC THENL
    [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
     MP_TAC(ISPECL [`\v. abs(FST (x:(I->real)#(I->complex)) v)`; `N:real`;
                    `rpl:I->bool`] SUM_POS_BOUND) THEN
     ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
     ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (N:real)` ASSUME_TAC THENL
    [EXPAND_TAC "N" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= x +
        &1`) THEN
     MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS];
     ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
    [SUBGOAL_THEN
      `continuous_map (mixed_shape_topology rpl {},euclideanreal)
         (\x:(I->real)#(I->complex). sum rpl (\v. abs(FST x v)))`
     MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
      ASM_SIMP_TAC[AU3_SHAPE_COORD_CONT];
      REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LTE] THEN
      DISCH_THEN(MP_TAC o SPEC `N:real` o CONJUNCT1) THEN
      EXPAND_TAC "U" THEN REWRITE_TAC[]];
     EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
     EXPAND_TAC "N" THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`cartesian_product rpl (\v:I. (:int))`;
      `\x:(I->real)#(I->complex) n:I->int.
         (f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)`;
      `\n:I->int. abs C * product rpl
          (\v:I. (&1 + N) pow 2 * inv((&1 + abs(real_of_int(n v))) pow 2))`;
      `U:(I->real)#(I->complex)->bool`] AU3_USUM_MTEST) THEN
    ANTS_TAC THENL
    [BETA_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SHAPE_DECAY_PRODUCT_USUMMABLE THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_POW_LE; REAL_ARITH `&0 <= (N:real) ==> &0
          <= &1 + N`];
      ALL_TAC] THEN
     MAP_EVERY X_GEN_TAC [`x:(I->real)#(I->complex)`; `n:I->int`] THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `(x:(I->real)#(I->complex)) IN ring_carrier(mixed_shape_ring
         rpl {})`
     ASSUME_TAC THENL
     [UNDISCH_TAC `(x:(I->real)#(I->complex)) IN U` THEN EXPAND_TAC "U" THEN
      SIMP_TAC[IN_ELIM_THM; TOPSPACE_MIXED_SHAPE];
      ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC
      `(RESTRICTION rpl (\v. FST (x:(I->real)#(I->complex)) v +
                             real_of_int((n:I->int) v)), SND x)` o
      check (free_in `C:real` o concl)) THEN
     ASM_SIMP_TAC[SHAPE_RING_REPLACE_REAL_IN; SHAPE_DECAY_PRODUCT_RESTRICTION]
         THEN
     MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> n <= y ==> n <= z`) THEN
     TRANS_TAC REAL_LE_TRANS
      `abs C * product rpl (\v. inv((&1 + abs(FST (x:(I->real)#(I->complex)) v +
                                        real_of_int((n:I->int) v))) pow 2))`
                                            THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
      [REAL_ARITH_TAC;
       MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
       REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
       MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:I` THEN DISCH_TAC THEN CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
       REAL_ARITH_TAC;
       MATCH_MP_TAC REAL_DECAY_SHIFT_LE THEN ASM_SMT_TAC[]]];
     ALL_TAC] THEN
    DISCH_THEN(MP_TAC o GEN `M:num` o SPEC `inv(&M + &1:real)`) THEN
    REWRITE_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &M + &1:real`] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `tt:num->(I->int)->bool`) THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC] THEN
    MATCH_MP_TAC(INST_TYPE [`:num`,`:K`] CONTINUOUS_MAP_UNIFORM_LIMIT) THEN
    EXISTS_TAC `sequentially` THEN
    EXISTS_TAC
     `\M:num x:(I->real)#(I->complex).
        vsum ((tt:num->(I->int)->bool) M)
          (\n:I->int. (f:(I->real)#(I->complex)->complex)
             (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; MTOPOLOGY_EUCLIDEAN_METRIC;
                EUCLIDEAN_METRIC; IN_UNIV] THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `M:num` THEN
     REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
     MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `n:I->int` THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `(\x:(I->real)#(I->complex).
          (f:(I->real)#(I->complex)->complex)
            (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND x))
                =
       f o (\x. (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
     MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
     EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
     ASM_REWRITE_TAC[SHAPE_TRANSLATION_CONTINUOUS_MAP];
     X_GEN_TAC `e:real` THEN DISCH_TAC THEN
     MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `M0:num` STRIP_ASSUME_TAC) THEN
     REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `M0:num` THEN
     X_GEN_TAC `M:num` THEN DISCH_TAC THEN
     X_GEN_TAC `x:(I->real)#(I->complex)` THEN
     REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
     DISCH_THEN(MP_TAC o SPEC `x:(I->real)#(I->complex)` o CONJUNCT2 o
         CONJUNCT2) THEN
     ASM_REWRITE_TAC[dist] THEN
     MATCH_MP_TAC(REAL_ARITH `(b:real) < e ==> a <= b ==> a < e`) THEN
     TRANS_TAC REAL_LET_TRANS `inv(&M0)` THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_INV2 THEN
     UNDISCH_TAC `(M0:num) <= M` THEN UNDISCH_TAC `~((M0:num) = 0)` THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_EQ] THEN
     REAL_ARITH_TAC]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF =
  let afp_cmeas = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in
  let AU3_CONT_COMPACT_INTEGRABLE =
    let au3_l51_l2 = prove
   (`!m (f:A->real) k C.
          measure_measurable m (lift o f) /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> abs(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = &0)
          ==> measure_real_integrable m f /\
              abs(measure_real_integral m f) <= C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `C:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `\x:A. if x IN k then (C:real) else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0; REAL_LE_REFL];
      STRIP_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC) in
    let au3_l3 = prove
   (`!m (f:A->complex) k C.
          measure_measurable m f /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> norm(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = Cx(&0))
          ==> measure_integrable m f /\
              norm(measure_integral m f) <= &2 * C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> measure_real_integrable m (\x:A. (f:A->complex) x$i) /\
              abs(measure_real_integral m (\x. f x$i)) <=
              C * measure_value m k`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC au3_l51_l2 THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\x:A. f x$i) = (\v:complex. lift(v$i)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
        ASM_MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (f:A->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `measure_integral m (f:A->complex)` COMPLEX_NORM_LE_RE_IM) THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `2:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `1:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `1:num` th) THEN MP_TAC(SPEC `2:num` th)) THEN
    REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC) in
    prove
     (`!(top:A topology) (m:A measure_space) (f:A->complex) k.
         radon_measure top m /\ continuous_map (top,euclidean) f /\
         compact_in top k /\
         (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
         ==> measure_integrable m f`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `?B. !x:A. x IN k ==> norm((f:A->complex) x) <= B`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `compact(IMAGE (f:A->complex) k)` MP_TAC THENL
         [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
          MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
          REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `k:A->bool`; `B:real`]
                    au3_l3) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[afp_cmeas];
        ASM_SMT_TAC[radon_measure];
        ASM_MESON_TAC[];
        ASM_SMT_TAC[radon_measure]]) in
  let au3_cmul = prove
   (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_ADD;
                 CONTINUOUS_MAP_REAL_MUL]) in
  let au3_ccx = prove
   (`!top (w:A->real).
          continuous_map (top,euclideanreal) w
          ==> continuous_map (top,euclidean) (\x. Cx(w x))`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
    SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; ETA_AX]) in
  let au3_cexpc = prove
   (`!top (r:A->real).
       continuous_map (top,euclideanreal) r
       ==> continuous_map (top,(euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii * Cx(r x))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. cexp(--(Cx(&2 * pi) * ii * Cx(r x)))) =
      (\z. cexp(--(Cx(&2 * pi) * ii * z))) o (\x. Cx(r x))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(euclidean:complex topology)` THEN
    ASM_SIMP_TAC[au3_ccx; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    SUBGOAL_THEN
     `(\z. cexp(--(Cx(&2 * pi) * ii * z))) =
      cexp o (\z. --(Cx(&2 * pi) * ii * z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_CONST;
             CONTINUOUS_ON_ID]) in
  let au3_projc = prove
   (`!(rpl:I->bool) (cpl:I->bool) v.
       v IN rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
                          (\x. FST x v)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `(\x:(I->real)#(I->complex). FST x v) = (\f:I->real. f v) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology rpl (\v:I. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:I. euclideanreal`; `rpl:I->bool`; `v:I`]
                  CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]) in
  let au3_econt = prove
   (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,
                           (euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * kk v)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC au3_cexpc THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
    ASM_SIMP_TAC[au3_projc]) in
  let au3_pcont = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
            (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_SIMP_TAC[au3_projc]) in
  let au3_boxc = prove
   (`!(rpl:I->bool).
       compact_in (mixed_shape_topology rpl {})
        (cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex)))`,
    GEN_TAC THEN REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; NOT_IN_EMPTY;
                COMPACT_IN_EUCLIDEANREAL_INTERVAL]) in
  let au3_tent0 = prove
   (`!(rpl:I->bool) x.
       FINITE rpl /\ x IN topspace(mixed_shape_topology rpl {}) /\
       ~(x IN cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
              cartesian_product {} (\v:I. (:complex)))
       ==> product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY; FST; SND;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_DEF; TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  let AU3_CHAR_SHIFT = prove
   (`!(rpl:I->bool) (a:I->real) (n:I->int) (k:I->int).
       FINITE rpl
       ==> cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. (a v + real_of_int(n v)) *
                                   real_of_int(k v))))) =
           cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. a v * real_of_int(k v)))))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN ASM_SIMP_TAC[SUM_ADD] THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
    MATCH_MP_TAC(COMPLEX_RING `b = Cx(&1) ==> (a:complex) * b = a`) THEN
    SUBGOAL_THEN
     `integer(sum rpl (\v. real_of_int((n:I->int) v) * real_of_int((k:I->int)
         v)))`
    MP_TAC THENL
    [MATCH_MP_TAC INTEGER_SUM THEN
     ASM_SIMP_TAC[INTEGER_MUL; INTEGER_REAL_OF_INT];
     ALL_TAC] THEN
    SPEC_TAC(`sum rpl (\v. real_of_int((n:I->int) v) * real_of_int((k:I->int)
        v))`,
             `s:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `--s:real` CEXP_INTEGER_2PI) THEN
    ASM_REWRITE_TAC[INTEGER_NEG] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING) in
  let AU3_TENT_PARTITION_1 = prove
   (`!t:real. ?a:int.
       !u. FINITE u /\ a IN u /\ (a + &1) IN u
           ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1`,
    GEN_TAC THEN EXISTS_TAC `int_of_real(floor t)` THEN
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `a = int_of_real(floor t)` THEN
    SUBGOAL_THEN `real_of_int a = floor t` ASSUME_TAC THENL
    [EXPAND_TAC "a" THEN MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN
        REWRITE_TAC[FLOOR];
     ALL_TAC] THEN
    MP_TAC(SPEC `t:real` FLOOR) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\i:int. max (&0) (&1 - abs(t - real_of_int i))`;
                   `{a:int, a + &1}`; `u:int->bool`] SUM_SUPERSET) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
     X_GEN_TAC `i:int` THEN BETA_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]
         THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `i <= a - &1 \/ a + &2 <= (i:int)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[int_le; int_sub_th; int_add_th; int_of_num_th] THEN
     ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
     DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
             INT_ARITH `~((a:int) = a + &1)`] THEN
    REWRITE_TAC[int_add_th; int_of_num_th] THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC) in
  let AU3_TENT_PARTITION_1Z = prove
   (`!t:real. ?a:int.
       (!u. FINITE u /\ a IN u /\ (a + &1) IN u
            ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1) /\
       (!i. ~(i = a) /\ ~(i = a + &1)
            ==> max (&0) (&1 - abs(t - real_of_int i)) = &0)`,
    GEN_TAC THEN MP_TAC(SPEC `t:real` AU3_TENT_PARTITION_1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN
    DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `{a:int, a + &1}`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:int) INSERT {a:int, a + &1}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
    SUBGOAL_THEN `~((i:int) IN {a, a + &1})` MP_TAC THENL
    [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REAL_ARITH_TAC) in
  let AU3_TENT_PARTITION = prove
   (`!(rpl:I->bool) (y:I->real).
       FINITE rpl
       ==> ?P. FINITE P /\ P SUBSET cartesian_product rpl (\v:I. (:int)) /\
               !u. FINITE u /\ P SUBSET u /\
                   u SUBSET cartesian_product rpl (\v:I. (:int))
                   ==> sum u (\n. product rpl
                            (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) =
                       &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(GEN `t:real` (SPEC `t:real` AU3_TENT_PARTITION_1Z)) THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
    X_GEN_TAC `a:real->int` THEN STRIP_TAC THEN
    EXISTS_TAC `cartesian_product rpl
                  (\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1})` THEN
    SUBGOAL_THEN
     `FINITE(cartesian_product rpl (\v:I. {(a:real->int)((y:I->real) v), a(y v)
         + &1}))`
    ASSUME_TAC THENL
    [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
     ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
     MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rpl:I->bool` THEN
     ASM_REWRITE_TAC[] THEN SET_TAC[];
     ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_UNIV] THEN MESON_TAC[];
     ALL_TAC] THEN
    X_GEN_TAC `u:(I->int)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\n:I->int. product rpl
         (\v. max (&0) (&1 - abs((y:I->real) v - real_of_int(n v))))`;
      `cartesian_product rpl (\v:I. {(a:real->int)((y:I->real) v), a(y v) +
          &1})`;
      `u:(I->int)->bool`] SUM_SUPERSET) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:I->int` THEN STRIP_TAC THEN
     BETA_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
     UNDISCH_TAC `~((n:I->int) IN cartesian_product rpl
                     (\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1}))` THEN
     SUBGOAL_THEN `(n:I->int) IN cartesian_product rpl (\v:I. (:int))` MP_TAC
     THENL [ASM SET_TAC[]; ALL_TAC] THEN
     REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
     ASM_SMT_TAC[];
     DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1}`;
                   `\v:I i:int. max (&0) (&1 - abs((y:I->real) v - real_of_int
                       i))`]
      PRODUCT_SUM_CARTESIAN_PRODUCT) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT]) in
  let AU3_SHAPE_TRANSL_ADD = prove
   (`!(rpl:I->bool) (x:(I->real)#(I->complex)) (n:I->int).
       x IN ring_carrier(mixed_shape_ring rpl {})
       ==> (RESTRICTION rpl (\v. real_of_int(n v)),
            RESTRICTION {} (\v:I. Cx(&0)))
           IN group_carrier(ring_additive_group(mixed_shape_ring rpl {})) /\
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) =
           group_mul (ring_additive_group(mixed_shape_ring rpl {}))
            (RESTRICTION rpl (\v. real_of_int(n v)),
             RESTRICTION {} (\v:I. Cx(&0))) x`,
    REWRITE_TAC[FORALL_PAIR_THM; RING_ADDITIVE_GROUP; mixed_shape_ring;
                PROD_RING; PRODUCT_RING; IN_CROSS; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; NOT_IN_EMPTY;
             REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    SIMP_TAC[REAL_ADD_SYM]) in
  let AU3_HAAR_TRANSLATE = prove
   (`!G (m:A measure_space) a (h:A->real^N).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
               measure_integrable m h) /\
              measure_integral m (\x. h(group_mul G a x)) =
              measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral m (\x. h(group_mul G a x)$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                     `\x. (h:A->real^N) x$i`]
             LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  let AU3_SHAPE_INT_TRANSL = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (h:(I->real)#(I->complex)->complex) (n:I->int).
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> (measure_integrable m
             (\x. h(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))
                 <=>
            measure_integrable m h) /\
           measure_integral m
             (\x. h(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) =
           measure_integral m h`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
     ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE];
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(mixed_shape_ring (rpl:I->bool) {})`;
      `m:((I->real)#(I->complex))measure_space`;
      `(RESTRICTION rpl (\v. real_of_int((n:I->int) v)),
        RESTRICTION {} (\v:I. Cx(&0)))`;
      `h:(I->real)#(I->complex)->complex`] AU3_HAAR_TRANSLATE) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
     MP_TAC(ISPECL [`rpl:I->bool`; `ring_0(mixed_shape_ring (rpl:I->bool) {})`;
                    `n:I->int`] AU3_SHAPE_TRANSL_ADD) THEN
     SIMP_TAC[RING_0];
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:((I->real)#(I->complex))measure_space`;
      `\x. (h:(I->real)#(I->complex)->complex)
             (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND
                 x)`;
      `\x. (h:(I->real)#(I->complex)->complex)
             (group_mul (ring_additive_group(mixed_shape_ring rpl {}))
               (RESTRICTION rpl (\v. real_of_int((n:I->int) v)),
                RESTRICTION {} (\v:I. Cx(&0))) x)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
     DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
     ASM_MESON_TAC[AU3_SHAPE_TRANSL_ADD];
     SIMP_TAC[]]) in
  let AU3_TENT_SUM_BOUNDS = prove
   (`!(rpl:I->bool) (y:I->real) (u:(I->int)->bool).
       FINITE rpl /\ FINITE u /\ u SUBSET cartesian_product rpl (\v:I. (:int))
       ==> &0 <= sum u (\n. product rpl
                      (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) /\
           sum u (\n. product rpl
                   (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) <= &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n:I->int. &0 <= product rpl
                    (\v:I. max (&0) (&1 - abs((y:I->real) v - real_of_int(n
                        v))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `y:I->real`] AU3_TENT_PARTITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(I->int)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(u:(I->int)->bool) UNION P`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[FINITE_UNION; SUBSET_UNION]) in
  let AU3_TENT_SUM_BOX = prove
   (`!(rpl:I->bool) (y:I->real) (u:(I->int)->bool) (N:num).
       FINITE rpl /\ FINITE u /\ u SUBSET cartesian_product rpl (\v:I. (:int))
           /\
       cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})
         SUBSET u /\
       (!v. v IN rpl ==> abs(y v) + &1 <= &N)
       ==> sum u (\n. product rpl
                   (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `y:I->real`] AU3_TENT_PARTITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(I->int)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(u:(I->int)->bool) UNION P`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNION; IN_UNION] THEN
    X_GEN_TAC `n:I->int` THEN STRIP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?w:I. w IN rpl /\ &N < abs(real_of_int((n:I->int) w))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <=
         &N})
                   SUBSET u` THEN
      REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `n:I->int`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `EXTENSIONAL rpl (n:I->int)` (fun th -> REWRITE_TAC[th])
          THENL
       [ASM_SMT_TAC[SUBSET; IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_EQ_0] THEN EXISTS_TAC `w:I` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:I`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&N < abs(real_of_int((n:I->int) w))` THEN REAL_ARITH_TAC) in
  let AU3_INT_BOX = prove
   (`!(rpl:I->bool) (M:num) (N:num).
       FINITE rpl
       ==> FINITE (cartesian_product rpl
                     (\v:I. {i:int | abs(real_of_int i) <= &N})) /\
           cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})
             SUBSET cartesian_product rpl (\v:I. (:int)) /\
           (M <= N
            ==> cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &M})
                SUBSET
                cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <=
                    &N}))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN CONJ_TAC
         THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rpl:I->bool` THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
      X_GEN_TAC `v:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i:int | --(&N) <= i /\ i <= &N}` THEN
      REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM] THEN
      REWRITE_TAC[int_le; int_neg_th; int_of_num_th] THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT; SUBSET_UNIV];
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
      REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      UNDISCH_TAC `(&M:real) <= &N` THEN REAL_ARITH_TAC]) in
  let AU3_TENTN_INT = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (g:(I->real)#(I->complex)->complex) (n:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) g
       ==> measure_integrable m
            (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) /\
           measure_integrable m
            (\x. g x * Cx(product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) /\
           measure_integral m
            (\x. g x * Cx(product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) =
           measure_integral m
            (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `\y:(I->real)#(I->complex). (g:(I->real)#(I->complex)->complex) y *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST y v - real_of_int(n v)))))`;
      `n:I->int`] AU3_SHAPE_INT_TRANSL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!x:(I->real)#(I->complex).
        product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
            (\v. FST x v + real_of_int((n:I->int) v)) v -
            real_of_int(n v)))) =
        product rpl (\v. max (&0) (&1 - abs(FST x v)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `v:I` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; FST] THEN
      REWRITE_TAC[REAL_ARITH `(a + b) - b:real = a`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m
       (\x:(I->real)#(I->complex).
          (g:(I->real)#(I->complex)->complex)
            (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND x) *
          Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`mixed_shape_topology (rpl:I->bool) {}`;
        `cartesian_product (rpl:I->bool) (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
         SIMP_TAC[haar_measure];
        MATCH_MP_TAC au3_cmul THEN CONJ_TAC THENL
         [SUBGOAL_THEN
           `(\x:(I->real)#(I->complex).
               (g:(I->real)#(I->complex)->complex)
               (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)),
                SND x)) =
            g o (\x. (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))`
          SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
          ASM_REWRITE_TAC[SHAPE_TRANSLATION_CONTINUOUS_MAP];
          MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont]];
        X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0)
            THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th] THEN
                           MP_TAC(CONJUNCT1 th)) THEN
      ASM_REWRITE_TAC[]]) in
  let AU3_TRANSL_TENT_BOUND = prove
   (`!(rpl:I->bool) (f:(I->real)#(I->complex)->complex) (C:real) (n:I->int)
      (x:(I->real)#(I->complex)).
       FINITE rpl /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
       x IN ring_carrier(mixed_shape_ring rpl {})
       ==> norm(f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) *
           product rpl (\v. max (&0) (&1 - abs(FST x v))) <=
           (abs C * product rpl (\v. (&1 + &1) pow 2 *
                                     inv((&1 + abs(real_of_int(n v))) pow 2))) *
           product rpl (\v. max (&0) (&1 - abs(FST x v)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `!v:I. v IN rpl ==> abs(FST (x:(I->real)#(I->complex)) v) <=
        &1`
    THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC
         `(RESTRICTION rpl (\v. FST (x:(I->real)#(I->complex)) v +
                                real_of_int((n:I->int) v)), SND x)` o
         check (free_in `C:real` o concl)) THEN
        ASM_SIMP_TAC[SHAPE_RING_REPLACE_REAL_IN;
            SHAPE_DECAY_PRODUCT_RESTRICTION] THEN
        MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> n <= y ==> n <= z`) THEN
        TRANS_TAC REAL_LE_TRANS
         `abs C * product rpl (\v. inv((&1 + abs(FST (x:(I->real)#(I->complex))
             v +
                                           real_of_int((n:I->int) v))) pow 2))`
                                               THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [REAL_ARITH_TAC;
            MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
            REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
            MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
          MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `v:I` THEN DISCH_TAC THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
            REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_DECAY_SHIFT_LE THEN ASM_SIMP_TAC[]]];
        MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE])
          THEN
      DISCH_THEN(X_CHOOSE_THEN `w:I` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `product rpl (\v. max (&0) (&1 - abs(FST (x:(I->real)#(I->complex)) v)))
           =
        &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[PRODUCT_EQ_0] THEN EXISTS_TAC `w:I` THEN ASM_REWRITE_TAC[]
           THEN
        UNDISCH_TAC `&1 < abs(FST (x:(I->real)#(I->complex)) w)` THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]]) in
  let AU3_CX_REAL_INTEGRABLE = prove
   (`!(m:A measure_space) (r:A->real).
       measure_integrable m (\x. Cx(r x)) ==> measure_real_integrable m r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx((r:A->real) x)`; `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let AU3_NORM_TENT_TERM = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (f:(I->real)#(I->complex)->complex) (C:real) (n:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> measure_real_integrable m
            (\x. product rpl (\v. max (&0) (&1 - abs(FST x v)))) /\
           measure_real_integrable m
            (\x. norm(f x) * product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))) /\
           measure_real_integral m
            (\x. norm(f x) * product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))) <=
           (abs C * product rpl (\v. (&1 + &1) pow 2 *
                                     inv((&1 + abs(real_of_int(n v))) pow 2))) *
           measure_real_integral m
            (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex).
         Cx(norm((f:(I->real)#(I->complex)->complex) x))`;
      `n:I->int`] AU3_TENTN_INT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC au3_ccx THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_MUL; MEASURE_INTEGRAL_CX; CX_INJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_real_integrable m (\x:(I->real)#(I->complex).
        product rpl (\v. max (&0) (&1 - abs(FST x v))))` ASSUME_TAC THENL
     [MATCH_MP_TAC AU3_CX_REAL_INTEGRABLE THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`mixed_shape_topology (rpl:I->bool) {}`;
        `cartesian_product (rpl:I->bool) (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                      (mixed_shape_topology rpl {})
                      (m:((I->real)#(I->complex))measure_space)` THEN
        SIMP_TAC[haar_measure];
        MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont];
        X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0)
            THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC AU3_CX_REAL_INTEGRABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex).
         norm((f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND x)) *
         product rpl (\v. max (&0) (&1 - abs(FST x v)))`;
      `\x:(I->real)#(I->complex).
         (abs C * product rpl (\v. (&1 + &1) pow 2 *
                                 inv((&1 + abs(real_of_int((n:I->int) v))) pow
                                     2))) *
         product rpl (\v. max (&0) (&1 - abs(FST x v)))`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
        MATCH_MP_TAC AU3_CX_REAL_INTEGRABLE THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
        DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
          MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
          REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
          MATCH_MP_TAC AU3_TRANSL_TENT_BOUND THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]]) in
  let AU3_NORM_TENT_LIMIT = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (f:(I->real)#(I->complex)->complex) (C:real).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> measure_real_integrable m (\x. norm(f x)) /\
           ((\N. measure_real_integral m
                  (\x. norm(f x) *
                       sum (cartesian_product rpl
                             (\v:I. {i:int | abs(real_of_int i) <= &N}))
                           (\n. product rpl (\v. max (&0)
                                  (&1 - abs(FST x v - real_of_int(n v)))))))
            ---> measure_real_integral m (\x. norm(f x))) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `abs(C:real)`; `((&1 + &1):real) pow 2`]
      SHAPE_DECAY_PRODUCT_USUMMABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX] THEN
    DISCH_THEN(X_CHOOSE_TAC `Bd:real`) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`; `C:real`] AU3_NORM_TENT_TERM) THEN
    ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\N:num. \x:(I->real)#(I->complex).
         norm((f:(I->real)#(I->complex)->complex) x) *
         sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
             (\n. product rpl (\v. max (&0)
                    (&1 - abs(FST x v - real_of_int(n v)))))`;
      `\x:(I->real)#(I->complex).
         norm((f:(I->real)#(I->complex)->complex) x)`;
      `measure_real_integral m (\x:(I->real)#(I->complex).
         product rpl (\v. max (&0) (&1 - abs(FST x v)))) * Bd`]
      MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `N:num` THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
      MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
        `\n:I->int. \x:(I->real)#(I->complex).
           norm((f:(I->real)#(I->complex)->complex) x) *
           product rpl (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))`;
        `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})`]
        MEASURE_REAL_INTEGRAL_SUM) THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[AU3_INT_BOX];
      MAP_EVERY X_GEN_TAC [`N:num`; `x:(I->real)#(I->complex)`] THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `FST(x:(I->real)#(I->complex))`;
          `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})`]
          AU3_TENT_SUM_BOUNDS) THEN
        ASM_SIMP_TAC[AU3_INT_BOX];
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
        ASM_SIMP_TAC[AU3_INT_BOX; ARITH_RULE `N <= SUC N`] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC];
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY]
          THEN
      MP_TAC(ISPECL [`\v:I. abs(FST (x:(I->real)#(I->complex)) v) + &1`;
                     `rpl:I->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
      MP_TAC(SPEC `a:real` REAL_ARCH_SIMPLE) THEN
      DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
      EXISTS_TAC `N0:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
            (\n. product rpl (\v. max (&0) (&1 - abs(FST
                (x:(I->real)#(I->complex))
                  v - real_of_int(n v))))) = &1`
      SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_MUL_RID]] THEN
      MATCH_MP_TAC AU3_TENT_SUM_BOX THEN EXISTS_TAC `N:num` THEN
      ASM_SIMP_TAC[AU3_INT_BOX; SUBSET_REFL] THEN
      X_GEN_TAC `v:I` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `v:I` o check (free_in `a:real` o concl)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(a:real) <= &N0` THEN UNDISCH_TAC `N0:num <= N` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
      X_GEN_TAC `N:num` THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
      MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
        `\n:I->int. \x:(I->real)#(I->complex).
           norm((f:(I->real)#(I->complex)->complex) x) *
           product rpl (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))`;
        `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})`]
        MEASURE_REAL_INTEGRAL_SUM) THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[AU3_INT_BOX] THEN DISCH_THEN(K ALL_TAC)
          THEN
      TRANS_TAC REAL_LE_TRANS
       `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
            (\n. (abs C * product rpl (\v. (&1 + &1) pow 2 *
                    inv((&1 + abs(real_of_int(n v))) pow 2))) *
                 measure_real_integral m (\x:(I->real)#(I->complex).
                   product rpl (\v. max (&0) (&1 - abs(FST x v)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[AU3_INT_BOX]; ALL_TAC] THEN
      REWRITE_TAC[SUM_RMUL] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS
         `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
              (\n. abs(abs C * product rpl (\v. (&1 + &1) pow 2 *
                      inv((&1 + abs(real_of_int(n v))) pow 2))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[AU3_INT_BOX] THEN
             REAL_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[AU3_INT_BOX]];
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC]]) in
  let AU3_INTEGRABLE_NORM_DOM = prove
   (`!(m:A measure_space) (g:A->complex) (h:A->real).
       measure_measurable m g /\ measure_real_integrable m h /\
       (!x. x IN measure_carrier m ==> norm(g x) <= h x)
       ==> measure_integrable m g`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. (g:A->complex) x$i))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `measure_measurable m (g:A->complex)` THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL; MEASURE_MEASURABLE_COMPONENTWISE]
          THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((g:A->complex) x$i)`;
                   `h:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      TRANS_TAC REAL_LE_TRANS `norm((g:A->complex) x)` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM]]) in
  let AU3_INTEGRAL_NORM_LE2 = prove
   (`!(m:A measure_space) (g:A->complex) (h:A->real).
       measure_integrable m g /\ measure_real_integrable m h /\
       (!x. x IN measure_carrier m ==> norm(g x) <= h x)
       ==> norm(measure_integral m g) <= &2 * measure_real_integral m h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= 2
                      ==> abs(measure_integral m (g:A->complex)$i) <=
                          measure_real_integral m h` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`; `i:num`]
        MEASURE_INTEGRAL_COMPONENT) THEN
      ASM_REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                     `\x:A. (g:A->complex) x$i`] MEASURE_REAL_INTEGRAL_SUB) THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                     `\x:A. (g:A->complex) x$i`] MEASURE_REAL_INTEGRAL_ADD) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (h:A->real) x - (g:A->complex) x$i`]
            MEASURE_REAL_INTEGRAL_POS_LE) THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (h:A->real) x + (g:A->complex) x$i`]
            MEASURE_REAL_INTEGRAL_POS_LE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!x:A. x IN measure_carrier m
                          ==> abs((g:A->complex) x$i) <= h x` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `norm((g:A->complex) x)`
           THEN
        ASM_SIMP_TAC[COMPONENT_LE_NORM];
        ALL_TAC] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        DISCH_TAC] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        DISCH_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `abs(Re(measure_integral m (g:A->complex))) +
      abs(Im(measure_integral m g))` THEN
    REWRITE_TAC[COMPLEX_NORM_LE_RE_IM; RE_DEF; IM_DEF] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= h /\ b <= h ==> a + b <= &2 * h`) THEN
    ASM_SIMP_TAC[ARITH]) in
  let AU3_RHS_USUMS = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (f:(I->real)#(I->complex)->complex) (C:real)
      (g:(I->real)#(I->complex)->complex).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) g /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {}) ==> norm(g x) <= norm(f
           x))
       ==> measure_integrable m g /\
           ((\n. measure_integral m
                  (\x. g x * Cx(product rpl
                         (\v. max (&0) (&1 - abs(FST x v - real_of_int(n
                             v))))))) family_sums (measure_integral m g))
            (cartesian_product rpl (\v:I. (:int)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`; `C:real`] AU3_NORM_TENT_LIMIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`; `C:real`] AU3_NORM_TENT_TERM) THEN
    ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_integrable m (g:(I->real)#(I->complex)->complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC AU3_INTEGRABLE_NORM_DOM THEN
      EXISTS_TAC `\x:(I->real)#(I->complex).
                    norm((f:(I->real)#(I->complex)->complex) x)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC afp_cmeas THEN
      EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[family_sums] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `sequentially:num net` o concl)) THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN DISCH_THEN(MP_TAC o SPEC `e / &4`)
        THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < (e:real)` THEN REAL_ARITH_TAC; ALL_TAC]
        THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num` (MP_TAC o SPEC `N0:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC
     `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0})` THEN
    ASM_SIMP_TAC[AU3_INT_BOX] THEN
    X_GEN_TAC `u:(I->int)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n:I->int. measure_integrable m
        (\x. (g:(I->real)#(I->complex)->complex) x *
             Cx(product rpl
                  (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
        `g:(I->real)#(I->complex)->complex`; `n:I->int`] AU3_TENTN_INT) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\n:I->int. \x:(I->real)#(I->complex).
         (g:(I->real)#(I->complex)->complex) x *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))`;
      `u:(I->int)->bool`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN
     `measure_real_integrable m (\x:(I->real)#(I->complex).
        norm((f:(I->real)#(I->complex)->complex) x) *
        sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0}))
            (\n. product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN
      MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
        `\n:I->int. \x:(I->real)#(I->complex).
           norm((f:(I->real)#(I->complex)->complex) x) *
           product rpl (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))`;
        `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0})`]
        MEASURE_REAL_INTEGRAL_SUM) THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[AU3_INT_BOX];
      ALL_TAC] THEN
    REWRITE_TAC[dist] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex). vsum u (\n:I->int.
         (g:(I->real)#(I->complex)->complex) x *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v - real_of_int(n
             v))))))`;
      `g:(I->real)#(I->complex)->complex`] MEASURE_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex). vsum u (\n:I->int.
         (g:(I->real)#(I->complex)->complex) x *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))))
             -
         g x`;
      `\x:(I->real)#(I->complex).
         norm((f:(I->real)#(I->complex)->complex) x) -
         norm(f x) *
         sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0}))
             (\n. product rpl
                    (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))`]
      AU3_INTEGRAL_NORM_LE2) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:(I->real)#(I->complex)` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_CX] THEN
      REWRITE_TAC[COMPLEX_RING `a * Cx s - a = a * (Cx s - Cx(&1))`] THEN
      REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `FST(x:(I->real)#(I->complex))`;
        `u:(I->int)->bool`] AU3_TENT_SUM_BOUNDS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `FST(x:(I->real)#(I->complex))`;
        `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0})`]
        AU3_TENT_SUM_BOUNDS) THEN
      ASM_SIMP_TAC[AU3_INT_BOX] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0}))
          (\n. product rpl (\v. max (&0) (&1 - abs(FST
              (x:(I->real)#(I->complex))
                 v - real_of_int(n v))))) <=
        sum u (\n. product rpl (\v. max (&0) (&1 - abs(FST x v -
                 real_of_int(n v)))))` ASSUME_TAC THENL
       [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `a - a * s:real = a * (&1 - s)`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `!sb su:real. sb <= su /\ su <= &1
        ==> &0 <= abs(su - &1) /\ abs(su - &1) <= &1 - sb`) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `abs(measure_real_integral m (\x:(I->real)#(I->complex).
          norm((f:(I->real)#(I->complex)->complex) x) *
          sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <=
              &N0}))
              (\n. product rpl (\v. max (&0)
                     (&1 - abs(FST x v - real_of_int(n v)))))) -
         measure_real_integral m (\x. norm(f x))) < e / &4` THEN
      UNDISCH_TAC `&0 < (e:real)` THEN
      MATCH_ACCEPT_TAC(REAL_ARITH `!a b x e:real. &0 < e ==>
        abs(b - a) < e / &4 ==> x <= &2 * (a - b) ==> x < e`)]) in
  let AU3_USUM_MTEST_ALL = prove
   (`!(L:B->bool) (g:A->B->complex) (G:B->real) (S:A->bool).
       family_summable L (\n. Cx(G n)) /\
       (!x n. x IN S /\ n IN L ==> norm(g x n) <= G n)
       ==> !e. &0 < e
               ==> ?t. FINITE t /\ t SUBSET L /\
                       !w x. FINITE w /\ t SUBSET w /\ w SUBSET L /\ x IN S
                             ==> norm(vsum w (g x) - family_sum L (g x)) <= e`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
    REWRITE_TAC[family_sums] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w:B->bool`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `family_summable L ((g:A->B->complex) x)` ASSUME_TAC THENL
    [UNDISCH_TAC `family_summable L (\n. Cx((G:B->real) n))` THEN
     REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
     X_GEN_TAC `b:real` THEN MATCH_MP_TAC MONO_FORALL THEN
     X_GEN_TAC `u:B->bool` THEN
     DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> y <= b ==> x <= b`) THEN
     MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
     X_GEN_TAC `n:B` THEN DISCH_TAC THEN
     TRANS_TAC REAL_LE_TRANS `(G:B->real) n` THEN
     CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; REAL_ARITH_TAC];
     ALL_TAC] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist] THEN
    MP_TAC(ISPECL [`L:B->bool`; `(g:A->B->complex) x`;
                   `family_sum L ((g:A->B->complex) x)`; `w:B->bool`;
                   `vsum w ((g:A->B->complex) x)`; `e:real`]
                   FAMILY_SUMS_DIST_LE) THEN
    ASM_SIMP_TAC[USUMS_USUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:B->bool) SUBSET u` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
    TRANS_TAC REAL_LE_TRANS `sum (u DIFF w) (G:B->real)` THEN CONJ_TAC THENL
    [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
     ASM_SMT_TAC[IN_DIFF; SUBSET];
     ASM_SIMP_TAC[SUM_DIFF] THEN
     FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `u:B->bool` th) THEN
                             MP_TAC(SPEC `w:B->bool` th)) THEN
     ASM_REWRITE_TAC[VSUM_CX; dist] THEN
     SUBGOAL_THEN `sum u (G:B->real) - sum w G <=
                   norm(Cx(sum u G) - Cx(sum w G))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      CONV_TAC NORM_ARITH]]) in
  let AU3_SMALL_MUL = prove
   (`!a e:real. &0 < e ==> ?d. &0 < d /\ &2 * d * a < e`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 < (a:real)` THENL
     [EXISTS_TAC `e / (&4 * a)` THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0:real < &4`] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < a:real ==> &2 * e / (&4 * a) * a = e / &2`]
          THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `&1:real` THEN ASM_REAL_ARITH_TAC]) in
  let AU3_LHS_USUMS = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (f:(I->real)#(I->complex)->complex) (C:real)
      (w:(I->real)#(I->complex)->complex).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) w /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(w x) <= product rpl (\v. max (&0) (&1 - abs(FST x v))))
       ==> ((\n. measure_integral m
                  (\x. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                         SND x) * w x)) family_sums (measure_integral m
                (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                              SND x)) * w x)))
            (cartesian_product rpl (\v:I. (:int)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE];
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`; `C:real`] AU3_NORM_TENT_TERM) THEN
    ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n:I->int. continuous_map (mixed_shape_topology rpl {},
        (euclidean:complex topology))
        (\x. (f:(I->real)#(I->complex)->complex)
               (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `(\x:(I->real)#(I->complex).
           (f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)),
            SND x)) =
        f o (\x. (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
      ASM_REWRITE_TAC[SHAPE_TRANSLATION_CONTINUOUS_MAP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `abs(C:real)`; `((&1 + &1):real) pow 2`]
      SHAPE_DECAY_PRODUCT_USUMMABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN
      REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`cartesian_product rpl (\v:I. (:int))`;
      `\x:(I->real)#(I->complex). \n:I->int.
         (f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)`;
      `\n:I->int. abs C * product rpl (\v:I. (&1 + &1) pow 2 *
                     inv((&1 + abs(real_of_int(n v))) pow 2))`;
      `{x:(I->real)#(I->complex) |
          x IN ring_carrier(mixed_shape_ring rpl {}) /\
          &0 < product rpl (\v. max (&0) (&1 - abs(FST x v)))}`]
      AU3_USUM_MTEST_ALL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:(I->real)#(I->complex)`; `n:I->int`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `f:(I->real)#(I->complex)->complex`;
        `C:real`; `n:I->int`; `x:(I->real)#(I->complex)`]
        AU3_TRANSL_TENT_BOUND) THEN
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ];
      DISCH_TAC] THEN
    REWRITE_TAC[family_sums] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`measure_real_integral m
        (\x:(I->real)#(I->complex).
           product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
        `e:real`] AU3_SMALL_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(I->int)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:(I->int)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:(I->int)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n:I->int. measure_integrable m
       (\x. (f:(I->real)#(I->complex)->complex)
              (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
            (w:(I->real)#(I->complex)->complex) x)` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC AU3_INTEGRABLE_NORM_DOM THEN
      EXISTS_TAC `\x:(I->real)#(I->complex).
         (abs C * product rpl (\v:I. (&1 + &1) pow 2 *
                     inv((&1 + abs(real_of_int((n:I->int) v))) pow 2))) *
         product rpl (\v. max (&0) (&1 - abs(FST x v)))` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC afp_cmeas THEN
        EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
        DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `f:(I->real)#(I->complex)->complex`;
          `C:real`; `n:I->int`; `x:(I->real)#(I->complex)`]
          AU3_TRANSL_TENT_BOUND) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b <= c ==> a <= c`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\n:I->int. \x:(I->real)#(I->complex).
         (f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
         (w:(I->real)#(I->complex)->complex) x`;
      `u:(I->int)->bool`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN `measure_integrable m (\x:(I->real)#(I->complex).
        family_sum (cartesian_product rpl (\v:I. (:int)))
          (\n. (f:(I->real)#(I->complex)->complex)
                 (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) *
        (w:(I->real)#(I->complex)->complex) x)` ASSUME_TAC THENL
     [MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`mixed_shape_topology (rpl:I->bool) {}`;
        `cartesian_product rpl (\v:I. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN CONJ_TAC THENL
       [MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `f:(I->real)#(I->complex)->complex`;
          `C:real`] SHAPE_PERIODIZATION_CONTINUOUS) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0)
            THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `norm((w:(I->real)#(I->complex)->complex) x) <=
                      product rpl (\v. max (&0) (&1 - abs(FST x v)))` MP_TAC
        THENL [ASM_SMT_TAC[TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
        ASM_REWRITE_TAC[NORM_LE_0; COMPLEX_VEC_0] THEN
        SIMP_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    REWRITE_TAC[dist] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex). vsum u (\n:I->int.
         (f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
         (w:(I->real)#(I->complex)->complex) x)`;
      `\x:(I->real)#(I->complex).
         family_sum (cartesian_product rpl (\v:I. (:int)))
          (\n. (f:(I->real)#(I->complex)->complex)
                 (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) *
         (w:(I->real)#(I->complex)->complex) x`] MEASURE_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&2 * d * measure_real_integral m
        (\x:(I->real)#(I->complex).
           product rpl (\v. max (&0) (&1 - abs(FST x v))))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex). vsum u (\n:I->int.
         (f:(I->real)#(I->complex)->complex)
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
         (w:(I->real)#(I->complex)->complex) x) -
         family_sum (cartesian_product rpl (\v:I. (:int)))
          (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) *
         w x`;
      `\x:(I->real)#(I->complex).
         d * product rpl (\v. max (&0) (&1 - abs(FST x v)))`]
      AU3_INTEGRAL_NORM_LE2) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; GSYM COMPLEX_SUB_RDISTRIB;
                 COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN `&0 <= product rpl
        (\v. max (&0) (&1 - abs(FST (x:(I->real)#(I->complex)) v)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm((w:(I->real)#(I->complex)->complex) x) <=
                  product rpl (\v. max (&0) (&1 - abs(FST x v)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `&0 < product rpl
        (\v. max (&0) (&1 - abs(FST (x:(I->real)#(I->complex)) v)))` THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      SUBGOAL_THEN `product rpl
          (\v. max (&0) (&1 - abs(FST (x:(I->real)#(I->complex)) v))) = &0 /\
          norm((w:(I->real)#(I->complex)->complex) x) = &0`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `(w:(I->real)#(I->complex)->complex) x` NORM_POS_LE) THEN
        ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]]) in
  let AU3_NORM_CHAR = prove
   (`!s:real. norm(cexp(--(Cx(&2 * pi) * ii * Cx s))) = &1`,
    REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX] THEN
    REWRITE_TAC[REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0]) in
  let AU3_CHAR_TRANSL = prove
   (`!(rpl:I->bool) (x:(I->real)#(I->complex)) (n:I->int) (k:I->int).
       FINITE rpl
       ==> cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. RESTRICTION rpl
                                    (\v. FST x v + real_of_int(n v)) v *
                                   real_of_int(k v))))) =
           cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `sum rpl (\v. RESTRICTION rpl (\v. FST (x:(I->real)#(I->complex)) v +
                                        real_of_int((n:I->int) v)) v *
                   real_of_int((k:I->int) v)) =
      sum rpl (\v. (FST x v + real_of_int(n v)) * real_of_int(k v))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[AU3_CHAR_SHIFT]]) in
  prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
     (f:(I->real)#(I->complex)->complex) (C:real).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> !k. k IN cartesian_product rpl (\v:I. (:int))
               ==> measure_integral m
                    (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                           (\n. f(RESTRICTION rpl
                                   (\v. FST x v + real_of_int(n v)),
                                  SND x)) *
                         cexp(--(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. FST x v * real_of_int(k v)))))
                                     *
                         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
                   measure_integral m
                    (\x. f x *
                         cexp(--(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. FST x v * real_of_int(k
                                     v))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `continuous_map (mixed_shape_topology rpl {},(euclidean:complex topology))
       (\x:(I->real)#(I->complex).
          cexp(--(Cx(&2 * pi) * ii *
                  Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v))))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rpl:I->bool`; `{}:I->bool`;
                     `\v:I. real_of_int((k:I->int) v)`] au3_econt) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`; `C:real`;
      `\x:(I->real)#(I->complex).
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v))))) *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`]
      AU3_LHS_USUMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont];
        X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; AU3_NORM_CHAR; COMPLEX_NORM_CX;
                    REAL_MUL_LID] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) ==> abs a <= a`) THEN
        MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN REAL_ARITH_TAC];
      REWRITE_TAC[] THEN DISCH_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (mixed_shape_topology rpl {},(euclidean:complex topology))
       (\x:(I->real)#(I->complex).
          (f:(I->real)#(I->complex)->complex) x *
          cexp(--(Cx(&2 * pi) * ii *
                  Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v))))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `f:(I->real)#(I->complex)->complex`; `C:real`;
      `\x:(I->real)#(I->complex).
         (f:(I->real)#(I->complex)->complex) x *
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))))`]
      AU3_RHS_USUMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; AU3_NORM_CHAR; REAL_MUL_RID; REAL_LE_REFL];
      REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `!n:I->int.
        measure_integral m
         (\x:(I->real)#(I->complex).
            ((f:(I->real)#(I->complex)->complex) x *
             cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))))) *
            Cx(product rpl
                (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) =
        measure_integral m
         (\x. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
              cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
              Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [X_GEN_TAC `n:I->int` THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
        `\x:(I->real)#(I->complex).
           (f:(I->real)#(I->complex)->complex) x *
           cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))))`;
        `n:I->int`] AU3_TENTN_INT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN
      ASM_SIMP_TAC[AU3_CHAR_TRANSL; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`cartesian_product rpl (\v:I. (:int))`;
      `\n:I->int. measure_integral m
         (\x:(I->real)#(I->complex).
            (f:(I->real)#(I->complex)->complex)
              (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
            cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v))))) *
            Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`]
     FAMILY_SUMS_UNIQUE) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation on the real shape ring.                                 *)
(* For finite rpl and a Haar measure m on the shape ring of rpl and {},      *)
(* there is c > 0 such that for every continuous f with                      *)
(* norm(f x) <= C * product(1 / (1 + abs x_v)^2) whose Fourier transform     *)
(* FT(k) = integral of f x * cexp(-2 pi i sum_v x_v k_v) is summable over    *)
(* the integer points k, the values f(n) are summable and                    *)
(* sum_n f(n) = c * sum_k FT(k) (SHAPE_POISSON_SUMMATION). Proof: the        *)
(* periodization F of f and the Fourier series G of FT are continuous and    *)
(* 1-periodic, the tent-weighted Fourier coefficients of F - G / T vanish    *)
(* (T = integral of the tent), so it is 0 at ring_0 by the uniqueness        *)
(* theorem SHAPE_PERIODIC_FOURIER_UNIQUE; c = 1 / T.                         *)
(* ------------------------------------------------------------------------- *)

let SHAPE_POISSON_SUMMATION =
  let srsi_scr = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  let afp_ric = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
       REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  let afp_pscale = prove
   (`!(m:B measure_space) m' a (g:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
       (!x. x IN measure_carrier m ==> &0 <= g x)
       ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
           measure_real_integral m' g = a * measure_real_integral m g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. ({x | x IN measure_carrier m /\ t < (g:B->real) x} IN
           measure_finite m' <=>
           {x | x IN measure_carrier m /\ t < g x} IN measure_finite m) /\
          measure_value m' {x | x IN measure_carrier m /\ t < g x} =
          a * measure_value m {x | x IN measure_carrier m /\ t < g x}`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (lift o (g:B->real))`;
                             `measure_measurable m (lift o (g:B->real))`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:B->real) x`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (g:B->real) <=> measure_real_integrable m g`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[afp_ric];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (g:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (g:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:B measure_space`; `g:B->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in

  let afp_rscale = prove
   (`!(m:B measure_space) m' a (f:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
       ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
           measure_real_integral m' f = a * measure_real_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:B->real.
        measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x)
        ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
            measure_real_integral m' g = a * measure_real_integral m g`
    (LABEL_TAC "pos") THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_pscale THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (f:B->real) <=> measure_real_integrable m f`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
       ASM_REWRITE_TAC[] THEN
      USE_THEN "pos" (MP_TAC o SPEC `\x. abs((f:B->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (f:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (f:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m':B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max (--((f:B->real) x)) (&0)`) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max ((f:B->real) x) (&0)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB]) in

  let afp_vscale = prove
   (`!(m:B measure_space) m' a (f:B->real^N).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m f /\ measure_measurable m' f
       ==> (measure_integrable m' f <=> measure_integrable m f) /\
           measure_integral m' f = a % measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
              measure_measurable m' (lift o (\x. f x$i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (f:B->real^N)`;
                             `measure_measurable m (f:B->real^N)`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
               measure_real_integrable m (\x. f x$i)) /\
              measure_real_integral m' (\x. f x$i) =
              a * measure_real_integral m (\x. f x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_rscale THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m' (f:B->real^N) <=> measure_integrable m f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]) in
  let afp_cmeas = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in
  let AU3_TENT_INTEGRAL =
    let CONT = prove
     (`!q:real->complex s.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x)) continuous_on s`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF]) in
    let TRANSL = prove
     (`!q:real->complex a b c.
         (!x:real. (q --> q x) (atreal x))
         ==> ((\x:real^1. q(drop x + c)) has_integral
              integral (interval[lift(a + c),lift(b + c)])
                (\y:real^1. q(drop y)))
             (interval[lift a,lift b])`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\x:real^1. (q:real->complex)(drop x + c)) =
                    (\x. (\y:real^1. q(drop y)) (lift c + x))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; DROP_ADD; LIFT_DROP] THEN
        REWRITE_TAC[REAL_ADD_AC];
        ALL_TAC] THEN
      REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION] THEN
      REWRITE_TAC[GSYM LIFT_ADD] THEN
      SUBGOAL_THEN `c + a:real = a + c /\ c + b:real = b + c`
       (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONT THEN ASM_REWRITE_TAC[]) in
    let LINC = prove
     (`!r s x:real. ((\t:real. Cx(r + s * t)) --> Cx(r + s * x)) (atreal x)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
      MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX]) in
    let INTQ = prove
     (`!q:real->complex a b.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x)) integrable_on interval[lift a,lift b]`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONT THEN ASM_REWRITE_TAC[]) in
    let INTL = prove
     (`!q:real->complex a b r s.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x) * Cx(r + s * drop x)) integrable_on
              interval[lift a,lift b]`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(r + s * t)`;
                     `a:real`; `b:real`] INTQ) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LINC]) in
    prove
     (`!q:real->complex.
         (!x:real. (q --> q x) (atreal x)) /\ (!x:real. q(x + &1) = q x)
         ==> integral (interval[lift(--(&1)),lift(&1)])
               (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
             integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
               (\x:real^1. q(drop x))`,
      GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x:real. (q:real->complex)(x + --(&1)) = q x` ASSUME_TAC
        THENL
       [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x + --(&1):real`) THEN
        REWRITE_TAC[REAL_ARITH `(x + --(&1)) + &1 = x:real`] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(--(&1)),lift(&1)])
          (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
        integral (interval[lift(--(&1)),lift(&0)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) +
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_COMBINE THEN
        EXISTS_TAC `lift(&0)` THEN REWRITE_TAC[LIFT_DROP] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_INTEGRAL_EQ THENL
         [EXISTS_TAC `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop
           x)`;
          EXISTS_TAC
           `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + --(&1) * drop x)`]
             THEN
        REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
        ASM_SIMP_TAC[INTL; IN_INTERVAL_1; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(--(&1)),lift(&0)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) =
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&0 + &1 * drop x))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
        MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(&1 + &1 * t)`;
                       `&0:real`; `&1:real`; `--(&1):real`] TRANSL) THEN
        ASM_REWRITE_TAC[LINC] THEN ANTS_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LINC];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_ARITH `&0 + --(&1) = --(&1):real /\
          &1 + --(&1) = &0:real`] THEN
        REWRITE_TAC[REAL_ARITH `&1 + &1 * (y + --(&1)) = &0 + &1 * (y:real)`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(&0),lift(&1)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&0 + &1 * drop x)) +
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x)) =
        integral (interval[lift(&0),lift(&1)]) (\x:real^1. q(drop x))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM INTEGRAL_ADD; INTL] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
        REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
        REWRITE_TAC[REAL_ARITH `(&0 + &1 * y) +
          (&1 + --(&1) * y) = &1:real`] THEN
        REWRITE_TAC[COMPLEX_MUL_RID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                     `lift(&0)`; `lift(&1)`; `lift(&1 / &2)`] INTEGRAL_COMBINE)
                       THEN
      MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                     `lift(--(&1 / &2))`; `lift(&1 / &2)`; `lift(&0)`]
                    INTEGRAL_COMBINE) THEN
      ASM_SIMP_TAC[INTQ; LIFT_DROP] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      MP_TAC(ISPECL [`q:real->complex`; `--(&1 / &2):real`; `&0:real`;
        `&1:real`] TRANSL) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2) + &1 = &1 / &2:real /\
        &0 + &1 = &1:real`] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ADD_AC]) in
  let AU3_HAAR_REAL_BRIDGE = prove
   (`!m1:real measure_space.
       haar_measure (ring_additive_group real_ring) euclideanreal m1
       ==> ?c. &0 < c /\
               !w:real->complex.
                 (!x:real. (w --> w x) (atreal x)) /\
                 (!x:real. &1 <= abs x ==> w x = Cx(&0))
                 ==> measure_integrable m1 w /\
                     measure_integral m1 w =
                     Cx c * integral (interval[lift(--(&1)),lift(&1)])
                                     (\x:real^1. w(drop x))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `haar_measure (ring_additive_group real_ring) euclideanreal
        (pushforward_measure drop
          (group_carrier(ring_additive_group real_ring))
          (lebesgue_measure:(real^1)measure_space))`
    ASSUME_TAC THENL
     [ABBREV_TAC `G = group((:real^1),vec 0,(\x:real^1. --x),
                              (\x y:real^1. x + y))` THEN
        SUBGOAL_THEN
         `group_carrier G = (:real^1) /\ group_id G = vec 0 /\
          group_inv G = (\x:real^1. --x) /\
          group_mul G = (\x y:real^1. x + y)`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(fst(EQ_IMP_RULE(ISPEC
           `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
           (CONJUNCT2 group_tybij)))) THEN
          ASM_REWRITE_TAC[IN_UNIV] THEN
          ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
          SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
          ALL_TAC] THEN
        MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
        MAP_EVERY EXISTS_TAC [`G:(real^1)group`;
          `euclidean:(real^1)topology`] THEN
        REPEAT CONJ_TAC THENL
         [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
          REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `lift` THEN
          ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                          RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                          IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                          LIFT_NUM; LIFT_NEG; LIFT_ADD];
          REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
          REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                      CONTINUOUS_MAP_DROP; LIFT_DROP]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group real_ring`; `euclideanreal`;
      `pushforward_measure drop (group_carrier(ring_additive_group real_ring))
         (lebesgue_measure:(real^1)measure_space)`;
      `m1:real measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_REWRITE_TAC[srsi_scr] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x:real^1. (w:real->complex)(drop x)) continuous_on
      (:real^1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      UNDISCH_THEN `!x:real. ((w:real->complex) --> w x) (atreal x)`
       (MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (euclideanreal,euclidean) (w:real->complex)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(w:real->complex) = (\x:real^1. w(drop x)) o lift`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:real->complex) o drop =
      (\x:real^1. if x IN interval[lift(--(&1)),lift(&1)] then w(drop x)
                  else vec 0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_DEF; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `x:real^1` THEN COND_CASES_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (lebesgue_measure:(real^1)measure_space)
        ((w:real->complex) o drop)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_INTEGRABLE_LEBESGUE;
                      ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`drop`; `group_carrier(ring_additive_group real_ring)`;
      `lebesgue_measure:(real^1)measure_space`; `w:real->complex`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; IN_UNIV] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`pushforward_measure drop (group_carrier(ring_additive_group real_ring))
         (lebesgue_measure:(real^1)measure_space)`;
      `m1:real measure_space`; `a:real`; `w:real->complex`] afp_vscale) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      ASM_SMT_TAC[haar_measure; afp_cmeas];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_CMUL] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `measure_integral lebesgue_measure ((w:real->complex) o drop) =
      integral (:real^1) (w o drop)`
    MP_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_LEBESGUE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]]) in
  let AU3_SHAPE_HAAR_EXISTS = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl /\ FINITE cpl
       ==> ?m. haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                            (mixed_shape_topology rpl cpl) m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING; RING_ADDITIVE_GROUP_PRODUCT_RING]
    THEN
    X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `\v:I. ring_additive_group real_ring`;
                   `\v:I. euclideanreal`; `\v:I. mr:real measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[srsi_scr] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:(I->real)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`cpl:I->bool`;
                   `\v:I. ring_additive_group complex_ring`;
                   `\v:I. (euclidean:complex topology)`;
                   `\v:I. mc:complex measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:(I->complex)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `prod_measure (m1:(I->real)measure_space)
                             (m2:(I->complex)measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; srsi_scr; SECOND_COUNTABLE_EUCLIDEAN]) in
  let AU3_CONT_COMPACT_INTEGRABLE =
    let au3_l51_l2 = prove
   (`!m (f:A->real) k C.
          measure_measurable m (lift o f) /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> abs(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = &0)
          ==> measure_real_integrable m f /\
              abs(measure_real_integral m f) <= C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `C:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `\x:A. if x IN k then (C:real) else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0; REAL_LE_REFL];
      STRIP_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC) in
    let au3_l3 = prove
   (`!m (f:A->complex) k C.
          measure_measurable m f /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> norm(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = Cx(&0))
          ==> measure_integrable m f /\
              norm(measure_integral m f) <= &2 * C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> measure_real_integrable m (\x:A. (f:A->complex) x$i) /\
              abs(measure_real_integral m (\x. f x$i)) <=
              C * measure_value m k`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC au3_l51_l2 THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\x:A. f x$i) = (\v:complex. lift(v$i)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
        ASM_MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (f:A->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `measure_integral m (f:A->complex)` COMPLEX_NORM_LE_RE_IM) THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `2:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `1:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `1:num` th) THEN MP_TAC(SPEC `2:num` th)) THEN
    REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC) in
    prove
     (`!(top:A topology) (m:A measure_space) (f:A->complex) k.
         radon_measure top m /\ continuous_map (top,euclidean) f /\
         compact_in top k /\
         (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
         ==> measure_integrable m f`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `?B. !x:A. x IN k ==> norm((f:A->complex) x) <= B`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `compact(IMAGE (f:A->complex) k)` MP_TAC THENL
         [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
          MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
          REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `k:A->bool`; `B:real`]
                    au3_l3) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[afp_cmeas];
        ASM_SMT_TAC[radon_measure];
        ASM_MESON_TAC[];
        ASM_SMT_TAC[radon_measure]]) in
  let au3_cmul = prove
   (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_ADD;
                 CONTINUOUS_MAP_REAL_MUL]) in
  let au3_ccx = prove
   (`!top (w:A->real).
          continuous_map (top,euclideanreal) w
          ==> continuous_map (top,euclidean) (\x. Cx(w x))`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
    SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; ETA_AX]) in
  let au3_cexpc = prove
   (`!top (r:A->real).
       continuous_map (top,euclideanreal) r
       ==> continuous_map (top,(euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii * Cx(r x))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. cexp(--(Cx(&2 * pi) * ii * Cx(r x)))) =
      (\z. cexp(--(Cx(&2 * pi) * ii * z))) o (\x. Cx(r x))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(euclidean:complex topology)` THEN
    ASM_SIMP_TAC[au3_ccx; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    SUBGOAL_THEN
     `(\z. cexp(--(Cx(&2 * pi) * ii * z))) =
      cexp o (\z. --(Cx(&2 * pi) * ii * z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_CONST;
             CONTINUOUS_ON_ID]) in
  let au3_projc = prove
   (`!(rpl:I->bool) (cpl:I->bool) v.
       v IN rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
                          (\x. FST x v)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `(\x:(I->real)#(I->complex). FST x v) = (\f:I->real. f v) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology rpl (\v:I. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:I. euclideanreal`; `rpl:I->bool`; `v:I`]
                  CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]) in
  let au3_econt = prove
   (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,
                           (euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * kk v)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC au3_cexpc THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
    ASM_SIMP_TAC[au3_projc]) in
  let au3_pcont = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
            (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_SIMP_TAC[au3_projc]) in
  let au3_boxc = prove
   (`!(rpl:I->bool).
       compact_in (mixed_shape_topology rpl {})
        (cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex)))`,
    GEN_TAC THEN REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; NOT_IN_EMPTY;
                COMPACT_IN_EUCLIDEANREAL_INTERVAL]) in
  let au3_tent0 = prove
   (`!(rpl:I->bool) x.
       FINITE rpl /\ x IN topspace(mixed_shape_topology rpl {}) /\
       ~(x IN cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
              cartesian_product {} (\v:I. (:complex)))
       ==> product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY; FST; SND;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_DEF; TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  let au3_fkint = prove
   (`!(r:I->bool) (m:((I->real)#(I->complex))measure_space)
      (h:(I->real)#(I->complex)->complex) (kk:I->real).
       FINITE r /\ radon_measure (mixed_shape_topology r {}) m /\
       continuous_map (mixed_shape_topology r {},(euclidean:complex topology)) h
       ==> continuous_map (mixed_shape_topology r {},(euclidean:complex
         topology))
            (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum r (\v. FST x v * kk v)))) *
                 Cx(product r (\v. max (&0) (&1 - abs(FST x v))))) /\
           measure_integrable m
            (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum r (\v. FST x v * kk v)))) *
                 Cx(product r (\v. max (&0) (&1 - abs(FST x v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC au3_cmul THEN ASM_SIMP_TAC[au3_econt] THEN
      MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont];
      DISCH_TAC THEN MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`mixed_shape_topology (r:I->bool) {}`;
        `cartesian_product (r:I->bool) (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  let AU3_USUM_MTEST = prove
   (`!(L:B->bool) (g:A->B->complex) (G:B->real) (S:A->bool).
       family_summable L (\n. Cx(G n)) /\
       (!x n. x IN S /\ n IN L ==> norm(g x n) <= G n)
       ==> !e. &0 < e
               ==> ?t. FINITE t /\ t SUBSET L /\
                       !x. x IN S
                           ==> norm(vsum t (g x) - family_sum L (g x)) <= e`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
    REWRITE_TAC[family_sums] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `family_summable L ((g:A->B->complex) x)` ASSUME_TAC THENL
    [UNDISCH_TAC `family_summable L (\n. Cx((G:B->real) n))` THEN
     REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
     X_GEN_TAC `b:real` THEN MATCH_MP_TAC MONO_FORALL THEN
     X_GEN_TAC `u:B->bool` THEN
     DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> y <= b ==> x <= b`) THEN
     MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
     X_GEN_TAC `n:B` THEN DISCH_TAC THEN
     TRANS_TAC REAL_LE_TRANS `(G:B->real) n` THEN
     CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; REAL_ARITH_TAC];
     ALL_TAC] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist] THEN
    MP_TAC(ISPECL [`L:B->bool`; `(g:A->B->complex) x`;
                   `family_sum L ((g:A->B->complex) x)`; `t:B->bool`;
                   `vsum t ((g:A->B->complex) x)`; `e:real`]
                   FAMILY_SUMS_DIST_LE) THEN
    ASM_SIMP_TAC[USUMS_USUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
    TRANS_TAC REAL_LE_TRANS `sum (u DIFF t) (G:B->real)` THEN CONJ_TAC THENL
    [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
     ASM_SMT_TAC[IN_DIFF; SUBSET];
     ASM_SIMP_TAC[SUM_DIFF] THEN
     FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `u:B->bool` th) THEN
                             MP_TAC(SPEC `t:B->bool` th)) THEN
     ASM_REWRITE_TAC[SUBSET_REFL; VSUM_CX; dist] THEN
     SUBGOAL_THEN `sum u (G:B->real) - sum t G <=
                   norm(Cx(sum u G) - Cx(sum t G))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      CONV_TAC NORM_ARITH]]) in
  let AU3_CX_REAL_INTEGRABLE = prove
   (`!(m:A measure_space) (r:A->real).
       measure_integrable m (\x. Cx(r x)) ==> measure_real_integrable m r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx((r:A->real) x)`; `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let AU3_INTEGRAL_NORM_LE2 = prove
   (`!(m:A measure_space) (g:A->complex) (h:A->real).
       measure_integrable m g /\ measure_real_integrable m h /\
       (!x. x IN measure_carrier m ==> norm(g x) <= h x)
       ==> norm(measure_integral m g) <= &2 * measure_real_integral m h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= 2
                      ==> abs(measure_integral m (g:A->complex)$i) <=
                          measure_real_integral m h` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`; `i:num`]
        MEASURE_INTEGRAL_COMPONENT) THEN
      ASM_REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                     `\x:A. (g:A->complex) x$i`] MEASURE_REAL_INTEGRAL_SUB) THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                     `\x:A. (g:A->complex) x$i`] MEASURE_REAL_INTEGRAL_ADD) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (h:A->real) x - (g:A->complex) x$i`]
            MEASURE_REAL_INTEGRAL_POS_LE) THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (h:A->real) x + (g:A->complex) x$i`]
            MEASURE_REAL_INTEGRAL_POS_LE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!x:A. x IN measure_carrier m
                          ==> abs((g:A->complex) x$i) <= h x` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `norm((g:A->complex) x)`
           THEN
        ASM_SIMP_TAC[COMPONENT_LE_NORM];
        ALL_TAC] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        DISCH_TAC] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        DISCH_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `abs(Re(measure_integral m (g:A->complex))) +
      abs(Im(measure_integral m g))` THEN
    REWRITE_TAC[COMPLEX_NORM_LE_RE_IM; RE_DEF; IM_DEF] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= h /\ b <= h ==> a + b <= &2 * h`) THEN
    ASM_SIMP_TAC[ARITH]) in
  let AU3_USUM_MTEST_ALL = prove
   (`!(L:B->bool) (g:A->B->complex) (G:B->real) (S:A->bool).
       family_summable L (\n. Cx(G n)) /\
       (!x n. x IN S /\ n IN L ==> norm(g x n) <= G n)
       ==> !e. &0 < e
               ==> ?t. FINITE t /\ t SUBSET L /\
                       !w x. FINITE w /\ t SUBSET w /\ w SUBSET L /\ x IN S
                             ==> norm(vsum w (g x) - family_sum L (g x)) <= e`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
    REWRITE_TAC[family_sums] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w:B->bool`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `family_summable L ((g:A->B->complex) x)` ASSUME_TAC THENL
    [UNDISCH_TAC `family_summable L (\n. Cx((G:B->real) n))` THEN
     REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
     X_GEN_TAC `b:real` THEN MATCH_MP_TAC MONO_FORALL THEN
     X_GEN_TAC `u:B->bool` THEN
     DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> y <= b ==> x <= b`) THEN
     MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
     X_GEN_TAC `n:B` THEN DISCH_TAC THEN
     TRANS_TAC REAL_LE_TRANS `(G:B->real) n` THEN
     CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; REAL_ARITH_TAC];
     ALL_TAC] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist] THEN
    MP_TAC(ISPECL [`L:B->bool`; `(g:A->B->complex) x`;
                   `family_sum L ((g:A->B->complex) x)`; `w:B->bool`;
                   `vsum w ((g:A->B->complex) x)`; `e:real`]
                   FAMILY_SUMS_DIST_LE) THEN
    ASM_SIMP_TAC[USUMS_USUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:B->bool) SUBSET u` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
    TRANS_TAC REAL_LE_TRANS `sum (u DIFF w) (G:B->real)` THEN CONJ_TAC THENL
    [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
     ASM_SMT_TAC[IN_DIFF; SUBSET];
     ASM_SIMP_TAC[SUM_DIFF] THEN
     FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `u:B->bool` th) THEN
                             MP_TAC(SPEC `w:B->bool` th)) THEN
     ASM_REWRITE_TAC[VSUM_CX; dist] THEN
     SUBGOAL_THEN `sum u (G:B->real) - sum w G <=
                   norm(Cx(sum u G) - Cx(sum w G))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      CONV_TAC NORM_ARITH]]) in
  let AU3_SMALL_MUL = prove
   (`!a e:real. &0 < e ==> ?d. &0 < d /\ &2 * d * a < e`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 < (a:real)` THENL
     [EXISTS_TAC `e / (&4 * a)` THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0:real < &4`] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < a:real ==> &2 * e / (&4 * a) * a = e / &2`]
          THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `&1:real` THEN ASM_REAL_ARITH_TAC]) in
  let AU3_MI_LMUL_GEN = prove
   (`!m (f:A->complex) a.
          measure_integral m (\x. a * f x) = a * measure_integral m f`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
    ASM_CASES_TAC `a = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_integrable m (\x:A. a * f x)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (a:complex) * (f:A->complex)
          x`;
                   `inv a:complex`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                   ETA_AX];
      ASM_REWRITE_TAC[measure_integral] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]) in
  let AU3_CEXP_HALF_ZERO = prove
   (`!r:real.
       integer r /\ ~(r = &0)
       ==> integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
             (\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r)))) =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    ABBREV_TAC `d = --(Cx(&2 * pi) * ii * Cx r)` THEN
    SUBGOAL_THEN `~(d = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      REWRITE_TAC[COMPLEX_NEG_EQ_0; COMPLEX_ENTIRE; CX_INJ; II_NZ] THEN
      MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r)))) =
      (\x:real^1. cexp(d * Cx(drop x)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN
      GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `cexp d = Cx(&1)` ASSUME_TAC THENL
     [MP_TAC(SPEC `--r:real` CEXP_INTEGER_2PI) THEN
      ASM_SIMP_TAC[INTEGER_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "d" THEN AP_TERM_TAC THEN
      REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&0) = (\x:real^1. cexp(d * Cx(drop x)) / d) (lift(&1 / &2)) -
               (\x:real^1. cexp(d * Cx(drop x)) / d) (lift(--(&1 / &2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[LIFT_DROP] THEN
      SUBGOAL_THEN `d * Cx(&1 / &2) = d * Cx(--(&1 / &2)) + d` SUBST1_TAC THENL
       [REWRITE_TAC[CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
        ASM_REWRITE_TAC[CEXP_ADD; COMPLEX_MUL_RID; COMPLEX_SUB_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(INST [`\z. cexp(d * z) / d`,`f:complex->complex`;
                 `cexp(d * Cx(drop x))`,`f':complex`; `x:real^1`,`a:real^1`]
           HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(d = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  let AU3_HAAR_TENT_CHAR_ZERO =
    let CLIM = prove
     (`!r x. ((\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))) -->
              cexp(--(Cx(&2 * pi) * ii * Cx(x * r)))) (atreal x)`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`cexp`; `atreal x`;
                     `\t:real. --(Cx(&2 * pi) * ii * Cx(t * r))`;
                     `--(Cx(&2 * pi) * ii * Cx(x * r))`]
                    LIM_CONTINUOUS_FUNCTION) THEN
      REWRITE_TAC[CONTINUOUS_AT_CEXP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX]) in
    prove
     (`!(m1:real measure_space) r.
         haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
         integer r /\ ~(r = &0)
         ==> measure_integral m1
               (\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                         Cx(max (&0) (&1 - abs t))) = Cx(&0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP AU3_HAAR_REAL_BRIDGE) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                 Cx(max (&0) (&1 - abs t))`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `x:real` THENL
         [MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[CLIM] THEN
          MP_TAC(ISPECL [`atreal x`; `\t:real. &0:real`; `\t:real. &1 - abs t`;
                         `&0:real`; `&1 - abs(x:real)`] REALLIM_MAX) THEN
          REWRITE_TAC[REALLIM_CONST] THEN ANTS_TAC THENL
           [MP_TAC(ISPECL [`atreal x`; `\t:real. &1:real`; `\t:real. abs t`;
                           `&1:real`; `abs(x:real)`] REALLIM_SUB) THEN
            REWRITE_TAC[REALLIM_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
            MP_TAC(ISPECL [`atreal x`; `\t:real. t`; `x:real`] REALLIM_ABS) THEN
            REWRITE_TAC[REALLIM_ATREAL_ID];
            REWRITE_TAC[REALLIM_COMPLEX; o_DEF]];
          DISCH_TAC THEN
          SUBGOAL_THEN `max (&0) (&1 - abs x) = &0:real` SUBST1_TAC THENL
           [ASM_REAL_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_RZERO]]];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `cexp(--(Cx(&2 * pi) * ii * Cx r)) = Cx(&1)` ASSUME_TAC THENL
       [MP_TAC(SPEC `--r:real` CEXP_INTEGER_2PI) THEN
        ASM_SIMP_TAC[INTEGER_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        AP_TERM_TAC THEN REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MP_TAC(ISPEC `\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))`
                   AU3_TENT_INTEGRAL) THEN
      REWRITE_TAC[CLIM] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:real` THEN
        REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; CX_ADD;
                    COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RID];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[AU3_CEXP_HALF_ZERO; COMPLEX_MUL_RZERO]) in
  let AU3_SHAPE_TENT_CHAR_ZERO = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space) (j:I->int)
      (i0:I).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       i0 IN rpl /\ ~(j i0 = &0)
       ==> measure_integral m
            (\x. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(j v))))) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN
    X_CHOOSE_TAC `m1:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    MP_TAC(ISPECL [`rpl DELETE (i0:I)`; `{}:I->bool`] AU3_SHAPE_HAAR_EXISTS)
        THEN
    ASM_REWRITE_TAC[FINITE_DELETE; FINITE_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `m2:((I->real)#(I->complex))measure_space`) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `\x:(I->real)#(I->complex). Cx(&1)`;
                   `\v:I. real_of_int((j:I->int) v)`] au3_fkint) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_MUL_LID] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `{}:I->bool`; `i0:I`;
                   `m:((I->real)#(I->complex))measure_space`;
                   `m1:real measure_space`;
                   `m2:((I->real)#(I->complex))measure_space`]
                  SHAPE_REAL_SPLIT_INTEGRAL) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN(MP_TAC o SPEC
     `\x:(I->real)#(I->complex).
        cexp(--(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. FST x v * real_of_int((j:I->int) v))))) *
        Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!f:I->real. sum rpl f = f i0 + sum (rpl DELETE i0) f /\
                  product rpl f = f i0 * product (rpl DELETE i0) f`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`f:I->real`; `rpl:I->bool`; `i0:I`] SUM_DELETE) THEN
      MP_TAC(ISPECL [`f:I->real`; `rpl:I->bool`; `i0:I`] PRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t (y:(I->real)#(I->complex)).
        cexp(--(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. RESTRICTION rpl
                                 (\v. if v = i0 then t else FST y v) v *
                                real_of_int((j:I->int) v))))) *
        Cx(product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
                                 (\v. if v = i0 then t else FST y v) v)))) =
        (cexp(--(Cx(&2 * pi) * ii * Cx(t * real_of_int(j i0)))) *
         Cx(max (&0) (&1 - abs t))) *
        (cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (rpl DELETE i0) (\v. FST y v * real_of_int(j v))))) *
         Cx(product (rpl DELETE i0) (\v. max (&0) (&1 - abs(FST y v)))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `sum (rpl DELETE i0) (\v. RESTRICTION rpl
                (\v. if v = i0 then t else FST (y:(I->real)#(I->complex)) v) v *
               real_of_int((j:I->int) v)) =
        sum (rpl DELETE i0) (\v. FST y v * real_of_int(j v)) /\
        product (rpl DELETE i0) (\v. max (&0) (&1 - abs(RESTRICTION rpl
                (\v. if v = i0 then t else FST y v) v))) =
        product (rpl DELETE i0) (\v. max (&0) (&1 - abs(FST y v)))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ; MATCH_MP_TAC PRODUCT_EQ] THEN
        SIMP_TAC[IN_DELETE; RESTRICTION];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CX_ADD; CX_MUL; COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD;
                  CEXP_ADD] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[AU3_MI_LMUL_GEN] THEN
    SUBGOAL_THEN
     `!(mm:real measure_space) (g:real->complex) a.
        measure_integral mm (\x. g x * a) = measure_integral mm g * a`
    (fun th -> REWRITE_TAC[th]) THENL
     [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN REWRITE_TAC[AU3_MI_LMUL_GEN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:real measure_space`; `real_of_int((j:I->int) i0)`]
                  AU3_HAAR_TENT_CHAR_ZERO) THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((j:I->int) i0 = &0)` THEN
      REWRITE_TAC[int_eq; int_of_num_th];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) in
  let AU3_SHAPE_TENT_INTEGRAL_POS =
    let IR = prove
     (`!r. integer r ==> real_of_int(int_of_real r) = r`,
      MESON_TAC[int_rep]) in
    prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> ?t. &0 < t /\
               measure_integral m
                (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
               Cx t`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `measure_real_integral m
                 (\x:(I->real)#(I->complex).
                    product rpl (\v. max (&0) (&1 - abs(FST x v))))` THEN
    REWRITE_TAC[MEASURE_INTEGRAL_CX; REAL_LT_LE] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `\x:(I->real)#(I->complex). Cx(&1)`;
                   `\v:I. &0:real`] au3_fkint) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_MUL_LID; REAL_MUL_RZERO; SUM_0; COMPLEX_MUL_RZERO;
                    COMPLEX_NEG_0; CEXP_0] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AU3_CX_REAL_INTEGRABLE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `\x:(I->real)#(I->complex). Cx(&1)`]
                  SHAPE_PERIODIC_FOURIER_UNIQUE) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    X_GEN_TAC `k:(I->real)#(I->complex)` THEN STRIP_TAC THEN
    ASM_CASES_TAC `?i0:I. i0 IN rpl /\ ~(FST(k:(I->real)#(I->complex)) i0 = &0)`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                     `\v:I. int_of_real(FST(k:(I->real)#(I->complex)) v)`;
                     `i0:I`] AU3_SHAPE_TENT_CHAR_ZERO) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[int_eq; int_of_num_th] THEN ASM_SIMP_TAC[IR];
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
        SUBGOAL_THEN
         `sum rpl (\v. FST(x:(I->real)#(I->complex)) v *
                       real_of_int(int_of_real(FST(k:(I->real)#(I->complex))
                           v))) =
          sum rpl (\v. FST x v * FST k v)`
         (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IR]];
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `!x:(I->real)#(I->complex).
          sum rpl (\v. FST x v * FST(k:(I->real)#(I->complex)) v) = &0`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                        COMPLEX_MUL_LID; MEASURE_INTEGRAL_CX] THEN
        AP_TERM_TAC THEN ASM_MESON_TAC[]]]) in
  let AU3_SHAPE_TENT_ORTH = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space) (k:I->int)
      (l:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       k IN cartesian_product rpl (\v:I. (:int)) /\
       l IN cartesian_product rpl (\v:I. (:int))
       ==> measure_integral m
            (\x. cexp(Cx(&2 * pi) * ii *
                      Cx(sum rpl (\v. FST x v * real_of_int(k v)))) *
                 cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
           if k = l
           then measure_integral m
                 (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))
           else Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:(I->real)#(I->complex).
        cexp(Cx(&2 * pi) * ii *
             Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))) *
        cexp(--(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. FST x v * real_of_int((l:I->int) v))))) *
        Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))) =
        cexp(--(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. FST x v * real_of_int(l v - k v))))) *
        Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[int_sub_th; REAL_SUB_LDISTRIB; SUM_SUB; CX_SUB] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
          MATCH_ACCEPT_TAC(GEN_ALL(COMPLEX_RING
       `(a:complex) * ii * Cx b + --(a * ii * Cx c) =
        --(a * ii * (Cx c - Cx b))`));
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[INT_SUB_REFL; int_of_num_th; REAL_MUL_RZERO; SUM_0;
                      COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                          COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `?i0:I. i0 IN rpl /\ ~((l:I->int) i0 = k i0)` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `~((k:I->int) = l)` THEN
      REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `i:I`) THEN EXISTS_TAC `i:I` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; EXTENSIONAL; IN_ELIM_THM])
          THEN
      UNDISCH_TAC `~((k:I->int) i = l i)` THEN
      ASM_CASES_TAC `(i:I) IN rpl` THEN ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC AU3_SHAPE_TENT_CHAR_ZERO THEN EXISTS_TAC `i0:I` THEN
    ASM_REWRITE_TAC[INT_SUB_0]) in
  let AU3_USUM_CONT_MTEST = prove
   (`!(top:A topology) (L:B->bool) (g:A->B->complex) (G:B->real).
       family_summable L (\n. Cx(G n)) /\
       (!n. n IN L ==> continuous_map (top,euclidean) (\x. g x n)) /\
       (!x n. x IN topspace top /\ n IN L ==> norm(g x n) <= G n)
       ==> continuous_map (top,euclidean) (\x. family_sum L (g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`L:B->bool`; `g:A->B->complex`; `G:B->real`;
                   `topspace top:A->bool`] AU3_USUM_MTEST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o GEN `M:num` o SPEC `inv(&M + &1:real)`) THEN
    REWRITE_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &M + &1:real`] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `tt:num->B->bool`) THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC] THEN
    MATCH_MP_TAC(INST_TYPE [`:num`,`:K`] CONTINUOUS_MAP_UNIFORM_LIMIT) THEN
    EXISTS_TAC `sequentially` THEN
    EXISTS_TAC `\M:num x:A. vsum ((tt:num->B->bool) M) ((g:A->B->complex) x)`
    THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; MTOPOLOGY_EUCLIDEAN_METRIC;
                EUCLIDEAN_METRIC; IN_UNIV] THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `M:num` THEN
     REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
     ASM_SMT_TAC[SUBSET];
     X_GEN_TAC `e:real` THEN DISCH_TAC THEN
     MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `M0:num` STRIP_ASSUME_TAC) THEN
     REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `M0:num` THEN
     X_GEN_TAC `M:num` THEN DISCH_TAC THEN
     X_GEN_TAC `x:A` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
     DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2) THEN
     ASM_REWRITE_TAC[dist] THEN
     MATCH_MP_TAC(REAL_ARITH `(b:real) < e ==> a <= b ==> a < e`) THEN
     TRANS_TAC REAL_LET_TRANS `inv(&M0)` THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_INV2 THEN
     UNDISCH_TAC `(M0:num) <= M` THEN UNDISCH_TAC `~((M0:num) = 0)` THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_EQ] THEN
     REAL_ARITH_TAC]) in
  let AU3_EPLUS_CONT = prove
   (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,
                           (euclidean:complex topology))
            (\x. cexp(Cx(&2 * pi) * ii *
                      Cx(sum rpl (\v. FST x v * kk v))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `\v:I. --((kk:I->real) v)`]
      au3_econt) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_MUL_RNEG; SUM_NEG; CX_NEG] THEN CONV_TAC COMPLEX_RING) in
  let AU3_FSERIES_CONT = prove
   (`!(rpl:I->bool) (a:(I->int)->complex).
       FINITE rpl /\ family_summable (cartesian_product rpl (\v:I. (:int))) a
       ==> continuous_map (mixed_shape_topology rpl {},
                           (euclidean:complex topology))
            (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                   (\k. a k * cexp(Cx(&2 * pi) * ii *
                                   Cx(sum rpl (\v. FST x v *
                                                   real_of_int(k v))))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`mixed_shape_topology (rpl:I->bool) {}`;
                   `cartesian_product (rpl:I->bool) (\v:I. (:int))`;
                   `\(x:(I->real)#(I->complex)) (k:I->int).
                      (a:(I->int)->complex) k *
                      cexp(Cx(&2 * pi) * ii *
                           Cx(sum rpl (\v. FST x v * real_of_int(k v))))`;
                   `\k:I->int. norm((a:(I->int)->complex) k)`]
      AU3_USUM_CONT_MTEST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]) THEN
     ASM_REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_NORM];
     X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN
     MATCH_MP_TAC au3_cmul THEN
     REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
     ASM_SIMP_TAC[AU3_EPLUS_CONT];
     REPEAT STRIP_TAC THEN
     REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
                 REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID;
                 REAL_LE_REFL]]) in
  let AU3_FSERIES_PERIODIC = prove
   (`!(rpl:I->bool) (a:(I->int)->complex) (x:(I->real)#(I->complex)) (w:I).
       FINITE rpl /\ w IN rpl
       ==> family_sum (cartesian_product rpl (\v:I. (:int)))
             (\k. a k * cexp(Cx(&2 * pi) * ii *
                    Cx(sum rpl (\v. FST (RESTRICTION rpl
                          (\v. if v = w then FST x v + &1 else FST x v),
                          SND x) v * real_of_int(k v))))) =
           family_sum (cartesian_product rpl (\v:I. (:int)))
             (\k. a k * cexp(Cx(&2 * pi) * ii *
                    Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`,
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:I->int` THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `sum rpl (\v. RESTRICTION rpl
                    (\v. if v = w then FST (x:(I->real)#(I->complex)) v + &1
                         else FST x v) v * real_of_int((k:I->int) v)) =
      sum rpl (\v. FST x v * real_of_int(k v)) + real_of_int(k w)`
    SUBST1_TAC THENL
    [TRANS_TAC EQ_TRANS
      `sum rpl (\v. FST (x:(I->real)#(I->complex)) v *
                    real_of_int((k:I->int) v) +
                    (if v = w then real_of_int(k w) else &0))` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; FST] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[SUM_ADD; SUM_DELTA]];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `cexp(Cx(&2 * pi) * ii * Cx(real_of_int((k:I->int) w))) = Cx(&1)`
    MP_TAC THENL
    [MP_TAC(SPEC `real_of_int((k:I->int) w)` CEXP_INTEGER_2PI) THEN
     REWRITE_TAC[INTEGER_REAL_OF_INT] THEN MATCH_MP_TAC EQ_IMP THEN
     AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
     REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
     ALL_TAC] THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
    SIMP_TAC[COMPLEX_MUL_RID]) in
  let AU3_FSERIES_USUMS = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (a:(I->int)->complex) (l:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       family_summable (cartesian_product rpl (\v:I. (:int))) a
       ==> ((\k. measure_integral m
                  (\x. (a k * cexp(Cx(&2 * pi) * ii *
                           Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
                       cexp(--(Cx(&2 * pi) * ii *
                           Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
                       Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))))
            family_sums (measure_integral m
                  (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                         (\k. a k * cexp(Cx(&2 * pi) * ii *
                               Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
                       cexp(--(Cx(&2 * pi) * ii *
                           Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
                       Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))))
            (cartesian_product rpl (\v:I. (:int)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `radon_measure (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` ASSUME_TAC
    THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. continuous_map (mixed_shape_topology rpl {},
                          (euclidean:complex topology)) h
          ==> measure_integrable m
               (\x:(I->real)#(I->complex). h x *
                  cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int((l:I->int) v))))) *
                  Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`
    ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN
     MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                    `h:(I->real)#(I->complex)->complex`;
                    `\v:I. real_of_int((l:I->int) v)`] au3_fkint) THEN
     ASM_SIMP_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m
       (\x:(I->real)#(I->complex).
          product rpl (\v. max (&0) (&1 - abs(FST x v))))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                    `\x:(I->real)#(I->complex). Cx(&1)`;
                    `\v:I. &0:real`] au3_fkint) THEN
     ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                     COMPLEX_MUL_LID; REAL_MUL_RZERO; SUM_0; COMPLEX_MUL_RZERO;
                     COMPLEX_NEG_0; CEXP_0] THEN
     STRIP_TAC THEN MATCH_MP_TAC AU3_CX_REAL_INTEGRABLE THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    REWRITE_TAC[family_sums] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`measure_real_integral m
          (\x:(I->real)#(I->complex).
             product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
          `e:real`] AU3_SMALL_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`cartesian_product (rpl:I->bool) (\v:I. (:int))`;
      `\(x:(I->real)#(I->complex)) (k:I->int).
         (a:(I->int)->complex) k *
         cexp(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * real_of_int(k v))))`;
      `\k:I->int. norm((a:(I->int)->complex) k)`;
      `(:(I->real)#(I->complex))`] AU3_USUM_MTEST_ALL) THEN
    BETA_TAC THEN REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
    [CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]) THEN
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_NORM];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
                  REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID;
                  REAL_LE_REFL]];
     ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(I->int)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:(I->int)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:(I->int)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
      `\(k:I->int) (x:(I->real)#(I->complex)).
         ((a:(I->int)->complex) k *
          cexp(Cx(&2 * pi) * ii *
               Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
         cexp(--(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. FST x v * real_of_int((l:I->int) v))))) *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
      `u:(I->int)->bool`] MEASURE_INTEGRAL_VSUM) THEN
    BETA_TAC THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN
     FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC au3_cmul THEN
     REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
     ASM_SIMP_TAC[AU3_EPLUS_CONT];
     ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[dist] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
       rand(lhand(rand(lhand w)));
       rand(rand(rand(lhand w)))] MEASURE_INTEGRAL_SUB)) THEN
    BETA_TAC THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
     ASM_SIMP_TAC[AU3_FSERIES_CONT];
     ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&2 * measure_real_integral m
       (\x:(I->real)#(I->complex).
          d * product rpl (\v. max (&0) (&1 - abs(FST x v))))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC AU3_INTEGRAL_NORM_LE2 THEN
     ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
     X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN BETA_TAC THEN
     ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; GSYM COMPLEX_SUB_RDISTRIB;
                  COMPLEX_NORM_MUL] THEN
     FIRST_X_ASSUM(MP_TAC o SPECL [`u:(I->int)->bool`;
                                   `x:(I->real)#(I->complex)`] o
                   check (is_forall o concl)) THEN
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                 REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_LID; COMPLEX_NORM_CX] THEN
     SUBGOAL_THEN `&0 <= product rpl (\v. max (&0) (&1 - abs(FST
                     (x:(I->real)#(I->complex)) v)))` ASSUME_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
      ALL_TAC] THEN
     ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN DISCH_TAC THEN
     MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]]) in
  let AU3_FSERIES_COEFF = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (a:(I->int)->complex) (l:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       family_summable (cartesian_product rpl (\v:I. (:int))) a /\
       l IN cartesian_product rpl (\v:I. (:int))
       ==> measure_integral m
            (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                   (\k. a k * cexp(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
                 cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
           a l * measure_integral m
                  (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `a:(I->int)->complex`; `l:I->int`] AU3_FSERIES_USUMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:I->int`,`:A`] FAMILY_SUMS_UNIQUE) THEN
    EXISTS_TAC `cartesian_product (rpl:I->bool) (\v:I. (:int))` THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(rator(concl th)))) THEN
                          REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC
     `\k:I->int. if k = l
                 then (a:(I->int)->complex) l *
                      measure_integral m
                       (\x:(I->real)#(I->complex).
                          Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))
                 else Cx(&0)` THEN
    CONJ_TAC THENL
    [X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN BETA_TAC THEN
     REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; AU3_MI_LMUL_GEN] THEN
     ASM_SIMP_TAC[AU3_SHAPE_TENT_ORTH] THEN COND_CASES_TAC THEN
     ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
     ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
       [`cartesian_product (rpl:I->bool) (\v:I. (:int))`; `{l:I->int}`;
        rand(rator(rator w)); rand(rator w)] FAMILY_SUMS_SUPERSET)) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[SING_SUBSET; IN_SING; COMPLEX_VEC_0];
     DISCH_THEN SUBST1_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`{l:I->int}`; rand(rator(rator w))]
       FAMILY_SUMS_FINITE)) THEN
    REWRITE_TAC[FINITE_SING; VSUM_SING] THEN BETA_TAC THEN REWRITE_TAC[]) in
  let AU3_MI_SUB_LMUL = prove
   (`!(m:A measure_space) (p:A->complex) (q:A->complex) (c:complex).
       measure_integrable m p /\ measure_integrable m q
       ==> measure_integral m (\x. p x - c * q x) =
           measure_integral m p - c * measure_integral m q`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `q:A->complex`; `c:complex`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `p:A->complex`;
                   `\x:A. (c:complex) * (q:A->complex) x`]
      MEASURE_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let AU3_POISSON_AT_ZERO =
    let IR = prove
     (`!r. integer r ==> real_of_int(int_of_real r) = r`,
      MESON_TAC[int_rep]) in
    let FLD = prove
     (`!(a:complex) (t:real).
         ~(t = &0) ==> a - Cx(inv t) * (a * Cx t) = Cx(&0)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[CX_INV] THEN
      SUBGOAL_THEN `~(Cx t = Cx(&0))` MP_TAC THENL
      [ASM_REWRITE_TAC[CX_INJ]; CONV_TAC COMPLEX_FIELD]) in
    prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (f:(I->real)#(I->complex)->complex) (C:real) (t:real).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
       family_summable (cartesian_product rpl (\v:I. (:int)))
         (\k. measure_integral m
               (\x. f x *
                    cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum rpl (\v. FST x v * real_of_int(k v))))))) /\
       &0 < t /\
       measure_integral m
         (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) = Cx t
       ==> family_sum (cartesian_product rpl (\v:I. (:int)))
             (\n. f(RESTRICTION rpl (\v. real_of_int(n v)),
                    RESTRICTION {} (\v:I. Cx(&0)))) =
           Cx(inv t) *
           family_sum (cartesian_product rpl (\v:I. (:int)))
             (\k. measure_integral m
                   (\x. f x *
                        cexp(--(Cx(&2 * pi) * ii *
                                Cx(sum rpl (\v. FST x v * real_of_int(k
                                    v)))))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `radon_measure (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` ASSUME_TAC
    THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `\x:(I->real)#(I->complex).
         family_sum (cartesian_product rpl (\v:I. (:int)))
           (\n. (f:(I->real)#(I->complex)->complex)
                  (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) -
         Cx(inv t) *
         family_sum (cartesian_product rpl (\v:I. (:int)))
           (\k. measure_integral m
                 (\y. f y *
                      cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum rpl (\v. FST y v * real_of_int(k v)))))) *
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`]
      SHAPE_PERIODIC_FOURIER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THENL
      [MATCH_MP_TAC SHAPE_PERIODIZATION_CONTINUOUS THEN
       EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC au3_cmul THEN
       REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
       MATCH_MP_TAC AU3_FSERIES_CONT THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:(I->real)#(I->complex)`; `u:I`] THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!n:I->int.
          RESTRICTION rpl
           (\v. RESTRICTION rpl
                 (\v. if v = u then FST (x:(I->real)#(I->complex)) v + &1
                      else FST x v) v + real_of_int(n v)) =
          RESTRICTION rpl
           (\v. (if v = u then FST x v + &1 else FST x v) + real_of_int(n v))`
       (fun th -> REWRITE_TAC[th]) THENL
      [GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
       SIMP_TAC[RESTRICTION];
       ALL_TAC] THEN
      ASM_SIMP_TAC[SHAPE_PERIODIZATION_PERIODIC;
                   REWRITE_RULE[] AU3_FSERIES_PERIODIC];
      X_GEN_TAC `k:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      ABBREV_TAC `l = RESTRICTION rpl
        (\v. int_of_real(FST (k:(I->real)#(I->complex)) v))` THEN
      SUBGOAL_THEN `(l:I->int) IN cartesian_product rpl (\v:I. (:int))`
      ASSUME_TAC THENL
      [EXPAND_TAC "l" THEN
       REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
       ALL_TAC] THEN
      SUBGOAL_THEN
       `!x:(I->real)#(I->complex).
          sum rpl (\v. FST x v * FST (k:(I->real)#(I->complex)) v) =
          sum rpl (\v. FST x v * real_of_int((l:I->int) v))`
       (fun th -> REWRITE_TAC[th]) THENL
      [GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:I` THEN
       DISCH_TAC THEN EXPAND_TAC "l" THEN ASM_SIMP_TAC[RESTRICTION; IR];
       ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
      MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`;
        `m:((I->real)#(I->complex))measure_space`;
        `\x:(I->real)#(I->complex).
           family_sum (cartesian_product rpl (\v:I. (:int)))
             (\n. (f:(I->real)#(I->complex)->complex)
                    (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND
                     x))`;
        `\v:I. real_of_int((l:I->int) v)`] au3_fkint)) THEN
      ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHAPE_PERIODIZATION_CONTINUOUS THEN
       EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[];
       STRIP_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`;
        `m:((I->real)#(I->complex))measure_space`;
        `\x:(I->real)#(I->complex).
           family_sum (cartesian_product rpl (\v:I. (:int)))
           (\k. measure_integral m
                 (\y. (f:(I->real)#(I->complex)->complex) y *
                      cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum rpl (\v. FST y v * real_of_int(k v)))))) *
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`;
        `\v:I. real_of_int((l:I->int) v)`] au3_fkint)) THEN
      ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC AU3_FSERIES_CONT THEN
       ASM_REWRITE_TAC[];
       STRIP_TAC] THEN
      ASM_SIMP_TAC[AU3_MI_SUB_LMUL] THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                     `f:(I->real)#(I->complex)->complex`; `C:real`]
        SHAPE_PERIODIZATION_FOURIER_COEFF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:I->int`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`;
        `m:((I->real)#(I->complex))measure_space`;
        `\k:I->int. measure_integral m
           (\y. (f:(I->real)#(I->complex)->complex) y *
                cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum rpl (\v. FST y v * real_of_int(k v))))))`;
        `l:I->int`] AU3_FSERIES_COEFF)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC FLD THEN ASM_REAL_ARITH_TAC];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_0(mixed_shape_ring (rpl:I->bool) {}) =
      RESTRICTION rpl (\i. &0),RESTRICTION {} (\i:I. Cx(&0))`
    SUBST1_TAC THENL
    [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                 COMPLEX_RING_CLAUSES];
     ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!n:I->int. RESTRICTION rpl (\v. RESTRICTION rpl (\i. &0) v +
                                      real_of_int(n v)) =
                 RESTRICTION rpl (\v. real_of_int(n v))`
     (fun th -> REWRITE_TAC[th]) THENL
    [GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
     SIMP_TAC[RESTRICTION; REAL_ADD_LID];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!k:I->int. sum rpl (\v. RESTRICTION rpl (\i. &0) v * real_of_int(k v)) =
                 &0`
     (fun th -> REWRITE_TAC[th]) THENL
    [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
     SIMP_TAC[RESTRICTION; REAL_MUL_LZERO];
     ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID; COMPLEX_SUB_0]) in
  prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> ?c. &0 < c /\
               !(f:(I->real)#(I->complex)->complex) (C:real).
                 continuous_map (mixed_shape_topology rpl {},
                                 (euclidean:complex topology)) f /\
                 (!x. x IN ring_carrier(mixed_shape_ring rpl {})
                      ==> norm(f x) <=
                          C * product rpl
                                (\v. inv((&1 + abs(FST x v)) pow 2))) /\
                 family_summable (cartesian_product rpl (\v:I. (:int)))
                   (\k. measure_integral m
                         (\x. f x *
                              cexp(--(Cx(&2 * pi) * ii *
                                      Cx(sum rpl
                                         (\v. FST x v * real_of_int(k v)))))))
                 ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) /\
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) =
                     Cx c *
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\k. measure_integral m
                             (\x. f x *
                                  cexp(--(Cx(&2 * pi) * ii *
                                          Cx(sum rpl
                                           (\v. FST x v * real_of_int(k
                                               v)))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`]
      AU3_SHAPE_TENT_INTEGRAL_POS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `inv t:real` THEN ASM_SIMP_TAC[REAL_LT_INV] THEN
    MAP_EVERY X_GEN_TAC [`f:(I->real)#(I->complex)->complex`; `C:real`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
    [MP_TAC(ISPECL [`rpl:I->bool`; `f:(I->real)#(I->complex)->complex`;
                    `C:real`] SHAPE_PERIODIZATION_USUMMABLE) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC `ring_0(mixed_shape_ring (rpl:I->bool) {})`) THEN
     REWRITE_TAC[RING_0] THEN
     SUBGOAL_THEN
      `ring_0(mixed_shape_ring (rpl:I->bool) {}) =
       RESTRICTION rpl (\i. &0),RESTRICTION {} (\i:I. Cx(&0))`
     SUBST1_TAC THENL
     [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                  REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
     REWRITE_TAC[] THEN
     SUBGOAL_THEN
      `!n:I->int. RESTRICTION rpl (\v. RESTRICTION rpl (\i. &0) v +
                                       real_of_int(n v)) =
                  RESTRICTION rpl (\v. real_of_int(n v))`
      (fun th -> REWRITE_TAC[th]) THEN
     GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
     SIMP_TAC[RESTRICTION; REAL_ADD_LID];
     MATCH_MP_TAC AU3_POISSON_AT_ZERO THEN EXISTS_TAC `C:real` THEN
     ASM_REWRITE_TAC[]]);;
