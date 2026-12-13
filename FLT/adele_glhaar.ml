(* ========================================================================= *)
(* Haar measures on GL_N of the adele ring of a number field: the            *)
(* pushforward of a Haar measure under g |-> (g_infinity, g_finite) is a     *)
(* positive multiple of the product of Haar measures on GL_N of the infinite *)
(* and of the finite adele ring.                                             *)
(*                                                                           *)
(* The map is a group isomorphism and a homeomorphism from GL_N(A_inf x      *)
(* A_fin) onto GL_N(A_inf) x GL_N(A_fin)                                     *)
(* (HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING), so the pushforward is a Haar *)
(* measure (HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM); the product of the two    *)
(* Haar measures is a Haar measure on the product (HAAR_MEASURE_PROD_GROUP,  *)
(* both topologies second countable); uniqueness up to a positive multiple   *)
(* (HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) gives the scale c, stated on the  *)
(* sets measurable for both measures.                                        *)
(*                                                                           *)
(* Second part: for Borel measurable Phi on GL_N(A_inf) and Psi on           *)
(* GL_N(A_fin) that are integrable for the two Haar measures, g |->          *)
(* Phi(g_infinity) * Psi(g_finite) is integrable for the Haar measure on     *)
(* GL_N(A) and its integral is c times the product of the two integrals      *)
(* (Tonelli and Fubini for the product measure, then the pushforward and the *)
(* scale of the first part).                                                 *)
(*                                                                           *)
(* Third part: a Haar measure on the additive group of the adele ring gives  *)
(* measure zero to the set of adeles whose component at a fixed infinite     *)
(* place (embedding) is a fixed complex number, and to the set of adeles     *)
(* whose component at a fixed nonzero prime is zero. Both come from          *)
(* RING_HAAR_NULL_OF_UNIT_FIXED: a measurable set fixed pointwise by         *)
(* multiplication with a unit whose Haar modulus is not 1 is null (the unit  *)
(* is 2 at the place and 1 elsewhere, resp. a uniformizer at the prime and 1 *)
(* elsewhere; HAAR_MODULUS_ADELE_MUL computes the modulus as an idele norm). *)
(*                                                                           *)
(* Fourth part: Haar integrals on the upper triangular subgroup B of GL_2(A) *)
(* and on GL_2(A) (A the adele ring). For a Haar measure on B, the integral  *)
(* of a nonnegative Borel integrable function is a positive constant times   *)
(* the iterated integral over x in A and u and t in the ideles of Fv([1 x; 0 *)
(* 1] [u 0; 0 u] [t 0; 0 1]) / |t|; for a Haar measure on GL_2(A), the same  *)
(* with an inner integral over v in the maximal compact subgroup and Fv([1   *)
(* x; 0 1] [u 0; 0 u] [t 0; 0 1] v) (the Iwasawa form).                      *)
(*                                                                           *)
(* ADELE_GL2_MAXIMAL_COMPACT_INTEGRAL_TRANSLATE_INVARIANT: integrals over    *)
(* the adelic maximal compact subgroup are invariant under right translation *)
(* for functions with the Borel law. The Haar measures on the ideles and on  *)
(* GL_2 of the adeles are universally quantified hypotheses (as in           *)
(* ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA), so the statements hold for     *)
(* every Haar measure.                                                       *)
(*                                                                           *)
(* The subgroup adele_rational_torus_unipotent of GL_2 of the adeles ([z 0;  *)
(* 0 z] [a 0; 0 1] [1 x; 0 1] with z and a principal ideles), its Haar       *)
(* measure adele_rational_torus_unipotent_haar and the quotient measure      *)
(* adele_rational_torus_unipotent_quotient_measure, with                     *)
(* ADELE_GL2_WEYL_UNIPOTENT_COMPACT_LINTEGRAL_EQ (the Weyl element does not  *)
(* change the integral of f([1 x; 0 1] v) over the maximal compact subgroup  *)
(* and the adeles) and                                                       *)
(* ADELE_GL2_TORUS_UNIPOTENT_QUOTIENT_INTEGRAL_EQ_SCALE_IWASAWA (the         *)
(* integral over the quotient is a positive multiple of an integral over two *)
(* fundamental domains of the principal ideles and the maximal compact       *)
(* subgroup); the lemmas ADELIC_MAXIMAL_COMPACT_HAAR_PUSHFORWARD_INV and     *)
(* ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_COORD serve both. The Haar       *)
(* measures mi, ma, mK and mG are universally quantified hypotheses of both  *)
(* theorems, so they hold for every Haar measure.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 45 theorems of this file are kept.  *)

needs "FLT/adele_gltopology.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/ideleclass_haar.ml";;
needs "FLT/gl2_unimodular.ml";;
needs "FLT/adelic_height_compact.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/fundomain.ml";;

(* ------------------------------------------------------------------------- *)
(* Local lemma: g |-> (FST-part, SND-part) is a group isomorphism from       *)
(* GL_N(r1 x r2) onto GL_N(r1) x GL_N(r2).                                   *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL_HAAR_PUSHFORWARD_EQ_SCALE_PROD =
  let lemma_gliso = prove
   (`!(r1:A ring) (r2:B ring).
       group_isomorphism
        (general_linear_group (prod_ring r1 r2):((A#B)^N^N)group,
         prod_group (general_linear_group r1) (general_linear_group r2))
        (\g. ring_matrix_map FST g,ring_matrix_map SND g)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; CONJUNCT1 PROD_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRWISE; o_DEF; ETA_AX] THEN
      CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND];
      REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`m1:A^N^N`; `m2:B^N^N`] THEN EQ_TAC THENL
       [SMT_TAC[GENERAL_LINEAR_GROUP_PROD_RING];
        STRIP_TAC THEN
        EXISTS_TAC `(lambda i j. (m1:A^N^N)$i$j,(m2:B^N^N)$i$j):(A#B)^N^N` THEN
        ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_PROD_RING;
                        RING_MATRIX_MAP_FST_SND_LAMBDA]];
      REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[RING_MATRIX_MAP_FST_SND_EQ]]) in
  prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) measure_space)
    (ma:(((A->complex)->complex)^N^N) measure_space)
    (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) measure_space).
     number_field k /\
     haar_measure (general_linear_group (adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k)) m /\
     haar_measure (general_linear_group (infinite_adele_ring k))
      (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k)) ma /\
     haar_measure
      (general_linear_group (finite_adele_ring (ring_of_integers k)))
      (general_linear_topology (finite_adele_ring (ring_of_integers k))
        (finite_adele_topology (ring_of_integers k))) mf
     ==> ?c. &0 < c /\
             !s. s IN measure_sets
                   (pushforward_measure
                     (\g. ring_matrix_map FST g,ring_matrix_map SND g)
                     (group_carrier
                       (prod_group
                         (general_linear_group (infinite_adele_ring k))
                         (general_linear_group
                           (finite_adele_ring (ring_of_integers k))))) m) /\
                 s IN measure_sets (prod_measure ma mf)
                 ==> (s IN measure_finite
                        (pushforward_measure
                          (\g. ring_matrix_map FST g,ring_matrix_map SND g)
                          (group_carrier
                            (prod_group
                              (general_linear_group (infinite_adele_ring k))
                              (general_linear_group
                                (finite_adele_ring (ring_of_integers k)))))
                         m) <=>
                      s IN measure_finite (prod_measure ma mf)) /\
                     measure_value
                      (pushforward_measure
                        (\g. ring_matrix_map FST g,ring_matrix_map SND g)
                        (group_carrier
                          (prod_group
                            (general_linear_group (infinite_adele_ring k))
                            (general_linear_group
                              (finite_adele_ring (ring_of_integers k))))) m) s =
                     c * measure_value (prod_measure ma mf) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adele_ring; adele_topology] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace(infinite_adele_topology (k:A ring)) =
    ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(finite_adele_topology (ring_of_integers (k:A ring))) =
    ring_carrier(finite_adele_ring (ring_of_integers k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `second_countable(general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology) /\
    second_countable(general_linear_topology
      (finite_adele_ring (ring_of_integers (k:A ring)))
      (finite_adele_topology (ring_of_integers k))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
      MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`prod_group (general_linear_group (infinite_adele_ring (k:A ring)))
      (general_linear_group (finite_adele_ring (ring_of_integers k)))
      :((((A->complex)->complex)^N^N)#
        (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N))group`;
    `prod_topology
      (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology)
      (general_linear_topology (finite_adele_ring (ring_of_integers k))
        (finite_adele_topology (ring_of_integers k))
        :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology)`;
    `prod_measure (ma:(((A->complex)->complex)^N^N) measure_space)
      (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          measure_space)`;
    `pushforward_measure
      (\g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N.
         ring_matrix_map FST g,ring_matrix_map SND g)
      (group_carrier
        (prod_group (general_linear_group (infinite_adele_ring (k:A ring)))
          (general_linear_group (finite_adele_ring (ring_of_integers k)))))
      m`]
   HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group
          (prod_ring (infinite_adele_ring (k:A ring))
            (finite_adele_ring (ring_of_integers k)))
         :((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)group`;
        `general_linear_topology
          (prod_ring (infinite_adele_ring (k:A ring))
            (finite_adele_ring (ring_of_integers k)))
          (prod_topology (infinite_adele_topology k)
            (finite_adele_topology (ring_of_integers k)))
         :((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)topology`]
      THEN
      ASM_REWRITE_TAC[lemma_gliso] THEN
      MATCH_MP_TAC HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN ASM_REWRITE_TAC[]];
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two lemmas of the integral statement below: scaling of real integrals     *)
(* between two measures that agree up to a factor a > 0 on their common sets *)
(* (nonnegative measurable g), and measurability of f(h x) for a continuous  *)
(* h on a Radon measure space and a Borel f.                                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_SCALED_MEASURE_NONNEG =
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
 (`!(m:A measure_space) (m':A measure_space) (a:real) (g:A->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
     (!x. x IN measure_carrier m ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {x | x IN measure_carrier m /\ t < (g:A->real) x} IN measure_sets m /\
        {x | x IN measure_carrier m /\ t < g x} IN measure_sets m'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable m' (lift o (g:A->real))` THEN
    UNDISCH_TAC `measure_measurable m (lift o (g:A->real))` THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. (measure_value m' {x | x IN measure_carrier m /\ t < (g:A->real) x} =
         a * measure_value m {x | x IN measure_carrier m /\ t < g x}) /\
        ({x | x IN measure_carrier m /\ t < g x} IN measure_finite m' <=>
         {x | x IN measure_carrier m /\ t < g x} IN measure_finite m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "rel" (MP_TAC o SPEC
     `{x | x IN measure_carrier m /\ t < (g:A->real) x}`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:A->real) x`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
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
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MEASURE_MEASURABLE_BOREL_O_CONTINUOUS = prove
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
  RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas shared by the Borel statement and the Iwasawa statement below:     *)
(* upper triangular matrices in GL_2 of a ring (decomposition, inverse,      *)
(* subgroup), the product [1 x; 0 1] [u 0; 0 u] [t 0; 0 1], measurability of *)
(* products, the product Haar measure on (ideles x ideles) x adeles, the     *)
(* coordinates ((a,b),x) |-> [a ax; 0 b] of the upper triangular subgroup B  *)
(* of GL_2(A) (continuity, homeomorphism, the topology of B), measurability  *)
(* of shears for product measures, a Haar measure on B as a positive         *)
(* multiple of the pushforward of prod (prod mi mi) ma under these           *)
(* coordinates, and the integral over B in them.                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_PROD_MEASURE_SHEAR_SETS =
  let l5c_opre = prove
   (`!(top1:B topology) (top2:A topology) (m:B measure_space)
      (mu:A measure_space) (d:B->bool) (op:B->A).
       (!u. borel_in top1 u ==> u IN measure_sets m) /\
       radon_measure top2 mu /\ borel_in top1 d /\
       continuous_map (subtopology top1 d,top2) op /\
       (!b. borel_in top2 b /\ measure_null mu b
            ==> measure_null m {x | x IN d /\ op x IN b})
       ==> !s. s IN measure_sets mu
               ==> {x | x IN d /\ op x IN s} IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?t. borel_in top2 t /\ measure_null mu (s DIFF t UNION t DIFF
       (s:A->bool))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top2:A topology`; `mu:A measure_space`;
                   `s DIFF t UNION t DIFF (s:A->bool)`]
           RADON_MEASURE_NULL_BOREL_HULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `{x | x IN d /\ (op:B->A) x IN t} IN measure_sets m`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`subtopology top1 (d:B->bool)`; `top2:A topology`;
                     `op:B->A`; `t:A->bool`]
                       BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_SIMP_TAC[BOREL_IN_SUBTOPOLOGY_EQ; TOPSPACE_SUBTOPOLOGY] THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p /\ r ==> q`) THEN
      AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      MP_TAC(ISPECL [`top1:B topology`; `d:B->bool`]
        BOREL_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null m {x | x IN d /\ (op:B->A) x IN b}`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN d /\ (op:B->A) x IN s} =
      ({x | x IN d /\ op x IN t} UNION
       ({x | x IN d /\ op x IN s} DIFF {x | x IN d /\ op x IN t})) DIFF
      ({x | x IN d /\ op x IN t} DIFF {x | x IN d /\ op x IN s})`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_DIFF THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `{x | x IN d /\ (op:B->A) x IN b}` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `s DIFF t UNION t DIFF s SUBSET (b:A->bool)` THEN SET_TAC[]) in
  let l5c_null_sections = prove
   (`!(m1:A measure_space) (m2:B measure_space) (e:A#B->bool).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       e IN measure_sets (prod_measure m1 m2) /\
       measure_ae m1 (\x. measure_null m2 {y | (x,y) IN e})
       ==> measure_null (prod_measure m1 m2) e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [measure_ae]) THEN
    DISCH_THEN(X_CHOOSE_THEN `N:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
                  PROD_SIGMA_FINITE) THEN
    ASM_REWRITE_TAC[SIGMA_FINITE_MEASURE_INCREASING] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A#B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `e = UNIONS
      {(e:A#B->bool) INTER (a:num->A#B->bool) n | n IN (:num)}`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(e:A#B->bool) SUBSET UNIONS
       {(a:num->A#B->bool) n | n IN (:num)}` MP_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `measure_carrier (prod_measure (m1:A measure_space)
                                                  (m2:B measure_space))` THEN
        ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET_REFL]; ALL_TAC] THEN
      REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE] THEN
      REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM; IN_INTER; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(e:A#B->bool) INTER (a:num->A#B->bool) n IN
      measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                     `(a:num->A#B->bool) n`; `e:A#B->bool`]
                       MEASURE_FINITE_INTER) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TONELLI_SETS) THEN
    ASM_REWRITE_TAC[measure_null] THEN
    TRANS_TAC EQ_TRANS
     `measure_real_integral (m1:A measure_space)
       (\x. measure_value (m2:B measure_space)
         {y | (x,y) IN (e:A#B->bool) INTER (a:num->A#B->bool) n})` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m1:A measure_space`; `\x:A. &0:real`;
      `\x. measure_value (m2:B measure_space)
        {y | (x:A,y) IN (e:A#B->bool) INTER (a:num->A#B->bool) n}`;
      `N:A->bool`] MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `measure_null (m2:B measure_space)
        {y | (x:A,y) IN (e:A#B->bool) INTER (a:num->A#B->bool) n}`
      MP_TAC THENL
       [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
        EXISTS_TAC `{y | (x:A,y:B) IN e}` THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[]; SET_TAC[]];
        SIMP_TAC[measure_null]];
      SIMP_TAC[]]) in
  prove
   (`!(G:A group) (top:A topology) (mu:A measure_space) (topH:B topology)
      (mH:B measure_space) (g:B->A).
       haar_measure G top mu /\ sigma_finite_measure mu /\
       sigma_finite_measure mH /\ second_countable top /\
       second_countable topH /\ measure_carrier mH = topspace topH /\
       (!u. open_in topH u ==> u IN measure_sets mH) /\
       continuous_map (topH,top) g
       ==> !s. s IN measure_sets mu
               ==> {z | z IN measure_carrier mH CROSS group_carrier G /\
                        group_mul G (g(FST z)) (SND z) IN s} IN
                   measure_sets (prod_measure mH mu)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
        THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LEFT_INVARIANT_MEASURE_PREIMAGE])
        THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "li")) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!u. open_in top u ==> u IN measure_sets (mu:A measure_space)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      MESON_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u. borel_in (prod_topology (topH:B topology) (top:A topology)) u
          ==> u IN measure_sets (prod_measure (mH:B measure_space) (mu:A
              measure_space))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC [`topH:B topology`; `top:A topology`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (topH:B topology) (top:A topology),top)
        (\z. group_mul G ((g:B->A)(FST z)) (SND z))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\z. group_mul G ((g:B->A)(FST z)) (SND z)) =
        (\z. group_mul G (FST z) (SND z)) o (\z:B#A. g(FST z),SND z)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `topH:B topology` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_topology (topH:B topology) (top:A topology)`;
                   `top:A topology`; `prod_measure (mH:B measure_space) (mu:A
                       measure_space)`;
                   `mu:A measure_space`;
                   `topspace(prod_topology (topH:B topology) (top:A topology))`;
                   `\z:B#A. group_mul G ((g:B->A)(FST z)) (SND z)`] l5c_opre)
                       THEN
    REWRITE_TAC[SUBTOPOLOGY_TOPSPACE; BOREL_IN_TOPSPACE] THEN BETA_TAC THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `b:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(b:A->bool) SUBSET topspace top` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`mu:A measure_space`; `b:A->bool`]
          MEASURE_FINITE_SUBSET_CARRIER) THEN
        ASM_SIMP_TAC[MEASURE_NULL_IMP_FINITE];
        ALL_TAC] THEN
      MATCH_MP_TAC l5c_null_sections THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[measure_ae] THEN EXISTS_TAC `{}:B->bool` THEN
      ASM_REWRITE_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY; IN_ELIM_THM;
                      TOPSPACE_PROD_TOPOLOGY; IN_CROSS; FST; SND] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "li" (MP_TAC o SPECL [`(g:B->A) a`; `b:A->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE; SUBSET; IN_IMAGE];
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[measure_null]) THEN
      ASM_SIMP_TAC[measure_null];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      MP_TAC(SPEC `s:A->bool` th)) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY]);;

let RING_GL2_UPPER_TRIANGULAR_INV = prove
 (`!(r:A ring) a b d.
     ring_unit r a /\ b IN ring_carrier r /\ ring_unit r d
     ==> ring_mat2 a b (ring_0 r) d IN
           group_carrier(general_linear_group r:(A^2^2)group) /\
         ring_matrix_inv r (ring_mat2 a b (ring_0 r) d) =
         ring_mat2 (ring_inv r a)
          (ring_neg r (ring_mul r (ring_mul r (ring_inv r a) b)
                                  (ring_inv r d)))
          (ring_0 r) (ring_inv r d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ (d:A) IN ring_carrier r /\
    ring_inv r a IN ring_carrier r /\ ring_inv r d IN ring_carrier r /\
    ring_mul r a (ring_inv r a) = ring_1 r /\
    ring_mul r d (ring_inv r d) = ring_1 r /\
    ring_unit r (ring_inv r a) /\ ring_unit r (ring_inv r d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV;
                 RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y z:A. y IN ring_carrier r /\ ring_unit r x /\ ring_unit r z
              ==> ring_mat2 x y (ring_0 r) z IN
                  group_carrier(general_linear_group r:(A^2^2)group)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_MATRIX_DET_MAT2; RING_UNIT_IN_CARRIER;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^2^2)group`;
    `ring_mat2 a b (ring_0 r) d:A^2^2`;
    `ring_mat2 (ring_inv r a)
      (ring_neg r (ring_mul r (ring_mul r (ring_inv r a) b) (ring_inv r d)))
      (ring_0 r) (ring_inv r d):A^2^2`] GROUP_LINV_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 o lhand o snd)
      THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_0]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ]
      THEN
  SUBGOAL_THEN
   `ring_mul (r:A ring) a
     (ring_neg r (ring_mul r (ring_mul r (ring_inv r a) b) (ring_inv r d))) =
    ring_neg r (ring_mul r (ring_mul r a (ring_inv r a))
                           (ring_mul r b (ring_inv r d)))`
  SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let RING_GL2_UPPER_TRIANGULAR_DECOMP = prove
 (`!(r:A ring) (g:A^2^2).
     g IN group_carrier(general_linear_group r) /\ g$2$1 = ring_0 r
     ==> g = ring_mat2 (g$1$1) (g$1$2) (ring_0 r) (g$2$2) /\
         ring_unit r (g$1$1) /\ ring_unit r (g$2$2) /\
         g$1$2 IN ring_carrier r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A^2^2) = ring_mat2 (g$1$1) (g$1$2) (ring_0 r) (g$2$2)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_mat2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group r)` THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `ring_unit (r:A ring)
     (ring_matrix_det r
       (ring_mat2 ((g:A^2^2)$1$1) (g$1$2) (ring_0 r) (g$2$2)))` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_RZERO; RING_SUB_RZERO;
               RING_MUL; RING_UNIT_MUL_EQ]);;

let RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES = prove
 (`!(r:A ring) (g:A^2^2).
     g IN group_carrier(general_linear_group r) /\ g$2$1 = ring_0 r
     ==> ring_unit r (g$1$1) /\ ring_unit r (g$2$2) /\
         g$1$2 IN ring_carrier r /\
         ring_matrix_inv r g =
         ring_mat2 (ring_inv r (g$1$1))
          (ring_neg r (ring_mul r (ring_mul r (ring_inv r (g$1$1)) (g$1$2))
                                  (ring_inv r (g$2$2))))
          (ring_0 r) (ring_inv r (g$2$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o MATCH_MP
      RING_GL2_UPPER_TRIANGULAR_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_inv r (g:A^2^2) =
    ring_matrix_inv r (ring_mat2 (g$1$1) (g$1$2) (ring_0 r) (g$2$2))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN ASM_MESON_TAC[RING_GL2_UPPER_TRIANGULAR_DECOMP];
    ASM_SIMP_TAC[RING_GL2_UPPER_TRIANGULAR_INV]]);;

let ADELE_BOREL_COORD_CONTINUOUS =
  let lemma_phi_cont_gen = prove
   (`!(r:A ring) (ta:A topology) (ti:A topology).
       topological_ring r ta /\ topological_group (unit_group r) ti /\
       continuous_map (ti,ta) (\x. x)
       ==> continuous_map
            (prod_topology (prod_topology ti ti) ta,general_linear_topology r
                ta)
            (\z:(A#A)#A. ring_mat2 (FST(FST z)) (ring_mul r (FST(FST z)) (SND
                z))
                                   (ring_0 r) (SND(FST z)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring; topological_group;
      UNIT_GROUP] THEN STRIP_TAC THEN
    ABBREV_TAC `X = prod_topology (prod_topology (ti:A topology) ti) (ta:A
        topology)` THEN
    SUBGOAL_THEN
     `!z:(A#A)#A. z IN topspace X
        ==> ring_unit r (FST(FST z)) /\ ring_unit r (SND(FST z)) /\
            SND z IN ring_carrier r`
    ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN
      ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM; IN_CROSS;
                      IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:(A#A)#A->A. continuous_map (X,ti) f
        ==> continuous_map (X,ta) f /\
            continuous_map (X,ta) (\z. ring_inv r (f z))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MP_TAC(ISPECL [`X:((A#A)#A)topology`; `ti:A topology`; `ta:A topology`;
                       `f:(A#A)#A->A`; `\x:A. x`] CONTINUOUS_MAP_COMPOSE);
        MP_TAC(ISPECL [`X:((A#A)#A)topology`; `ti:A topology`; `ta:A topology`;
                       `(ring_inv r) o (f:(A#A)#A->A)`; `\x:A. x`]
                      CONTINUOUS_MAP_COMPOSE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `ti:A topology` THEN ASM_REWRITE_TAC[];
          ALL_TAC]] THEN
      ASM_REWRITE_TAC[o_DEF; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (X,ti) (\z:(A#A)#A. FST(FST z)) /\
      continuous_map (X,ti) (\z:(A#A)#A. SND(FST z)) /\
      continuous_map (X,ta) (\z:(A#A)#A. SND z) /\
      continuous_map (X,ta) (SND:(A#A)#A->A)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN
      SIMP_TAC[CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND; CONTINUOUS_MAP_FST;
               CONTINUOUS_MAP_SND; CONTINUOUS_MAP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (X,ta) (\z:(A#A)#A. FST(FST z)) /\
      continuous_map (X,ta) (\z:(A#A)#A. SND(FST z)) /\
      continuous_map (X,ta) (\z:(A#A)#A. ring_inv r (FST(FST z))) /\
      continuous_map (X,ta) (\z:(A#A)#A. ring_inv r (SND(FST z)))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
        `continuous_map (X,ti) (\z:(A#A)#A. SND(FST z))`))) THEN
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
        `continuous_map (X,ti) (\z:(A#A)#A. FST(FST z))`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (X,ta) (\z:(A#A)#A. ring_mul r (FST(FST z)) (SND z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (X,ta) (\z:(A#A)#A. ring_neg r (ring_mul r (ring_mul r
        (ring_inv r (FST(FST z))) (ring_mul r (FST(FST z)) (SND z)))
        (ring_inv r (SND(FST z)))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN
      ASM_REWRITE_TAC[topological_ring] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (X,ta) (\z:(A#A)#A. ring_0 (r:A ring))`
        ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
    SUBGOAL_THEN
     `!z:(A#A)#A. z IN topspace X
        ==> ring_mat2 (FST(FST z)) (ring_mul r (FST(FST z)) (SND z)) (ring_0 r)
            (SND(FST z))
            IN group_carrier(general_linear_group r:(A^2^2)group) /\
            ring_matrix_inv r (ring_mat2 (FST(FST z)) (ring_mul r (FST(FST z))
                (SND z)) (ring_0 r) (SND(FST z))) =
            ring_mat2 (ring_inv r (FST(FST z)))
             (ring_neg r (ring_mul r (ring_mul r (ring_inv r (FST(FST z)))
                  (ring_mul r (FST(FST z)) (SND z))) (ring_inv r (SND(FST z)))))
             (ring_0 r) (ring_inv r (SND(FST z)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:(A#A)#A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(z:(A#A)#A) IN topspace X`)) THEN
      STRIP_TAC THEN MATCH_MP_TAC RING_GL2_UPPER_TRIANGULAR_INV THEN
      ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DIMINDEX_2; ARITH_RULE
     `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 <=>
      (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\z:(A#A)#A. (ring_mat2 (ring_inv r (FST(FST z)))
             (ring_neg r (ring_mul r (ring_mul r (ring_inv r (FST(FST z)))
                  (ring_mul r (FST(FST z)) (SND z))) (ring_inv r (SND(FST z)))))
             (ring_0 r) (ring_inv r (SND(FST z))):A^2^2)$i$j` THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
    SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[])
        in
  prove
   (`!k:A ring.
       number_field k
       ==> continuous_map
            (prod_topology (prod_topology (idele_topology k) (idele_topology k))
                           (adele_topology k),
             subtopology
              (general_linear_topology (adele_ring k) (adele_topology k))
              {g | g IN group_carrier(general_linear_group (adele_ring k)) /\
                   g$2$1 = ring_0 (adele_ring k)})
            (\z. ring_mat2 (FST(FST z))
                           (ring_mul (adele_ring k) (FST(FST z)) (SND z))
                           (ring_0 (adele_ring k)) (SND(FST z)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map
       (prod_topology (prod_topology (idele_topology k) (idele_topology k))
                      (adele_topology k),
        general_linear_topology (adele_ring k) (adele_topology k))
       (\z. ring_mat2 (FST(FST z))
                      (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND z))
                      (ring_0 (adele_ring k)) (SND(FST z)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC lemma_phi_cont_gen THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; TOPOLOGICAL_GROUP_IDELES;
                   CONTINUOUS_MAP_IDELE_INCLUSION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let ADELE_BOREL_COORD_HOMEOMORPHIC_MAPS =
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
  let lemma_idele_cont = prove
   (`!(k:A ring) (top:B topology)
      (f:B->(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))).
       number_field k /\
       continuous_map (top,adele_topology k) f /\
       continuous_map (top,adele_topology k)
                      (\x. ring_inv (adele_ring k) (f x)) /\
       (!x. x IN topspace top ==> ring_unit (adele_ring k) (f x))
       ==> continuous_map (top,idele_topology k) f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:B. x IN topspace top
            ==> ring_unit (infinite_adele_ring (k:A ring)) (FST(f x)) /\
                ring_unit (finite_adele_ring (ring_of_integers k)) (SND(f x)) /\
                ring_inv (finite_adele_ring (ring_of_integers k)) (SND(f x)) =
                SND(ring_inv (adele_ring k) (f x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[ADELE_RING_UNIT_FST; ADELE_RING_UNIT_SND] THEN
      MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                     `finite_adele_ring (ring_of_integers (k:A ring))`]
                    RING_HOMOMORPHISM_SND) THEN
      REWRITE_TAC[GSYM adele_ring] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
      MATCH_MP_TAC lfin THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; o_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
        MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
        EXISTS_TAC `SND o (\x:B. ring_inv (adele_ring (k:A ring)) (f x))` THEN
        ASM_SIMP_TAC[o_THM] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]]]) in
  let lemma_theta_cont = prove
   (`!k:A ring.
       number_field k
       ==> continuous_map
            (subtopology
              (general_linear_topology (adele_ring k) (adele_topology k))
              {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                  ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                  (adele_ring k)) /\
                   g$2$1 = ring_0 (adele_ring k)},
             prod_topology (prod_topology (idele_topology k) (idele_topology k))
                           (adele_topology k))
            (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2. ((g$1$1,g$2$2),
                 ring_mul (adele_ring k) (ring_inv (adele_ring k) (g$1$1))
                     (g$1$2)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    ABBREV_TAC
     `Bt = subtopology
       (general_linear_topology (adele_ring k) (adele_topology k))
       {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring
           k)) /\
            g$2$1 = ring_0 (adele_ring (k:A ring))}` THEN
    SUBGOAL_THEN
     `!g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2. g IN topspace Bt
        ==> g IN group_carrier(general_linear_group (adele_ring k)) /\
            g$2$1 = ring_0 (adele_ring (k:A ring))`
    ASSUME_TAC THENL
     [EXPAND_TAC "Bt" THEN
      SIMP_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_INTER;
               IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map (Bt,adele_topology k)
                (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2. g$i$j) /\
                continuous_map (Bt,adele_topology k)
                 (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                     ->A->bool)->bool))^2^2. (ring_matrix_inv (adele_ring (k:A
                     ring)) g)$i$j)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "Bt" THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
       [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`; `i:num`; `j:num`]
       CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[DIMINDEX_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (Bt,adele_topology k)
       (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool))^2^2. ring_inv (adele_ring k) (g$1$1)) /\
      continuous_map (Bt,adele_topology k)
       (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool))^2^2. ring_inv (adele_ring (k:A ring)) (g$2$2))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
       [EXISTS_TAC
           `\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2. (ring_matrix_inv (adele_ring (k:A ring))
           g)$1$1`;
        EXISTS_TAC
            `\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2. (ring_matrix_inv (adele_ring (k:A ring))
            g)$2$2`] THEN
      ASM_SIMP_TAC[DIMINDEX_2; ARITH; ring_mat2; LAMBDA_BETA;
          RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES];
      ALL_TAC] THEN
    SIMP_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC lemma_idele_cont THEN
      ASM_SIMP_TAC[DIMINDEX_2; ARITH; RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES];
      MATCH_MP_TAC lemma_idele_cont THEN
      ASM_SIMP_TAC[DIMINDEX_2; ARITH; RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES];
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN
      ASM_SIMP_TAC[DIMINDEX_2; ARITH]]) in
  prove
   (`!k:A ring.
       number_field k
       ==> homeomorphic_maps
            (prod_topology (prod_topology (idele_topology k) (idele_topology k))
                           (adele_topology k),
             subtopology
              (general_linear_topology (adele_ring k) (adele_topology k))
              {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                  ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                  (adele_ring k)) /\
                   g$2$1 = ring_0 (adele_ring k)})
            ((\z. ring_mat2 (FST(FST z))
                            (ring_mul (adele_ring k) (FST(FST z)) (SND z))
                            (ring_0 (adele_ring k)) (SND(FST z))),
             (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                 ->bool)->bool))^2^2. ((g$1$1,g$2$2),
                 ring_mul (adele_ring k) (ring_inv (adele_ring k) (g$1$1))
                          (g$1$2))))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[homeomorphic_maps; ADELE_BOREL_COORD_CONTINUOUS;
        lemma_theta_cont] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                TOPSPACE_PROD_TOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
    REWRITE_TAC[INST_TYPE
        [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))`,`:A`;
        `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`,`:B`] FORALL_PAIR_THM] THEN
    REWRITE_TAC[INST_TYPE
        [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`,`:A`;
        `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`,`:B`] FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_CROSS] THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY; IN_ELIM_THM]
        THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
         [`a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`;
         `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`;
         `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`] THEN STRIP_TAC THEN
      REWRITE_TAC[ring_mat2] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
          PAIR_EQ] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID;
                   RING_UNIT_IN_CARRIER];
      X_GEN_TAC
          `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`;
          `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2`] RING_GL2_UPPER_TRIANGULAR_DECOMP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID;
                   RING_UNIT_IN_CARRIER] THEN
      ASM_SMT_TAC[RING_GL2_UPPER_TRIANGULAR_DECOMP]]);;

let ADELE_BOREL_TOPOLOGY_PROPERTIES = prove
 (`!k:A ring.
     number_field k
     ==> locally_compact_space (subtopology
            (general_linear_topology (adele_ring k) (adele_topology k))
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring k)) /\
                 g$2$1 = ring_0 (adele_ring k)}) /\ hausdorff_space
                     (subtopology
            (general_linear_topology (adele_ring k) (adele_topology k))
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring k)) /\
                 g$2$1 = ring_0 (adele_ring k)}) /\ second_countable
                     (subtopology
            (general_linear_topology (adele_ring k) (adele_topology k))
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring k)) /\
                 g$2$1 = ring_0 (adele_ring k)})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_BOREL_COORD_HOMEOMORPHIC_MAPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_HOMEOMORPHIC_SPACE)
      THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP HOMEOMORPHIC_LOCALLY_COMPACT_SPACE th)]) THEN
    ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_ADELE_TOPOLOGY];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP HOMEOMORPHIC_HAUSDORFF_SPACE th)]) THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_PROD_TOPOLOGY;
        HAUSDORFF_SPACE_IDELE_TOPOLOGY;
                 HAUSDORFF_SPACE_ADELE_TOPOLOGY];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`\z. ring_mat2 (FST(FST z))
                    (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND z))
                    (ring_0 (adele_ring k)) (SND(FST z))`;
     `prod_topology (prod_topology (idele_topology k) (idele_topology k))
                    (adele_topology (k:A ring))`]
     SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HOMEOMORPHIC_IMP_SURJECTIVE_MAP))
        THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_IMP_OPEN_MAP; HOMEOMORPHIC_IMP_CONTINUOUS_MAP;
                 HOMEOMORPHIC_IMP_SURJECTIVE_MAP;
                     SECOND_COUNTABLE_PROD_TOPOLOGY;
                 SECOND_COUNTABLE_IDELE_TOPOLOGY;
                     SECOND_COUNTABLE_ADELE_TOPOLOGY]]);;

let RING_GL2_UPPER_TRIANGULAR_SUBGROUP = prove
 (`!r:A ring.
     {g:A^2^2 | g IN group_carrier(general_linear_group r) /\ g$2$1 = ring_0
         r}
     subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_MATRIX_1_MAT2; ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH];
    SIMP_TAC[RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES; ring_mat2; LAMBDA_BETA;
        DIMINDEX_2; ARITH];
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES)
        THEN
    MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES)
        THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix r (x:A^2^2) /\ ring_matrix r (y:A^2^2)`
    MP_TAC THENL
     [UNDISCH_TAC `(x:A^2^2) IN group_carrier(general_linear_group r)` THEN
      UNDISCH_TAC `(y:A^2^2) IN group_carrier(general_linear_group r)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_MUL_2 th])] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_UNIT_IN_CARRIER; RING_MUL; RING_0]]);;

let ADELE_IDELE_PROD_HAAR_MEASURE = prove
 (`!(k:A ring)
     (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
     ->bool)) measure_space)
     (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
     ->bool)) measure_space).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) ma
     ==> haar_measure
          (prod_group (prod_group (unit_group(adele_ring k))
                                  (unit_group(adele_ring k)))
                      (ring_additive_group(adele_ring k)))
          (prod_topology (prod_topology (idele_topology k) (idele_topology k))
                         (adele_topology k))
          (prod_measure (prod_measure mi mi) ma)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN
  ASM_SIMP_TAC[HAAR_MEASURE_PROD_GROUP; SECOND_COUNTABLE_PROD_TOPOLOGY;
               SECOND_COUNTABLE_IDELE_TOPOLOGY;
                   SECOND_COUNTABLE_ADELE_TOPOLOGY]);;

let ADELE_BOREL_COORD_PUSHFORWARD_RADON = prove
 (`!(k:A ring)
     (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
     ->bool)) measure_space)
     (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
     ->bool)) measure_space).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) ma
     ==> radon_measure
          (subtopology
            (general_linear_topology (adele_ring k) (adele_topology k))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                ->A->bool)->bool))^2^2 | g IN
                group_carrier(general_linear_group (adele_ring k)) /\
                 g$2$1 = ring_0 (adele_ring k)})
          (pushforward_measure (\z. ring_mat2 (FST(FST z))
                         (ring_mul (adele_ring k) (FST(FST z)) (SND z))
                         (ring_0 (adele_ring k)) (SND(FST z)))
                             {g:(((A->complex)->complex)#((A->bool)->(num->A
                             ->bool)#(num->A->bool)->bool))^2^2 | g IN
                             group_carrier(general_linear_group (adele_ring
                             k)) /\
                 g$2$1 = ring_0 (adele_ring k)} (prod_measure (prod_measure mi
                     mi) ma))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace(subtopology
      (general_linear_topology (adele_ring k) (adele_topology k))
          {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
          (adele_ring k)) /\
                 g$2$1 = ring_0 (adele_ring k)}) =
                     {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2 | g IN
                     group_carrier(general_linear_group (adele_ring k)) /\
                 g$2$1 = ring_0 (adele_ring k)}`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC THEN
  EXISTS_TAC
   `prod_topology (prod_topology (idele_topology k) (idele_topology k))
                  (adele_topology (k:A ring))` THEN
  EXISTS_TAC
   `\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2. ((g$1$1,g$2$2),
       ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) (g$1$1))
                (g$1$2))` THEN
  ASM_SIMP_TAC[ADELE_BOREL_COORD_HOMEOMORPHIC_MAPS] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space`;
      `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space`]
    ADELE_IDELE_PROD_HAAR_MEASURE) THEN
  ASM_SIMP_TAC[haar_measure]);;

let ADELE_BOREL_COORD_PUSHFORWARD_HAAR =
  let lemma_phi_mul = prove
   (`!(r:A ring) a b x a0 b0 x0.
       ring_unit r a /\ ring_unit r b /\ x IN ring_carrier r /\
       ring_unit r a0 /\ ring_unit r b0 /\ x0 IN ring_carrier r
       ==> ring_matrix_mul r (ring_mat2 a0 (ring_mul r a0 x0) (ring_0 r) b0)
                             (ring_mat2 a (ring_mul r a x) (ring_0 r) b) =
           ring_mat2 (ring_mul r a0 a)
            (ring_mul r (ring_mul r a0 a)
              (ring_add r x (ring_mul r (ring_mul r (ring_inv r a) b) x0)))
            (ring_0 r) (ring_mul r b0 b)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:A) IN ring_carrier r /\ (b:A) IN ring_carrier r /\
      (a0:A) IN ring_carrier r /\ (b0:A) IN ring_carrier r /\
      ring_inv r (a:A) IN ring_carrier r /\
      ring_mul r (ring_inv r a) a = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD; RING_0;
                 RING_MAT2_EQ] THEN
    RING_TAC) in
  let lemma_btop_group = prove
   (`!k:A ring.
       number_field k
       ==> topological_group
            (subgroup_generated (general_linear_group (adele_ring k))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring k)) /\
                   g$2$1 = ring_0 (adele_ring k)})
            (subtopology
              (general_linear_topology (adele_ring k) (adele_topology k))
                  {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                  ->A->bool)->bool))^2^2 | g IN
                  group_carrier(general_linear_group (adele_ring k)) /\
                   g$2$1 = ring_0 (adele_ring k)})`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
    REWRITE_TAC[RING_GL2_UPPER_TRIANGULAR_SUBGROUP] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring]) in
  let lemma_phi_lmul = prove
   (`!(r:A ring) a b x a0 b0 x0.
       ring_unit r a /\ ring_unit r b /\ x IN ring_carrier r /\
       ring_unit r a0 /\ ring_unit r b0 /\ x0 IN ring_carrier r
       ==> ring_matrix_mul r (ring_mat2 a0 (ring_mul r a0 x0) (ring_0 r) b0)
                             (ring_mat2 a (ring_mul r a x) (ring_0 r) b) =
           ring_mat2 (ring_mul r a0 a)
            (ring_mul r (ring_mul r a0 a)
              (ring_add r (ring_mul r (ring_mul r (ring_inv r a) b) x0) x))
            (ring_0 r) (ring_mul r b0 b)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[lemma_phi_mul] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_MESON_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER]) in
  let lemma_g_cont = prove
   (`!(k:A ring)
       (x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))).
       number_field k /\ x0 IN ring_carrier(adele_ring (k:A ring))
       ==> continuous_map (prod_topology (idele_topology (k:A ring))
           (idele_topology k),adele_topology k)
            (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)). ring_mul (adele_ring (k:A ring))
                (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
                    ring)) (FST p)) (SND p)) x0) /\
           continuous_map (prod_topology (idele_topology (k:A ring))
               (idele_topology k),adele_topology k)
            (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)). group_inv
                (ring_additive_group(adele_ring (k:A ring)))
               (ring_mul (adele_ring (k:A ring))
                (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
                    ring)) (FST p)) (SND p)) x0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (idele_topology (k:A ring)) (idele_topology
         k),idele_topology k)
       (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)). group_mul (unit_group(adele_ring (k:A ring)))
          (group_inv (unit_group(adele_ring (k:A ring))) (FST p)) (SND p))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_FST];
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (idele_topology (k:A ring)) (idele_topology
         k),adele_topology k)
       (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)). ring_mul (adele_ring (k:A ring)) (ring_inv
           (adele_ring (k:A ring)) (FST p)) (SND p))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`prod_topology (idele_topology (k:A ring)) (idele_topology
         k)`; `idele_topology (k:A ring)`;
        `adele_topology (k:A ring)`;
        `\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)). ring_mul (adele_ring (k:A ring)) (ring_inv
            (adele_ring (k:A ring)) (FST p)) (SND p)`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool)). x`] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (idele_topology (k:A ring)) (idele_topology
         k),adele_topology k)
       (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
           ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)). ring_mul (adele_ring (k:A ring))
          (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring))
              (FST p)) (SND p)) x0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MP_TAC(ISPECL [`prod_topology (idele_topology (k:A ring)) (idele_topology
        k)`; `adele_topology (k:A ring)`;
        `adele_topology (k:A ring)`;
        `\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)). ring_mul (adele_ring (k:A ring))
           (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring))
               (FST p)) (SND p)) x0`;
        `ring_neg (adele_ring (k:A ring))`] CONTINUOUS_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[o_DEF]) in
  let lemma_rho_shear = prove
   (`!(k:A ring)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))).
       number_field k /\
       haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k) mi /\
       haar_measure (ring_additive_group(adele_ring (k:A ring))) (adele_topology
           k) ma /\
       x0 IN ring_carrier(adele_ring (k:A ring))
       ==> pushforward_measure
            (\z. FST z,ring_add (adele_ring (k:A ring))
                ((\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                ->A->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)). ring_mul (adele_ring (k:A ring))
                (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
                ring)) (FST p)) (SND p)) x0) (FST z)) (SND z))
            (measure_carrier(prod_measure
                (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi) CROSS ring_carrier(adele_ring
                (k:A ring)))
            (prod_measure (prod_measure
                (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi) ma) =
           prod_measure (prod_measure
               (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool)) measure_space) mi) ma`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `second_countable (idele_topology (k:A ring)) /\
                  second_countable (adele_topology (k:A ring)) /\
                  second_countable (prod_topology (idele_topology (k:A ring))
                      (idele_topology k))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
        SECOND_COUNTABLE_ADELE_TOPOLOGY; SECOND_COUNTABLE_PROD_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `unit_group(adele_ring
        (k:A ring))`; `idele_topology (k:A ring)`;
      `idele_topology (k:A ring)`;
          `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)) measure_space`] HAAR_MEASURE_PROD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi) /\
                  sigma_finite_measure
                      (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)) measure_space)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi) = topspace (prod_topology (idele_topology
        (k:A ring)) (idele_topology k)) /\
                  (!u. open_in (prod_topology (idele_topology (k:A ring))
                      (idele_topology k)) u ==> u IN measure_sets (prod_measure
                      (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)) measure_space) mi))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (prod_group (unit_group(adele_ring (k:A ring)))
         (unit_group(adele_ring (k:A ring)))) (prod_topology (idele_topology
         (k:A ring)) (idele_topology k)) (prod_measure
         (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space) mi)` THEN
      SIMP_TAC[haar_measure; radon_measure] THEN
      SMT_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_additive_group(adele_ring (k:A ring))`; `prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi`;
        `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
        `(\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)). ring_mul (adele_ring (k:A ring)) (ring_mul (adele_ring
        (k:A ring)) (ring_inv (adele_ring (k:A ring)) (FST p)) (SND p)) x0)`]
      PROD_MEASURE_SHEAR) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`;
        `x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`] lemma_g_cont) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure];
      REWRITE_TAC[INST_TYPE
          [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))`,`:A`;
          `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))`,`:B`] FORALL_PAIR_THM] THEN
      ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_CROSS;
        IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`ring_additive_group(adele_ring (k:A ring))`;
         `adele_topology (k:A ring)`;
        `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool)) measure_space`; `prod_topology (idele_topology (k:A ring))
            (idele_topology k)`; `prod_measure
            (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool)) measure_space) mi`;
            `(\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)). ring_mul (adele_ring (k:A ring)) (ring_mul
            (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring)) (FST p))
            (SND p)) x0)`] HAAR_PROD_MEASURE_SHEAR_SETS);
      MP_TAC(ISPECL [`ring_additive_group(adele_ring (k:A ring))`;
          `adele_topology (k:A ring)`;
        `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool)) measure_space`; `prod_topology (idele_topology (k:A ring))
            (idele_topology k)`; `prod_measure
            (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool)) measure_space) mi`;
        `\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)). group_inv (ring_additive_group(adele_ring (k:A
            ring))) ((\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)). ring_mul (adele_ring (k:A ring))
            (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring))
            (FST p)) (SND p)) x0) p)`] HAAR_PROD_MEASURE_SHEAR_SETS)] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))->bool`) THEN
    ASM_REWRITE_TAC[]) in
  let lemma_rho_ltrans = prove
   (`!(k:A ring)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
      (a0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)))
          (b0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))).
       number_field k /\
       haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k) mi /\
       haar_measure (ring_additive_group(adele_ring (k:A ring))) (adele_topology
           k) ma /\
       ring_unit (adele_ring (k:A ring)) a0 /\ ring_unit (adele_ring (k:A ring))
           b0
       ==> pushforward_measure
            (\z. (ring_mul (adele_ring (k:A ring)) a0 (FST(FST z)),
                  ring_mul (adele_ring (k:A ring)) b0 (SND(FST z))),SND z)
            (measure_carrier(prod_measure
                (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi) CROSS measure_carrier ma)
            (prod_measure (prod_measure
                (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi) ma) =
           prod_measure (prod_measure
               (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool)) measure_space) mi) ma`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `second_countable (idele_topology (k:A ring)) /\
                  second_countable (adele_topology (k:A ring)) /\
                  second_countable (prod_topology (idele_topology (k:A ring))
                      (idele_topology k))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
        SECOND_COUNTABLE_ADELE_TOPOLOGY; SECOND_COUNTABLE_PROD_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `unit_group(adele_ring
        (k:A ring))`; `idele_topology (k:A ring)`;
      `idele_topology (k:A ring)`;
          `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)) measure_space`] HAAR_MEASURE_PROD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi) /\
                  sigma_finite_measure
                      (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)) measure_space)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) =
                  {x | ring_unit (adele_ring (k:A ring)) x}` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (unit_group(adele_ring (k:A ring)))
         (idele_topology k) mi` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi`; `prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi`;
        `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
      `\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)). ring_mul (adele_ring (k:A ring)) a0 (FST p),ring_mul
          (adele_ring (k:A ring)) b0 (SND p)`;
      `\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)). ring_mul (adele_ring (k:A ring)) (ring_inv
          (adele_ring (k:A ring)) a0) (FST p),
                       ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring
                           (k:A ring)) b0) (SND p)`]
      PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
     [(ASM_REWRITE_TAC[PROD_MEASURE_CARRIER;
        INST_TYPE
            [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:A`;
            `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:B`] FORALL_PAIR_THM;
        IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_MUL_LINV;
        RING_MUL_RINV; RING_MUL_LID; RING_INV; RING_UNIT_IN_CARRIER]);
      (ASM_REWRITE_TAC[PROD_MEASURE_CARRIER;
        INST_TYPE
            [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:A`;
            `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:B`] FORALL_PAIR_THM;
        IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_MUL_LINV;
        RING_MUL_RINV; RING_MUL_LID; RING_INV; RING_UNIT_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `left_invariant_measure (prod_group (unit_group(adele_ring (k:A
        ring))) (unit_group(adele_ring (k:A ring)))) (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)`
    MP_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    REWRITE_TAC[left_invariant_measure] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC
         `(a0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool)),b0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)))`)) THEN
    SUBGOAL_THEN
     `group_mul (prod_group (unit_group(adele_ring (k:A ring)))
         (unit_group(adele_ring (k:A ring))))
         (a0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)),b0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
         ->A->bool)->bool))) =
      (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)). ring_mul (adele_ring (k:A ring)) a0 (FST p),ring_mul
          (adele_ring (k:A ring)) b0 (SND p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; INST_TYPE
         [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`,`:A`;
         `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`,`:B`]
        FORALL_PAIR_THM; PROD_GROUP; UNIT_GROUP] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PROD_MEASURE_CARRIER; PROD_GROUP; UNIT_GROUP; IN_CROSS;
      IN_ELIM_THM]) in
  let lemma_rho_ls = prove
   (`!(k:A ring)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
      (a0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)))
          (b0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)))
          (x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))).
       number_field k /\
       haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k) mi /\
       haar_measure (ring_additive_group(adele_ring (k:A ring))) (adele_topology
           k) ma /\
       ring_unit (adele_ring (k:A ring)) a0 /\ ring_unit (adele_ring (k:A ring))
           b0 /\ x0 IN ring_carrier(adele_ring (k:A ring))
       ==> pushforward_measure
           (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
           ->bool)#(num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) a0
           (FST(FST z)),ring_mul (adele_ring (k:A ring)) b0 (SND(FST
           z))),ring_add (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A
           ring)) (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
           ring)) (FST(FST z))) (SND(FST z))) x0) (SND z))
           (measure_carrier(prod_measure (prod_measure
           (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space) mi)
           (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space))) (prod_measure (prod_measure
           (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space) mi)
           (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space)) = prod_measure (prod_measure
           (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space) mi)
           (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) = ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring (k:A ring)))
         (adele_topology k) ma` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) =
                  {x | ring_unit (adele_ring (k:A ring)) x}` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (unit_group(adele_ring (k:A ring)))
         (idele_topology k) mi` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
      `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)) measure_space`;
          `x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))`] lemma_rho_shear) THEN
    MP_TAC(SPECL [`k:A ring`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
      `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)) measure_space`;
          `a0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))`;
          `b0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))`] lemma_rho_ltrans) THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
        [`(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). FST z,ring_add (adele_ring (k:A ring))
        (ring_mul (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring))
        (ring_inv (adele_ring (k:A ring)) (FST(FST z))) (SND(FST z))) x0) (SND
        z))`; `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) a0
        (FST(FST z)),ring_mul (adele_ring (k:A ring)) b0 (SND(FST z))),SND z)`;
        `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) a0
        (FST(FST z)),ring_mul (adele_ring (k:A ring)) b0 (SND(FST z))),ring_add
        (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring)) (ring_mul
        (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring)) (FST(FST z)))
        (SND(FST z))) x0) (SND z))`;
        `(({x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)) | ring_unit (adele_ring (k:A ring)) x} CROSS
        {x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) | ring_unit (adele_ring (k:A ring)) x}) CROSS
        ring_carrier(adele_ring (k:A ring)))`;
        `(({x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)) | ring_unit (adele_ring (k:A ring)) x} CROSS
        {x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) | ring_unit (adele_ring (k:A ring)) x}) CROSS
        ring_carrier(adele_ring (k:A ring)))`; `prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)`]
      PUSHFORWARD_MEASURE_COMPOSE) THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INST_TYPE
         [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))`,`:A`;
         `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`,`:B`] FORALL_PAIR_THM] THEN REWRITE_TAC[INST_TYPE
         [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`,`:A`;
         `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))`,`:B`] FORALL_PAIR_THM] THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_UNIT_MUL; RING_ADD; RING_MUL; RING_INV;
        RING_UNIT_IN_CARRIER];
      SIMP_TAC[EQ_SYM_EQ]]) in
  let lemma_ls_maps = prove
   (`!(r:A ring) a0 b0 x0 a b c.
       ring_unit r a0 /\ ring_unit r b0 /\ x0 IN ring_carrier r /\
       ring_unit r a /\ ring_unit r b /\ c IN ring_carrier r
       ==> ring_unit r (ring_mul r a0 a) /\ ring_unit r (ring_mul r b0 b) /\
           ring_add r (ring_mul r (ring_mul r (ring_inv r a) b) x0) c IN
           ring_carrier r`,
    MESON_TAC[RING_UNIT_MUL; RING_ADD; RING_MUL; RING_INV;
      RING_UNIT_IN_CARRIER]) in
  let lemma_kappa_linv = prove
   (`!(k:A ring)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space).
       number_field k /\
       haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k) mi /\
       haar_measure (ring_additive_group(adele_ring (k:A ring))) (adele_topology
           k) ma
       ==> left_invariant_measure
            (subgroup_generated (general_linear_group (adele_ring (k:A ring)))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                ring))})
            (pushforward_measure
                (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                ->A->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)))#(((A->complex)->complex)#((A
                ->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_mat2
                (FST(FST z)) (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND
                z)) (ring_0 (adele_ring (k:A ring))) (SND(FST z)))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                ring))} (prod_measure (prod_measure
                (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi)
                (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `topspace(subtopology (general_linear_topology (adele_ring (k:A ring))
         (adele_topology k))
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring
            (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) =
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
            (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`
            ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` ADELE_BOREL_COORD_HOMEOMORPHIC_MAPS) THEN
    ASM_REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z. z IN topspace(prod_topology (prod_topology (idele_topology
        (k:A ring)) (idele_topology k)) (adele_topology k)) ==>
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring
        (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring)))
        (SND(FST z))) z IN
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`
    (ASSUME_TAC o BETA_RULE) THENL
     [MP_TAC(ISPECL [`prod_topology (prod_topology (idele_topology (k:A ring))
         (idele_topology k)) (adele_topology k)`;
        `subtopology (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k))
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
            (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
            ring))}`;
        `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num
            ->A->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
            (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring
            (k:A ring))) (SND(FST z)))`] CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)
            THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)) = topspace (prod_topology (prod_topology
        (idele_topology (k:A ring)) (idele_topology k)) (adele_topology k))`
        ASSUME_TAC THENL
     [MP_TAC(SPECL [`k:A ring`;
         `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space`;
        `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool)) measure_space`] ADELE_IDELE_PROD_HAAR_MEASURE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[haar_measure; radon_measure];
      ALL_TAC] THEN
    MP_TAC(ISPEC `adele_ring (k:A ring)` RING_GL2_UPPER_TRIANGULAR_SUBGROUP)
        THEN DISCH_TAC
        THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ASM_REWRITE_TAC[left_invariant_measure] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
         [`(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
         ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
         (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A
         ring))) (SND(FST z)))`;
         `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
         ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`; `prod_measure
         (prod_measure
         (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space) mi)
         (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space)`] PUSHFORWARD_MEASURE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC
        `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a0 b0 x0. ring_unit (adele_ring (k:A ring)) a0 /\ ring_unit (adele_ring
         (k:A ring)) b0 /\
                 x0 IN ring_carrier(adele_ring (k:A ring)) /\
                 ring_mat2 a0 (ring_mul (adele_ring (k:A ring)) a0 x0) (ring_0
                     (adele_ring (k:A ring))) b0 = b`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`adele_ring (k:A ring)`;
         `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2`] RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES) THEN
      UNDISCH_TAC
          `(b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2) IN
          {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring
          (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
          [`(b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)$1$1`;
          `(b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)$2$2`;
        `ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring))
            ((b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2)$1$1)) (b$1$2)`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
        FIRST_X_ASSUM(MP_TAC o SPEC
            `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2`) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND]];
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    MP_TAC(ISPECL
        [`(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
        (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A
        ring))) (SND(FST z)))`;
      `(ring_matrix_mul (adele_ring (k:A ring))
         (ring_mat2 a0 (ring_mul (adele_ring (k:A ring)) a0 x0) (ring_0
             (adele_ring (k:A ring))) b0)
         :(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
             ->bool))^2^2->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2)`;
      `\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)).
          (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
          ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
          (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A
          ring))) (SND(FST z)))
          ((\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
          ->bool)#(num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) a0
          (FST(FST z)),ring_mul (adele_ring (k:A ring)) b0 (SND(FST
          z))),ring_add (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A
          ring)) (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
          ring)) (FST(FST z))) (SND(FST z))) x0) (SND z)) z)`;
          `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
          (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`;
          `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
          (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`;
          `prod_measure (prod_measure
          (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space) mi)
          (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space)`]
      PUSHFORWARD_MEASURE_COMPOSE) THEN
    REWRITE_TAC[ASSUME `measure_carrier (prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)) = topspace (prod_topology (prod_topology
        (idele_topology (k:A ring)) (idele_topology k)) (adele_topology k))`]
        THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_ACCEPT_TAC;
        UNDISCH_TAC
            `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
            (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}
            subgroup_of general_linear_group (adele_ring (k:A ring))` THEN
        REWRITE_TAC[subgroup_of; CONJUNCT2(CONJUNCT2(CONJUNCT2
          GENERAL_LINEAR_GROUP))] THEN
        DISCH_THEN(fun th -> X_GEN_TAC
            `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2` THEN DISCH_TAC THEN
          MATCH_MP_TAC(last(CONJUNCTS th))) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[INST_TYPE
            [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))`,`:A`;
            `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:B`] FORALL_PAIR_THM] THEN REWRITE_TAC[INST_TYPE
            [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:A`;
            `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:B`] FORALL_PAIR_THM] THEN
        ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY;
          TOPSPACE_ADELE_TOPOLOGY; IN_CROSS; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `adele_ring (k:A ring)`
            lemma_phi_lmul) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`k:A ring`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
        `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
      `a0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))`;
          `b0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))`;
          `x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))`] lemma_rho_ls) THEN
    MP_TAC(ISPECL
        [`(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) a0
        (FST(FST z)),ring_mul (adele_ring (k:A ring)) b0 (SND(FST z))),ring_add
        (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring)) (ring_mul
        (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring)) (FST(FST z)))
        (SND(FST z))) x0) (SND z))`;
        `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
        (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A
        ring))) (SND(FST z)))`;
        `\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)).
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring
        (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring)))
        (SND(FST z)))
        ((\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) a0
        (FST(FST z)),ring_mul (adele_ring (k:A ring)) b0 (SND(FST z))),ring_add
        (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring)) (ring_mul
        (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring)) (FST(FST z)))
        (SND(FST z))) x0) (SND z)) z)`;
      `measure_carrier (prod_measure (prod_measure
          (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space) mi)
          (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space))`;
          `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
          (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`;
          `prod_measure (prod_measure
          (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space) mi)
          (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)) measure_space)`]
      PUSHFORWARD_MEASURE_COMPOSE) THEN
    REWRITE_TAC[ASSUME `measure_carrier (prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)) = topspace (prod_topology (prod_topology
        (idele_topology (k:A ring)) (idele_topology k)) (adele_topology k))`]
        THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC] THEN
      REWRITE_TAC[INST_TYPE
          [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))`,`:A`;
          `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))`,`:B`] FORALL_PAIR_THM] THEN REWRITE_TAC[INST_TYPE
          [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))`,`:A`;
          `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))`,`:B`] FORALL_PAIR_THM] THEN
      ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY;
        TOPSPACE_ADELE_TOPOLOGY; IN_CROSS; IN_ELIM_THM] THEN
      REWRITE_TAC[GSYM CONJ_ASSOC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPEC `adele_ring (k:A ring)` lemma_ls_maps) THEN
          ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]) in
  let lemma_push_null = prove
   (`!(f:A->B) u (m:A measure_space).
       (!x. x IN measure_carrier m ==> f x IN u) /\
       ~measure_null m (measure_carrier m)
       ==> ~measure_null (pushforward_measure f u m) u`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[measure_null; PUSHFORWARD_MEASURE; IN_ELIM_THM; SUBSET_REFL]
        THEN
    SUBGOAL_THEN `{x | x IN measure_carrier m /\ (f:A->B) x IN u} =
                  measure_carrier m` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_MESON_TAC[measure_null]]) in
  prove
   (`!(k:A ring)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space).
       number_field k /\
       haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k) mi /\
       haar_measure (ring_additive_group(adele_ring (k:A ring))) (adele_topology
           k) ma
       ==> haar_measure
            (subgroup_generated (general_linear_group (adele_ring (k:A ring)))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                ring))})
            (subtopology (general_linear_topology (adele_ring (k:A ring))
                (adele_topology k))
               {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                   ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                   (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                   ring))})
            (pushforward_measure
                (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                ->A->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)))#(((A->complex)->complex)#((A
                ->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_mat2
                (FST(FST z)) (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND
                z)) (ring_0 (adele_ring (k:A ring))) (SND(FST z)))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                ring))} (prod_measure (prod_measure
                (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi)
                (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[haar_measure] THEN
    ASM_SIMP_TAC[lemma_btop_group; ADELE_BOREL_TOPOLOGY_PROPERTIES;
        ADELE_BOREL_COORD_PUSHFORWARD_RADON;
      lemma_kappa_linv] THEN
    MP_TAC(ISPEC `adele_ring (k:A ring)` RING_GL2_UPPER_TRIANGULAR_SUBGROUP)
        THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    SUBGOAL_THEN `!z. z IN measure_carrier (prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)) ==>
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring
        (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring)))
        (SND(FST z))) z IN
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`
    (ASSUME_TAC o BETA_RULE) THENL
     [SUBGOAL_THEN `measure_carrier (prod_measure (prod_measure
         (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space) mi)
         (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space)) = topspace (prod_topology (prod_topology
         (idele_topology (k:A ring)) (idele_topology k)) (adele_topology k))`
         SUBST1_TAC THENL
       [MP_TAC(SPECL [`k:A ring`;
           `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool)) measure_space`;
          `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool)) measure_space`] ADELE_IDELE_PROD_HAAR_MEASURE)
                  THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[haar_measure; radon_measure];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `topspace(subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k))
          {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
              ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring
              (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) =
              {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
              (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
              ring))}` ASSUME_TAC THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPEC `k:A ring` ADELE_BOREL_COORD_HOMEOMORPHIC_MAPS) THEN
      ASM_REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`prod_topology (prod_topology (idele_topology (k:A ring))
          (idele_topology k)) (adele_topology k)`;
        `subtopology (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k))
            {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
            (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
            ring))}`;
        `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num
            ->A->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
            (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring
            (k:A ring))) (SND(FST z)))`] CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)
            THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
        [`(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
        (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A
        ring))) (SND(FST z)))`;
        `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`; `prod_measure
        (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)`] lemma_push_null) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
      `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)) measure_space`] ADELE_IDELE_PROD_HAAR_MEASURE) THEN
    ASM_REWRITE_TAC[haar_measure; left_invariant_measure] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL =
  let lemma_nzd = prove
   (`!(r:A ring) y u t.
       y IN ring_carrier r /\ ring_unit r u /\ ring_unit r t
       ==> ring_matrix_mul r
            (ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_mul r t y) (ring_0 r) (ring_1 r))
              (ring_mat2 u (ring_0 r) (ring_0 r) u))
            (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)) =
           ring_mat2 (ring_mul r u t) (ring_mul r (ring_mul r u t) y)
                     (ring_0 r) u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (t:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
      RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
      RING_MUL_LID; RING_MUL_RID] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A. ring_mul r (ring_mul r a b) c = ring_mul r (ring_mul r c a)
         b`)
    THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(r:A ring) x u t.
       x IN ring_carrier r /\ ring_unit r u /\ ring_unit r t
       ==> ring_matrix_mul r
            (ring_matrix_mul r
              (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
              (ring_mat2 u (ring_0 r) (ring_0 r) u))
            (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)) =
           ring_mat2 (ring_mul r u t)
             (ring_mul r (ring_mul r u t) (ring_mul r (ring_inv r t) x))
             (ring_0 r) u`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_mul r (ring_inv r t) (x:A)`; `u:A`;
                   `t:A`] lemma_nzd) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN `ring_mul r t (ring_mul r (ring_inv r t) x) = (x:A)`
    (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                 RING_UNIT_IN_CARRIER]);;

let ADELE_BOREL_IWASAWA_COORD_CONTINUOUS =
  let lemma_r_cont = prove
   (`!(k:A ring).
       number_field k
       ==> continuous_map (prod_topology (prod_topology (idele_topology (k:A
           ring)) (idele_topology k)) (adele_topology k),prod_topology
           (prod_topology (idele_topology (k:A ring)) (idele_topology k))
           (adele_topology k))
            (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)))#(((A->complex)->complex)#((A
                ->bool)->(num->A->bool)#(num->A->bool)->bool)).
               (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND(FST
                   z)),FST(FST z)),
               ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
                   ring)) (SND(FST z))) (SND z))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (prod_topology (idele_topology (k:A ring))
         (idele_topology k)) (adele_topology k),idele_topology k)
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)). FST(FST z)) /\
      continuous_map (prod_topology (prod_topology (idele_topology (k:A ring))
          (idele_topology k)) (adele_topology k),idele_topology k)
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)). SND(FST z))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FST_OF; MATCH_MP_TAC CONTINUOUS_MAP_SND_OF]
      THEN EXISTS_TAC `idele_topology (k:A ring)` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (prod_topology (idele_topology (k:A ring))
         (idele_topology k)) (adele_topology k),idele_topology k)
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)). group_mul (unit_group(adele_ring
            (k:A ring))) (FST(FST z)) (SND(FST z))) /\
      continuous_map (prod_topology (prod_topology (idele_topology (k:A ring))
          (idele_topology k)) (adele_topology k),idele_topology k)
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)). group_inv (unit_group(adele_ring
            (k:A ring))) (SND(FST z)))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV] THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES];
      REWRITE_TAC[UNIT_GROUP] THEN STRIP_TAC] THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL_PAIRED THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    MP_TAC(ISPECL [`prod_topology (prod_topology (idele_topology (k:A ring))
        (idele_topology k)) (adele_topology k)`; `idele_topology (k:A ring)`;
        `adele_topology (k:A ring)`;
        `\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)). ring_inv (adele_ring (k:A ring))
            (SND(FST z))`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
            ->bool)). x`] CONTINUOUS_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION; o_DEF]) in
  prove
   (`!(k:A ring).
       number_field k
       ==> continuous_map (prod_topology (prod_topology (idele_topology (k:A
           ring)) (idele_topology k)) (adele_topology k),subtopology
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
           ->bool)#(num->A->bool)->bool)). ring_matrix_mul (adele_ring (k:A
           ring)) (ring_matrix_mul (adele_ring (k:A ring)) (ring_mat2 (ring_1
           (adele_ring (k:A ring))) (SND z) (ring_0 (adele_ring (k:A ring)))
           (ring_1 (adele_ring (k:A ring)))) (ring_mat2 (FST(FST z)) (ring_0
           (adele_ring (k:A ring))) (ring_0 (adele_ring (k:A ring))) (FST(FST
           z)))) (ring_mat2 (SND(FST z)) (ring_0 (adele_ring (k:A ring)))
           (ring_0 (adele_ring (k:A ring))) (ring_1 (adele_ring (k:A ring)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
        `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul
        (adele_ring (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A
        ring))) (SND(FST z))) o
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)). (ring_mul (adele_ring (k:A ring)) (FST(FST z))
        (SND(FST z)),FST(FST z)),ring_mul (adele_ring (k:A ring)) (ring_inv
        (adele_ring (k:A ring)) (SND(FST z))) (SND z))` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY;
        TOPSPACE_ADELE_TOPOLOGY; INST_TYPE
            [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))`,`:A`;
            `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:B`] FORALL_PAIR_THM; INST_TYPE
            [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:A`;
            `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`,`:B`] FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
            o_THM;
        FST; SND] THEN
      ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `prod_topology
          (prod_topology (idele_topology (k:A ring)) (idele_topology k))
          (adele_topology k)` THEN
      ASM_SIMP_TAC[lemma_r_cont; ADELE_BOREL_COORD_CONTINUOUS]]);;

let MEASURE_MEASURABLE_LIFT_O_MUL = prove
 (`!(m:A measure_space) (f:A->real) (g:A->real).
     measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
     ==> measure_measurable m (lift o (\x. f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `lift o (f:A->real)`;
                 `lift o (g:A->real)`] MEASURE_MEASURABLE_PASTECART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
    `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `v:real^(1,1)finite_sum` THEN
    REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART];
    REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAPS: multiplication by a unit a   *)
(* of a topological ring is a homeomorphism, with inverse multiplication by  *)
(* a^-1.                                                                     *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAPS = prove
 (`!(r:A ring) top a.
        topological_ring r top /\ ring_unit r a
        ==> homeomorphic_maps (top,top)
                (ring_mul r a,ring_mul r (ring_inv r a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
        THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[homeomorphic_maps] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_HAAR_REAL_INTEGRAL_UNIT_MUL_SCALE: for a Haar measure ma on the     *)
(* adele ring, an idele t and a nonnegative Borel function h, the function x *)
(* |-> h(t^-1 x) is integrable iff h is, and its integral is |t| times that  *)
(* of h.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ADELE_HAAR_REAL_INTEGRAL_UNIT_MUL_SCALE =
  let lemma_mod_int = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (g:A->A)
      (h:A->real).
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_maps (top,top) (f,g) /\
       borel_measurable_map (top,euclidean) (lift o h) /\
       (!x. x IN topspace top ==> &0 <= h x)
       ==> (measure_real_integrable m (\x. h(g x)) <=>
            measure_real_integrable m h) /\
           measure_real_integral m (\x. h(g x)) =
           haar_modulus G top f * measure_real_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `homeomorphic_map (top,top) (f:A->A)` ASSUME_TAC THENL
     [REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `g:A->A` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `f:A->A`] HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `radon_measure top (m:A measure_space)` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (G:A group) top (m:A measure_space)` THEN
      SIMP_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = topspace top`
    ASSUME_TAC THENL
     [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
      SIMP_TAC[radon_measure]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
    SUBGOAL_THEN `(!x:A. x IN topspace top ==> f x IN topspace top) /\
                  (!x:A. x IN topspace top ==> g x IN topspace top)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `continuous_map (top,top) (f:A->A)` THEN
      UNDISCH_TAC `continuous_map (top,top) (g:A->A)` THEN
      SIMP_TAC[continuous_map]; ALL_TAC] THEN
    SUBGOAL_THEN `!s. s SUBSET topspace top
                      ==> {x | x IN topspace top /\ (g:A->A) x IN s} =
                          IMAGE f s`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; SUBSET] THEN
      REPEAT STRIP_TAC THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `(g:A->A) x` THEN ASM_SIMP_TAC[];
        STRIP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (h:A->real)) /\
                  measure_measurable m ((lift o h) o (g:A->A))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL [`top:A topology`; `top:A topology`;
          `m:A measure_space`; `\x:A. x`; `lift o (h:A->real)`]
          MEASURE_MEASURABLE_BOREL_O_CONTINUOUS)) THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX];
        MP_TAC(ISPECL [`top:A topology`; `top:A topology`;
          `m:A measure_space`; `g:A->A`; `lift o (h:A->real)`]
          MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_DEF]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A->A`; `topspace top:A->bool`; `m:A measure_space`;
                   `h:A->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_SCALED_MEASURE_NONNEG THEN
    MP_TAC(ISPECL [`g:A->A`; `topspace top:A->bool`; `m:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_PUSHFORWARD] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]) in
  prove
   (`!(k:A ring)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (t:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)))
       (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))->real).
       number_field k /\ haar_measure (ring_additive_group(adele_ring (k:A
           ring))) (adele_topology k) ma /\
       ring_unit (adele_ring (k:A ring)) t /\
       borel_measurable_map (adele_topology k,euclidean) (lift o h) /\
       (!x. x IN ring_carrier(adele_ring (k:A ring)) ==> &0 <= h x)
       ==> (measure_real_integrable ma
              (\x. h(ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
                  ring)) t) x)) <=>
            measure_real_integrable ma h) /\
           measure_real_integral ma
              (\x. h(ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A
                  ring)) t) x)) =
           idele_norm k t * measure_real_integral ma h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `t:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))`] HAAR_MODULUS_ADELE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL [`ring_additive_group(adele_ring (k:A ring))`;
        `adele_topology (k:A ring)`;
      `ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool)) measure_space`; `ring_mul (adele_ring (k:A ring)) t`;
      `ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring)) t)`;
          `h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))->real`]
      lemma_mod_int) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY;
                 TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAPS;
                     RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
                     TOPOLOGICAL_RING_ADELE_RING]);;

(* ------------------------------------------------------------------------- *)
(* IDELE_HAAR_PROD_MEASURE_SHEAR_INVARIANT: for a Haar measure mi on the     *)
(* ideles, the shear (a,b) |-> (a b,a) preserves the product measure mi x    *)
(* mi.                                                                       *)
(* ------------------------------------------------------------------------- *)

let IDELE_HAAR_PROD_MEASURE_SHEAR_INVARIANT = prove
 (`!(k:A ring)
     (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
     ->bool)) measure_space).
     number_field k /\ haar_measure (unit_group(adele_ring (k:A ring)))
         (idele_topology k) mi
     ==> pushforward_measure
          (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
              ->bool)#(num->A->bool)->bool)). ring_mul (adele_ring (k:A ring))
              (FST p) (SND p),FST p)
          (measure_carrier(prod_measure
              (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool)) measure_space) mi)) (prod_measure
              (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool)) measure_space) mi) = prod_measure
              (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool)) measure_space) mi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `second_countable (idele_topology (k:A ring))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY]; ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure
      (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space)` ASSUME_TAC
  THENL [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `topological_group (unit_group(adele_ring (k:A ring)))
      (idele_topology k) /\
                radon_measure (idele_topology k)
                    (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)) measure_space) /\
                left_invariant_measure (unit_group(adele_ring (k:A ring))) mi`
                    STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier
      (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space) =
                {x | ring_unit (adele_ring (k:A ring)) x}` ASSUME_TAC THENL
   [UNDISCH_TAC `left_invariant_measure (unit_group(adele_ring (k:A ring)))
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)` THEN
    SIMP_TAC[left_invariant_measure; UNIT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. open_in (idele_topology k) u
                    ==> u IN measure_sets
                        (mi:(((A->complex)->complex)#((A->bool)->(num->A
                        ->bool)#(num->A->bool)->bool)) measure_space)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure (idele_topology k)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)`
    THEN REWRITE_TAC[radon_measure] THEN SMT_TAC[OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (idele_topology k,idele_topology k)
                  (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)). ring_inv (adele_ring (k:A ring))
                      x)` ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`unit_group(adele_ring (k:A ring))`;
       `idele_topology (k:A ring)`;
      `idele_topology (k:A ring)`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)). x`]
      CONTINUOUS_MAP_GROUP_INV)) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; UNIT_GROUP]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`unit_group(adele_ring (k:A ring))`;
      `idele_topology (k:A ring)`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`; `idele_topology (k:A ring)`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)). x`] HAAR_PROD_MEASURE_SHEAR_SETS)) THEN
  MP_TAC(BETA_RULE(ISPECL [`unit_group(adele_ring (k:A ring))`;
      `idele_topology (k:A ring)`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`; `idele_topology (k:A ring)`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)). group_inv (unit_group(adele_ring (k:A ring))) x`]
    HAAR_PROD_MEASURE_SHEAR_SETS)) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_ID; UNIT_GROUP; TOPSPACE_IDELE_TOPOLOGY] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`unit_group(adele_ring (k:A ring))`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)). x`] PROD_MEASURE_SHEAR)) THEN
  ASM_SIMP_TAC[UNIT_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
      [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
      ->bool)) measure_space`]
    PROD_MEASURE_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
       ->bool)->bool)). FST z,ring_mul (adele_ring (k:A ring)) (FST z) (SND
       z)`;
    `\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)). SND z,FST z`;
    `\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)). ring_mul (adele_ring (k:A ring)) (FST p) (SND p),FST
        p`;
    `{x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) | ring_unit (adele_ring (k:A ring)) x} CROSS
        {x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) | ring_unit (adele_ring (k:A ring)) x}`;
    `{x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) | ring_unit (adele_ring (k:A ring)) x} CROSS
        {x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) | ring_unit (adele_ring (k:A ring)) x}`;
    `prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)) measure_space) mi`] PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; INST_TYPE
       [`:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))`,`:A`;
       `:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))`,`:B`] FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
      FST; SND] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL];
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])]);;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa form of the integral for a Haar measure on GL_2 of the        *)
(* adeles: with B the upper triangular subgroup, K the maximal compact       *)
(* subgroup, and Haar measures mi on the ideles, ma on the adeles, mK on K   *)
(* and mG on GL_2, there is c > 0 such that for every nonnegative Borel      *)
(* integrable Fv, integral mG Fv = c * integral over x in ma, u and t in mi, *)
(* v in mK of Fv(n(x) z(u) d(t) v) * |t|^-1 (n(x) = [1 x; 0 1], z(u) = [u 0; *)
(* 0 u], d(t) = [t 0; 0 1], |t| the idele norm).                             *)
(* ------------------------------------------------------------------------- *)
(* ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL: the adelic maximal compact         *)
(* subgroup is a subgroup of GL_2 of the adele ring.                         *)
(* ------------------------------------------------------------------------- *)

let ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL =
  let lemma_cri_mul = prove
   (`!a b c d a' b' c' d':complex.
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
      ASM_REWRITE_TAC[]]) in
  let lemma_cri_inv = prove
   (`!a b c d:complex.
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
       [MAP_EVERY UNDISCH_TAC [`a * d - b * c = D:complex`; `~(D:complex =
           Cx(&0))`] THEN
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
       [MAP_EVERY UNDISCH_TAC [`a * d - b * c = D:complex`; `~(D:complex =
           Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        REAL_ARITH_TAC]]) in
  let lemma_cri_sub = prove
   (`{m:complex^2^2 | complex_row_isometry m} subgroup_of
     general_linear_group complex_ring`,
    let fa = prove
     (`!P. (!m:complex^2^2. P m) <=> (!a b c d. P(ring_mat2 a b c d))`,
      MESON_TAC[RING_MAT2_EXPAND]) in
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[fa] THEN
    SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2; RING_MATRIX_1_MAT2;
             RING_MATRIX_MUL_MAT2; RING_MATRIX_INV_MAT2; COMPLEX_RING_CLAUSES;
             IN_UNIV; FIELD_UNIT; FIELD_COMPLEX_RING; ring_sub;
             COMPLEX_RING_INV] THEN
    REWRITE_TAC[GSYM complex_sub] THEN
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_DET_NZ; lemma_cri_mul; lemma_cri_inv] THEN
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO;
                COMPLEX_ADD_RID; COMPLEX_ADD_LID; COMPLEX_SUB_RZERO;
                COMPLEX_NORM_CX; REAL_ABS_NUM]) in
  prove
   (`!k:A ring.
       adelic_maximal_compact k subgroup_of general_linear_group(adele_ring (k:A
           ring))`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `adelic_maximal_compact (k:A ring) =
      INTERS (adelic_level_zero k (ring_carrier(ring_of_integers k)) INSERT
              IMAGE (\s:A->complex.
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                    ->bool)->bool))^2^2 | g IN
                    group_carrier(general_linear_group(adele_ring (k:A ring)))
                    /\
                    ring_matrix_map ((\z:(A->complex)->complex. z s) o FST) g IN
                    {m:complex^2^2 | complex_row_isometry m}})
               (complex_embeddings k))`
    SUBST1_TAC THENL
     [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET (ISPECL
        [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`]
        ADELIC_LEVEL_ZERO_SUBGROUP)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      REWRITE_TAC[EXTENSION; FORALL_IN_INSERT; IN_INTER; IN_INTERS;
                  FORALL_IN_IMAGE; IN_ELIM_THM; adelic_maximal_compact;
                  ring_matrix_map; o_THM] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                  ADELIC_LEVEL_ZERO_SUBGROUP] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `general_linear_group complex_ring:(complex^2^2)group` THEN
      REWRITE_TAC[lemma_cri_sub; ETA_AX] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]]);;

(* ------------------------------------------------------------------------- *)
(* CONTINUOUS_MAP_ADELE_GL2_IWASAWA_ACTION: continuity of the action of the  *)
(* Iwasawa group L = B x K on GL_2 of the adeles.                            *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_ADELE_GL2_IWASAWA_ACTION =
  prove
   (`!k:A ring.
       topological_group (general_linear_group (adele_ring (k:A
           ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2)group) (general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k))
       ==> continuous_map (prod_topology (prod_topology (subtopology
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) (adelic_maximal_compact (k:A ring))))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)),general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k))
            (\p. (\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                ->A->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)
                ->(num->A->bool)#(num->A->bool)->bool))^2^2).
                \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2. group_mul (general_linear_group (adele_ring
                (k:A ring))) (group_mul (general_linear_group (adele_ring (k:A
                ring))) (FST p) g) (group_inv (general_linear_group (adele_ring
                (k:A ring))) (SND p))) (FST p) (SND p))`,
    let pj f th =
      let th' = SPEC_ALL th in
      let fv = rator(body(rand(lhs(concl th')))) in
      let tyin = type_match (type_of fv) (type_of f) [] in
      GEN_ALL(REWRITE_RULE[] (INST [f,inst tyin fv] (INST_TYPE tyin th'))) in
    let ofst = pj
        `\y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
        ->A->bool)->bool))^2^2). FST y` CONTINUOUS_MAP_OF_FST
    and ofsd = pj
        `\y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
        ->A->bool)->bool))^2^2). SND y` CONTINUOUS_MAP_OF_FST
    in
    let fst_sub = prove
     (`!top:A topology s top2:B topology.
         continuous_map (prod_topology (subtopology top s) top2,top) FST`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`subtopology (top:A topology) s`; `top2:B topology`]
        CONTINUOUS_MAP_FST) THEN
      SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY])
    and snd_sub = prove
     (`!top:A topology s top1:B topology.
         continuous_map (prod_topology top1 (subtopology top s),top) SND`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`top1:B topology`; `subtopology (top:A topology) s`]
        CONTINUOUS_MAP_SND) THEN
      SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY]) in
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ofst] THEN DISJ2_TAC THEN REWRITE_TAC[ETA_AX; fst_sub];
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ofsd] THEN DISJ2_TAC THEN REWRITE_TAC[ETA_AX; snd_sub]]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_GL2_IWASAWA_PROD_HAAR_MEASURE: the product of Haar measures on B    *)
(* and on K is a Haar measure on the Iwasawa group L.                        *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_IWASAWA_PROD_HAAR_MEASURE =
  prove
   (`!k:A ring
       mB:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2)measure_space
       mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2)measure_space.
       number_field k /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
           ->A->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           mB /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) (adelic_maximal_compact (k:A ring))) (subtopology
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           (adelic_maximal_compact (k:A ring))) mK
       ==> haar_measure (prod_group (subgroup_generated (general_linear_group
           (adele_ring (k:A ring)))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subgroup_generated (general_linear_group (adele_ring (k:A ring)))
           (adelic_maximal_compact (k:A ring)))) (prod_topology (subtopology
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) (adelic_maximal_compact (k:A ring))))
           (prod_measure mB mK)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
                 SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE: two measures with the same    *)
(* Borel sets that differ by a factor a > 0 on them give real integrals of   *)
(* nonnegative Borel functions that differ by the factor a.                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE =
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
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* CLOSED_IN_ADELE_GL2_UPPER_TRIANGULAR: the upper triangular subgroup B is  *)
(* closed in GL_2 of the adeles.                                             *)
(* ------------------------------------------------------------------------- *)

let CLOSED_IN_ADELE_GL2_UPPER_TRIANGULAR =
  prove
   (`!k:A ring. number_field k ==> closed_in (general_linear_topology
       (adele_ring (k:A ring)) (adele_topology k))
       ({g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
       ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})`,
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CLOSED_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    EXISTS_TAC `\i j. if i = 2 /\ j = 1 then {ring_0 (adele_ring (k:A ring))}
                      else ring_carrier (adele_ring (k:A ring))` THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; DIMINDEX_2] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN
        ASM_SIMP_TAC[HAUSDORFF_SPACE_ADELE_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY;
                     RING_0];
        ASM_SIMP_TAC[GSYM TOPSPACE_ADELE_TOPOLOGY; CLOSED_IN_TOPSPACE]];
      X_GEN_TAC
          `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC
          `(m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2) IN group_carrier(general_linear_group (adele_ring
          (k:A ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
          ->A->bool)->bool))^2^2)group)` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`adele_ring(k:A ring)`;
            `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2`]
          RING_GL2_UPPER_TRIANGULAR_INV_ENTRIES) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        UNDISCH_TAC
            `(m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2) IN group_carrier(general_linear_group
            (adele_ring (k:A
            ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))^2^2)group)` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                    DIMINDEX_2] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)`
          MP_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH; IN_SING;
                     RING_INV; RING_NEG; RING_MUL; RING_0] THEN
        MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC RING_INV THEN ASM_SMT_TAC[ring_unit];
        DISCH_THEN(MP_TAC o SPECL [`2:num`; `1:num`]) THEN
        REWRITE_TAC[ARITH; IN_SING] THEN SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_GL2_HAAR_MEASURE_EQ_SCALE_IWASAWA: a Haar measure on GL_2 of the    *)
(* adeles is a positive multiple of the pushforward of the Haar measure of L *)
(* under the Iwasawa map.                                                    *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_HAAR_MEASURE_EQ_SCALE_IWASAWA =
  let lemma_act_grp = prove
   (`!k:A ring.
       number_field k
       ==> group_action (prod_group (subgroup_generated (general_linear_group
           (adele_ring (k:A ring)))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subgroup_generated (general_linear_group (adele_ring (k:A ring)))
           (adelic_maximal_compact (k:A ring))))
           (group_carrier(general_linear_group (adele_ring (k:A ring))))
           ((\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A
           ->bool)#(num->A->bool)->bool))^2^2).
           \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2. group_mul (general_linear_group (adele_ring (k:A
           ring))) (group_mul (general_linear_group (adele_ring (k:A ring)))
           (FST p) g) (group_inv (general_linear_group (adele_ring (k:A ring)))
           (SND p)))) /\
           (!x. x IN group_carrier(general_linear_group (adele_ring (k:A ring)))
                ==> ?a. a IN group_carrier(prod_group (subgroup_generated
                    (general_linear_group (adele_ring (k:A ring)))
                    {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                    ->A->bool)->bool))^2^2 | g IN
                    group_carrier(general_linear_group (adele_ring (k:A ring)))
                    /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
                    (subgroup_generated (general_linear_group (adele_ring (k:A
                    ring))) (adelic_maximal_compact (k:A ring)))) /\
                        (\p:((((A->complex)->complex)#((A->bool)->(num->A
                            ->bool)#(num->A->bool)->bool))^2^2)#((((A->complex)
                            ->complex)#((A->bool)->(num->A->bool)#(num->A
                            ->bool)->bool))^2^2).
                            \g:(((A->complex)->complex)#((A->bool)->(num->A
                            ->bool)#(num->A->bool)->bool))^2^2. group_mul
                            (general_linear_group (adele_ring (k:A ring)))
                            (group_mul (general_linear_group (adele_ring (k:A
                            ring))) (FST p) g) (group_inv (general_linear_group
                            (adele_ring (k:A ring))) (SND p))) a
                            (group_id(general_linear_group (adele_ring (k:A
                            ring)))) = x)`,
    let sgo = tl(CONJUNCTS SUBGROUP_GENERATED) in
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `adele_ring(k:A ring)` RING_GL2_UPPER_TRIANGULAR_SUBGROUP) THEN
    MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN REPEAT
        DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[subgroup_of; SUBSET; IN_ELIM_THM]
      (ISPEC `adele_ring(k:A ring)` RING_GL2_UPPER_TRIANGULAR_SUBGROUP)) THEN
    MP_TAC(REWRITE_RULE[subgroup_of; SUBSET] (ISPEC `k:A ring`
        ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL))
        THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC(group_action::PROD_GROUP::CARRIER_SUBGROUP_GENERATED_SUBGROUP::
      FORALL_PAIR_THM::IN_CROSS::sgo) THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RID;
                 GROUP_INV_ID; GROUP_INV_MUL; GROUP_MUL_ASSOC] THEN
    X_GEN_TAC
        `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2`] ADELE_GL2_IWASAWA) THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN STRIP_TAC THEN
    EXISTS_TAC
        `(b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2,group_inv (general_linear_group (adele_ring (k:A ring)))
        (c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2))` THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV_INV; GROUP_INV; IN_CROSS;
                 IN_ELIM_THM]) in
  let lemma_stab_compact = prove
   (`!k:A ring.
       number_field k
       ==> compact_in (prod_topology (subtopology (general_linear_topology
           (adele_ring (k:A ring)) (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) (adelic_maximal_compact (k:A ring))))
            (group_stabilizer (prod_group (subgroup_generated
                (general_linear_group (adele_ring (k:A ring)))
                {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                ring))}) (subgroup_generated (general_linear_group (adele_ring
                (k:A ring))) (adelic_maximal_compact (k:A ring))))
                ((\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                ->A->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)
                ->(num->A->bool)#(num->A->bool)->bool))^2^2).
                \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool))^2^2. group_mul (general_linear_group (adele_ring
                (k:A ring))) (group_mul (general_linear_group (adele_ring (k:A
                ring))) (FST p) g) (group_inv (general_linear_group (adele_ring
                (k:A ring))) (SND p)))) (group_id(general_linear_group
                (adele_ring (k:A ring)))))`,
    let gfact = prove
     (`!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                 ==> (group_mul G (group_mul G x (group_id G)) (group_inv G y) =
                      group_id G <=> x = y)`,
      SIMP_TAC[GROUP_MUL_RID; GSYM group_div; GROUP_DIV_EQ_ID]) in
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `adele_ring(k:A ring)` RING_GL2_UPPER_TRIANGULAR_SUBGROUP) THEN
    MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN REPEAT
        DISCH_TAC THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2. x IN adelic_maximal_compact (k:A ring)
                    ==> x IN group_carrier(general_linear_group (adele_ring (k:A
                        ring)):((((A->complex)->complex)#((A->bool)->(num->A
                        ->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `adelic_maximal_compact (k:A ring) subgroup_of
         (general_linear_group (adele_ring (k:A
         ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))^2^2)group)` THEN
      SIMP_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_stabilizer (prod_group (subgroup_generated (general_linear_group
         (adele_ring (k:A ring)))
         {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
         ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subgroup_generated
         (general_linear_group (adele_ring (k:A ring))) (adelic_maximal_compact
         (k:A ring))))
         ((\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A
         ->bool)#(num->A->bool)->bool))^2^2).
         \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2. group_mul (general_linear_group (adele_ring (k:A ring)))
         (group_mul (general_linear_group (adele_ring (k:A ring))) (FST p) g)
         (group_inv (general_linear_group (adele_ring (k:A ring))) (SND p))))
         (group_id(general_linear_group (adele_ring (k:A ring)))) =
      IMAGE (\c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2. (c,c))
          ({g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
          (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}
          INTER adelic_maximal_compact (k:A ring))`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_stabilizer; EXTENSION; FORALL_PAIR_THM] THEN
      ASM_SIMP_TAC[IN_ELIM_THM; IN_IMAGE; IN_INTER; PAIR_EQ; PROD_GROUP;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC
          [`b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2`;
          `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2`] THEN
      EQ_TAC THEN STRIP_TAC THENL
       [EXISTS_TAC
           `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[gfact];
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[gfact]];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology (general_linear_topology (adele_ring (k:A ring))
        (adele_topology k))
        ({g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))} INTER
        adelic_maximal_compact (k:A ring))` THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; CONTINUOUS_MAP_PAIRWISE;
                o_DEF] THEN
    ASM_SIMP_TAC[CLOSED_INTER_COMPACT_IN; CLOSED_IN_ADELE_GL2_UPPER_TRIANGULAR;
                 COMPACT_IN_ADELIC_MAXIMAL_COMPACT] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; IMAGE_ID; TOPSPACE_SUBTOPOLOGY]
        THEN
    SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID] THEN SET_TAC[])
        in
  let lemma_act_inv = prove
   (`!k:A ring
       mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2)measure_space.
       number_field k /\ haar_measure (general_linear_group (adele_ring (k:A
           ring))) (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) mG
       ==> !a. a IN group_carrier(prod_group (subgroup_generated
           (general_linear_group (adele_ring (k:A ring)))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subgroup_generated (general_linear_group (adele_ring (k:A ring)))
           (adelic_maximal_compact (k:A ring))))
               ==> pushforward_measure
                   ((\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)#((((A->complex)->complex)#((A
                   ->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                   \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                   ->A->bool)->bool))^2^2. group_mul (general_linear_group
                   (adele_ring (k:A ring))) (group_mul (general_linear_group
                   (adele_ring (k:A ring))) (FST p) g) (group_inv
                   (general_linear_group (adele_ring (k:A ring))) (SND p))) a)
                   (group_carrier(general_linear_group (adele_ring (k:A ring))))
                   mG = mG`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)measure_space`]
      ADELE_GL2_HAAR_RIGHT_INVARIANT) THEN
    ASM_REWRITE_TAC[right_invariant_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN `left_invariant_measure (general_linear_group (adele_ring (k:A
        ring))) (mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
        ->A->bool)->bool))^2^2)measure_space)`
    MP_TAC THENL
     [ASM_MESON_TAC[haar_measure];
      REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC] THEN
    MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
        [`b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2`;
        `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2`] THEN
    ASM_SIMP_TAC[PROD_GROUP; IN_CROSS; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RING_GL2_UPPER_TRIANGULAR_SUBGROUP;
                     ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL; IN_ELIM_THM]
                     THEN
    STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `pushforward_measure
         (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2. group_mul (general_linear_group (adele_ring (k:A ring)))
         x (group_inv (general_linear_group (adele_ring (k:A ring)))
         (c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2)))
        (group_carrier(general_linear_group (adele_ring (k:A ring))))
        (pushforward_measure (group_mul (general_linear_group (adele_ring (k:A
            ring))) (b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool))^2^2)) (group_carrier(general_linear_group
            (adele_ring (k:A ring))))
          (mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool))^2^2)measure_space))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; FST; SND];
      ASM_SIMP_TAC[GROUP_INV]]) in
  prove
   (`!k:A ring mB mK
       mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2)measure_space.
       number_field k /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
           ->A->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           mB /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) (adelic_maximal_compact (k:A ring))) (subtopology
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           (adelic_maximal_compact (k:A ring))) mK /\
       haar_measure (general_linear_group (adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           mG
       ==> ?c. &0 < c /\
               !s. borel_in (general_linear_topology (adele_ring (k:A ring))
                   (adele_topology k)) s
                   ==> (s IN measure_finite mG <=>
                        {a | a IN group_carrier(prod_group (subgroup_generated
                            (general_linear_group (adele_ring (k:A ring)))
                            {g:(((A->complex)->complex)#((A->bool)->(num->A
                            ->bool)#(num->A->bool)->bool))^2^2 | g IN
                            group_carrier(general_linear_group (adele_ring (k:A
                            ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
                            (subgroup_generated (general_linear_group
                            (adele_ring (k:A ring))) (adelic_maximal_compact
                            (k:A ring)))) /\
                             (\p:((((A->complex)->complex)#((A->bool)->(num->A
                                 ->bool)#(num->A->bool)->bool))^2^2)#((((A
                                 ->complex)->complex)#((A->bool)->(num->A
                                 ->bool)#(num->A->bool)->bool))^2^2).
                                 \g:(((A->complex)->complex)#((A->bool)->(num
                                 ->A->bool)#(num->A->bool)->bool))^2^2.
                                 group_mul (general_linear_group (adele_ring
                                 (k:A ring))) (group_mul (general_linear_group
                                 (adele_ring (k:A ring))) (FST p) g) (group_inv
                                 (general_linear_group (adele_ring (k:A ring)))
                                 (SND p))) a (group_id(general_linear_group
                                 (adele_ring (k:A ring)))) IN s}
                        IN measure_finite (prod_measure mB mK)) /\
                       measure_value mG s =
                       c * measure_value (prod_measure mB mK)
                            {a | a IN group_carrier(prod_group
                                (subgroup_generated (general_linear_group
                                (adele_ring (k:A ring)))
                                {g:(((A->complex)->complex)#((A->bool)->(num->A
                                ->bool)#(num->A->bool)->bool))^2^2 | g IN
                                group_carrier(general_linear_group (adele_ring
                                (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                                ring))}) (subgroup_generated
                                (general_linear_group (adele_ring (k:A ring)))
                                (adelic_maximal_compact (k:A ring)))) /\
                                 (\p:((((A->complex)->complex)#((A->bool)->(num
                                     ->A->bool)#(num->A->bool)->bool))^2^2)#
                                     ((((A->complex)->complex)#((A->bool)->(num
                                     ->A->bool)#(num->A->bool)->bool))^2^2).
                                     \g:(((A->complex)->complex)#((A->bool)
                                     ->(num->A->bool)#(num->A->bool)
                                     ->bool))^2^2. group_mul
                                     (general_linear_group (adele_ring (k:A
                                     ring))) (group_mul (general_linear_group
                                     (adele_ring (k:A ring))) (FST p) g)
                                     (group_inv (general_linear_group
                                     (adele_ring (k:A ring))) (SND p))) a
                                     (group_id(general_linear_group (adele_ring
                                     (k:A ring)))) IN s}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_group (subgroup_generated (general_linear_group
        (adele_ring (k:A ring)))
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subgroup_generated
        (general_linear_group (adele_ring (k:A ring))) (adelic_maximal_compact
        (k:A ring)))`; `prod_topology (subtopology (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subtopology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (adelic_maximal_compact (k:A ring)))`;
                   `prod_measure
                       (mB:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space)
                       (mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space)`;
                   `general_linear_topology (adele_ring (k:A ring))
                       (adele_topology
                       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)topology`;
                       `(\p:((((A->complex)->complex)#((A->bool)->(num->A
                       ->bool)#(num->A->bool)->bool))^2^2)#((((A->complex)
                       ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                       ->bool))^2^2).
                       \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2. group_mul
                       (general_linear_group (adele_ring (k:A ring))) (group_mul
                       (general_linear_group (adele_ring (k:A ring))) (FST p) g)
                       (group_inv (general_linear_group (adele_ring (k:A ring)))
                       (SND p)))`; `group_id(general_linear_group (adele_ring
                       (k:A ring)):((((A->complex)->complex)#((A->bool)->(num
                       ->A->bool)#(num->A->bool)->bool))^2^2)group)`;
                   `mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space`]
      HOMOGENEOUS_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
    UNDISCH_TAC `haar_measure (general_linear_group (adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)measure_space)` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[haar_measure; radon_measure] th)) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `k:A ring` lemma_act_grp) THEN
      MP_TAC(ISPECL [`k:A ring`;
          `mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)measure_space`]
        lemma_act_inv) THEN
      MP_TAC(ISPEC `k:A ring` lemma_stab_compact) THEN
      MP_TAC(ISPEC `k:A ring` CONTINUOUS_MAP_ADELE_GL2_IWASAWA_ACTION) THEN
      MP_TAC(ISPECL [`k:A ring`;
          `mB:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)measure_space`;
                     `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool))^2^2)measure_space`]
                         ADELE_GL2_IWASAWA_PROD_HAAR_MEASURE) THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY; SECOND_COUNTABLE_SUBTOPOLOGY;
                   SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
                   TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GROUP_ID] THEN
      REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:real` THEN
    SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`general_linear_group (adele_ring (k:A
          ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)group`; `general_linear_topology (adele_ring (k:A
          ring)) (adele_topology
          k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)topology`;
                     `mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool))^2^2)measure_space`]
        HAAR_MEASURE_OPEN_FINITE_POS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
          `u:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `borel_in (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k))
          (u:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[borel_in_RULES]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
          `u:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)->bool`) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LE]]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_NONNEG: the real integral of a   *)
(* nonnegative Borel function over GL_2 of the adeles is a fixed positive    *)
(* multiple of its integral over the Iwasawa group L.                        *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_NONNEG = prove
   (`!k:A ring mB mK
       mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2)measure_space.
       number_field k /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
           ->A->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           mB /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) (adelic_maximal_compact (k:A ring))) (subtopology
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           (adelic_maximal_compact (k:A ring))) mK /\
       haar_measure (general_linear_group (adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           mG
       ==> ?c. &0 < c /\
               !Fv:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                   ->bool)->bool))^2^2->real.
                 borel_measurable_map (general_linear_topology (adele_ring (k:A
                     ring)) (adele_topology k),euclidean) (lift o Fv) /\
                 (!g. g IN group_carrier(general_linear_group (adele_ring (k:A
                     ring))) ==> &0 <= Fv g)
                 ==> (measure_real_integrable mG Fv <=>
                      measure_real_integrable (prod_measure mB mK)
                       (\a. Fv((\p:((((A->complex)->complex)#((A->bool)->(num
                           ->A->bool)#(num->A->bool)->bool))^2^2)#((((A
                           ->complex)->complex)#((A->bool)->(num->A->bool)#(num
                           ->A->bool)->bool))^2^2).
                           \g:(((A->complex)->complex)#((A->bool)->(num->A
                           ->bool)#(num->A->bool)->bool))^2^2. group_mul
                           (general_linear_group (adele_ring (k:A ring)))
                           (group_mul (general_linear_group (adele_ring (k:A
                           ring))) (FST p) g) (group_inv (general_linear_group
                           (adele_ring (k:A ring))) (SND p))) a
                           (group_id(general_linear_group (adele_ring (k:A
                           ring))))))) /\
                     measure_real_integral mG Fv =
                     c * measure_real_integral (prod_measure mB mK)
                           (\a. Fv((\p:((((A->complex)->complex)#((A->bool)
                               ->(num->A->bool)#(num->A->bool)->bool))^2^2)#
                               ((((A->complex)->complex)#((A->bool)->(num->A
                               ->bool)#(num->A->bool)->bool))^2^2).
                               \g:(((A->complex)->complex)#((A->bool)->(num->A
                               ->bool)#(num->A->bool)->bool))^2^2. group_mul
                               (general_linear_group (adele_ring (k:A ring)))
                               (group_mul (general_linear_group (adele_ring (k:A
                               ring))) (FST p) g) (group_inv
                               (general_linear_group (adele_ring (k:A ring)))
                               (SND p))) a (group_id(general_linear_group
                               (adele_ring (k:A ring))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mB:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)measure_space`;
                   `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space`;
                   `mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space`]
                           ADELE_GL2_HAAR_MEASURE_EQ_SCALE_IWASAWA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mB:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)measure_space`;
                   `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space`]
                           ADELE_GL2_IWASAWA_PROD_HAAR_MEASURE)
                       THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[haar_measure; radon_measure; left_invariant_measure]) THEN
    UNDISCH_TAC `haar_measure (general_linear_group (adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)measure_space)` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure; radon_measure])
        THEN
    SUBGOAL_THEN `topspace (prod_topology (subtopology (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subtopology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (adelic_maximal_compact (k:A ring)))) = group_carrier (prod_group
        (subgroup_generated (general_linear_group (adele_ring (k:A ring)))
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subgroup_generated
        (general_linear_group (adele_ring (k:A ring))) (adelic_maximal_compact
        (k:A ring))))` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (prod_topology (subtopology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subtopology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (adelic_maximal_compact (k:A ring))),general_linear_topology (adele_ring
        (k:A ring)) (adele_topology k)) (\a.
        (\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
        ->A->bool)->bool))^2^2).
        \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2. group_mul (general_linear_group (adele_ring (k:A ring)))
        (group_mul (general_linear_group (adele_ring (k:A ring))) (FST p) g)
        (group_inv (general_linear_group (adele_ring (k:A ring))) (SND p))) a
        (group_id(general_linear_group (adele_ring (k:A ring)))))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\a.
         (\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A
         ->bool)#(num->A->bool)->bool))^2^2).
         \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2. group_mul (general_linear_group (adele_ring (k:A ring)))
         (group_mul (general_linear_group (adele_ring (k:A ring))) (FST p) g)
         (group_inv (general_linear_group (adele_ring (k:A ring))) (SND p))) a
         (group_id(general_linear_group (adele_ring (k:A ring))))) =
                    (\p. (\p:((((A->complex)->complex)#((A->bool)->(num->A
                        ->bool)#(num->A->bool)->bool))^2^2)#((((A->complex)
                        ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                        ->bool))^2^2).
                        \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))^2^2. group_mul
                        (general_linear_group (adele_ring (k:A ring)))
                        (group_mul (general_linear_group (adele_ring (k:A
                        ring))) (FST p) g) (group_inv (general_linear_group
                        (adele_ring (k:A ring))) (SND p))) (FST p) (SND p)) o
                    (\a:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))^2^2)#((((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                        (a,group_id(general_linear_group (adele_ring (k:A
                        ring)))))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FST; SND]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (prod_topology (subtopology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring
          (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subtopology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (adelic_maximal_compact (k:A ring)))) (general_linear_topology
          (adele_ring (k:A ring)) (adele_topology
          k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)topology)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND; CONTINUOUS_MAP_ID;
                    CONTINUOUS_MAP_CONST] THEN
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GROUP_ID] THEN
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
        MATCH_MP_TAC CONTINUOUS_MAP_ADELE_GL2_IWASAWA_ACTION THEN
            ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier(prod_measure mB mK)
          ==> (\a. (\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)
              ->(num->A->bool)#(num->A->bool)->bool))^2^2).
              \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool))^2^2. group_mul (general_linear_group (adele_ring
              (k:A ring))) (group_mul (general_linear_group (adele_ring (k:A
              ring))) (FST p) g) (group_inv (general_linear_group (adele_ring
              (k:A ring))) (SND p))) a (group_id(general_linear_group
              (adele_ring (k:A ring))))) x IN group_carrier(general_linear_group
              (adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `continuous_map (prod_topology (subtopology (general_linear_topology
           (adele_ring (k:A ring)) (adele_topology k))
           {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
           (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) (adelic_maximal_compact (k:A
           ring))),general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) (\a.
           (\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A
           ->bool)#(num->A->bool)->bool))^2^2).
           \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))^2^2. group_mul (general_linear_group (adele_ring (k:A
           ring))) (group_mul (general_linear_group (adele_ring (k:A ring)))
           (FST p) g) (group_inv (general_linear_group (adele_ring (k:A ring)))
           (SND p))) a (group_id(general_linear_group (adele_ring (k:A
           ring)))))` THEN
      REWRITE_TAC[continuous_map; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC
        `Fv:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2)topology`;
                   `pushforward_measure (\a.
                       (\p:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)#((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                       \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2. group_mul
                       (general_linear_group (adele_ring (k:A ring))) (group_mul
                       (general_linear_group (adele_ring (k:A ring))) (FST p) g)
                       (group_inv (general_linear_group (adele_ring (k:A ring)))
                       (SND p))) a (group_id(general_linear_group (adele_ring
                       (k:A ring)))))
                     (group_carrier(general_linear_group (adele_ring (k:A
                         ring))))
                     (prod_measure
                         (mB:((((A->complex)->complex)#((A->bool)->(num->A
                         ->bool)#(num->A->bool)->bool))^2^2)measure_space)
                                   (mK:((((A->complex)->complex)#((A->bool)
                                       ->(num->A->bool)#(num->A->bool)
                                       ->bool))^2^2)measure_space))`;
                   `mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)measure_space`; `c:real`;
                   `Fv:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
                       ->A->bool)->bool))^2^2->real`]
                           MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE) THEN
    ASM_SIMP_TAC[PUSHFORWARD_MEASURE; MEASURE_REAL_INTEGRAL_PUSHFORWARD;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_DEF] THEN
    ANTS_TAC THENL
     [X_GEN_TAC
         `s:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool))^2^2)->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `s SUBSET group_carrier(general_linear_group (adele_ring (k:A
          ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)group)` ASSUME_TAC
      THENL
       [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE;
           TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`prod_topology (subtopology (general_linear_topology
          (adele_ring (k:A ring)) (adele_topology k))
          {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring
          (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}) (subtopology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (adelic_maximal_compact (k:A ring)))`; `general_linear_topology
          (adele_ring (k:A ring)) (adele_topology
          k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool))^2^2)topology`;
                     `\a. (\p:((((A->complex)->complex)#((A->bool)->(num->A
                         ->bool)#(num->A->bool)->bool))^2^2)#((((A->complex)
                         ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                         ->bool))^2^2).
                         \g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool))^2^2. group_mul
                         (general_linear_group (adele_ring (k:A ring)))
                         (group_mul (general_linear_group (adele_ring (k:A
                         ring))) (FST p) g) (group_inv (general_linear_group
                         (adele_ring (k:A ring))) (SND p))) a
                         (group_id(general_linear_group (adele_ring (k:A
                         ring))))`;
                         `s:((((A->complex)->complex)#((A->bool)->(num->A
                         ->bool)#(num->A->bool)->bool))^2^2)->bool`]
        BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      DISCH_THEN(fun th -> MESON_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* BOREL_MEASURABLE_MAP_REAL_MUL_NONNEG: the product of two nonnegative real *)
(* Borel functions on a topological space is a Borel function.               *)
(* ------------------------------------------------------------------------- *)

let BOREL_MEASURABLE_MAP_REAL_MUL_NONNEG = prove
 (`!(top:A topology) (f:A->real) (g:A->real).
     borel_measurable_map (top,euclideanreal) f /\
     borel_measurable_map (top,euclideanreal) g /\
     (!x. x IN topspace top ==> &0 <= f x /\ &0 <= g x)
     ==> borel_measurable_map (top,euclideanreal) (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!(h:A->real) b. borel_measurable_map (top,euclideanreal) h
                  ==> borel_in top {x | x IN topspace top /\ h x < b}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
    DISCH_THEN(MP_TAC o SPEC `{y:real | y < b}` o CONJUNCT2) THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_LT THEN X_GEN_TAC `a:real` THEN
  ASM_CASES_TAC `(a:real) <= &0` THENL
   [MATCH_MP_TAC(MESON[BOREL_IN_EMPTY]
     `s = {} ==> borel_in (top:A topology) s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (p:real) /\ (a:real) <= &0 ==> ~(p < a)`)
        THEN
    ASM_SIMP_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ (\x. f x * g x) x < a} =
    UNIONS (IMAGE (\q. {x | x IN topspace top /\ (f:A->real) x < q} INTER
                       {x | x IN topspace top /\ (g:A->real) x < a / q})
                  {q | rational q /\ &0 < q})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                IN_INTER] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `(g:A->real) x = &0` THENL
       [MP_TAC(SPECL [`(f:A->real) x`; `(f:A->real) x + &1`]
          RATIONAL_BETWEEN) THEN
        ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:real` THEN STRIP_TAC THEN
        SUBGOAL_THEN `&0 < (q:real)` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `&0 < (g:A->real) x` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`(f:A->real) x`; `a / (g:A->real) x`]
          RATIONAL_BETWEEN) THEN
        ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:real` THEN STRIP_TAC THEN
        SUBGOAL_THEN `&0 < (q:real)` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `(g:A->real) x < a / q` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `q * (g:A->real) x` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_UNIONS THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `rational` THEN
    REWRITE_TAC[COUNTABLE_RATIONAL; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[IN] THEN MESON_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BOREL_IN_INTER THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The rational torus-unipotent subgroup of GL_2 of the adeles, its Haar     *)
(* measure and quotient measure, the Weyl element identity for integrals     *)
(* over K x A and the quotient integral formula in Iwasawa coordinates.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* ADELIC_MAXIMAL_COMPACT_HAAR_PUSHFORWARD_INV: for a number field k and a   *)
(* Haar measure mK on the adelic maximal compact subgroup K of GL_2 of the   *)
(* adeles, the pushforward of mK under inversion g |-> g^-1 is mK.           *)
(* ------------------------------------------------------------------------- *)

let ADELIC_MAXIMAL_COMPACT_HAAR_PUSHFORWARD_INV = prove
 (`!(k:A ring) (mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
     ->bool)->bool))^2^2) measure_space).
     number_field k /\
     haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
         ring))) (adelic_maximal_compact (k:A ring))) (subtopology
             (general_linear_topology (adele_ring (k:A ring)) (adele_topology
                 k)) (adelic_maximal_compact (k:A ring))) mK
     ==> pushforward_measure (group_inv (general_linear_group (adele_ring (k:A
         ring)))) (adelic_maximal_compact (k:A ring)) mK = mK`,
  let sgo = tl(CONJUNCTS SUBGROUP_GENERATED) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN DISCH_TAC
      THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
  SUBGOAL_THEN `second_countable (subtopology (general_linear_topology
      (adele_ring (k:A ring)) (adele_topology k)) (adelic_maximal_compact (k:A
          ring)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated (general_linear_group (adele_ring (k:A
      ring))) (adelic_maximal_compact (k:A ring))`; `subtopology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
              (adelic_maximal_compact (k:A ring))`; `mK:((((A->complex)
                  ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                      ->bool))^2^2) measure_space`]
    HAAR_MEASURE_PUSHFORWARD_INV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_RIGHT_INVARIANT_CENTRAL_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`subtopology (general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)) (adelic_maximal_compact (k:A ring))`;
            `{group_id(general_linear_group (adele_ring (k:A ring))):(((A
                ->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                    ->bool))^2^2}`; `adelic_maximal_compact (k:A ring)`] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; COMPACT_IN_ABSOLUTE;
                 COMPACT_IN_ADELIC_MAXIMAL_COMPACT; IN_SING; SING_SUBSET] THEN
    REWRITE_TAC sgo THEN ASM_MESON_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
    REWRITE_TAC sgo THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_COORD: the Iwasawa form of a     *)
(* Haar integral over GL_2 of the adeles in coordinates: for Haar measures   *)
(* mi, ma, mK and mG on the ideles, the adeles, K and GL_2 of the adeles     *)
(* there is c > 0 such that a nonnegative Borel function Fv is mG-integrable *)
(* iff (a1,a2,x,v) |-> Fv([a1 a1 x; 0 a2] v^-1) is integrable for the        *)
(* product measure ((mi x mi) x ma) x mK, and the two integrals differ by    *)
(* the factor c.                                                             *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_COORD =
  let lemma_pfk = prove
   (`!(k:A ring)
       (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool)) measure_space)
       (mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2) measure_space).
       number_field k /\
       haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k) mi /\
       haar_measure (ring_additive_group(adele_ring (k:A ring))) (adele_topology
           k) ma /\
       haar_measure (subgroup_generated (general_linear_group (adele_ring (k:A
           ring))) (adelic_maximal_compact k))
         (subtopology (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) (adelic_maximal_compact k)) mK
       ==> pushforward_measure
           (\z:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
           ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
           ->bool)#(num->A->bool)->bool)))#((((A->complex)->complex)#((A->bool)
           ->(num->A->bool)#(num->A->bool)->bool))^2^2). ring_mat2 (FST(FST (FST
           z))) (ring_mul (adele_ring (k:A ring)) (FST(FST (FST z))) (SND (FST
           z))) (ring_0 (adele_ring (k:A ring))) (SND(FST (FST z))),SND z)
             ({g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                 ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
                 (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                 ring))} CROSS measure_carrier mK) (prod_measure (prod_measure
                 (prod_measure
                 (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                 ->bool)->bool)) measure_space) mi)
                 (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                 ->bool)->bool)) measure_space)) mK) =
           prod_measure (pushforward_measure
               (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
               ->bool)#(num->A->bool)->bool)))#(((A->complex)->complex)#((A
               ->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_mat2
                   (FST(FST
               z)) (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND z))
                   (ring_0
               (adele_ring (k:A ring))) (SND(FST z)))
               {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
               (adele_ring (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A
                   ring))}
               (prod_measure (prod_measure
               (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool)) measure_space) mi)
               (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool)) measure_space))) mK`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
        `measure_carrier(mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space) = topspace(idele_topology (k:A
        ring)) /\
                  measure_carrier(ma:(((A->complex)->complex)#((A->bool)->(num
                      ->A
                      ->bool)#(num->A->bool)->bool)) measure_space) =
                      topspace(adele_topology k)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure; radon_measure];
          ALL_TAC]
          THEN
    SUBGOAL_THEN `measure_carrier(prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)) = topspace(prod_topology (prod_topology
        (idele_topology (k:A ring)) (idele_topology k)) (adele_topology k))`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY;
        TOPSPACE_IDELE_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num
        ->A->bool)->bool)). z IN measure_carrier(prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)) ==> ring_mat2 (FST(FST z)) (ring_mul
            (adele_ring
        (k:A ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring)))
        (SND(FST z)) IN
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `k:A ring` ADELE_BOREL_COORD_CONTINUOUS) THEN
          ASM_REWRITE_TAC[]
          THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier(pushforward_measure
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num
        ->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring (k:A
        ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring))) (SND(FST
        z))) {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
            (adele_ring
        (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))} (prod_measure
        (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space))) =
        {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2 | g IN group_carrier(general_linear_group (adele_ring (k:A
        ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}` ASSUME_TAC THENL
     [MP_TAC(ISPECL
         [`(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
             ->bool)#(num
         ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
             ->bool)#
         (num->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring
             (k:A
         ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring))) (SND(FST
         z)))`; `{g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
             (adele_ring
         (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))}`; `prod_measure
         (prod_measure
         (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space) mi)
         (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)) measure_space)`] PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_measure (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space)`; `pushforward_measure
        (\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num
        ->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring (k:A
        ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring))) (SND(FST
        z))) {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))^2^2 | g IN group_carrier(general_linear_group
            (adele_ring
        (k:A ring))) /\ g$2$1 = ring_0 (adele_ring (k:A ring))} (prod_measure
        (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space) mi)
        (ma:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)) measure_space))`;
        `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2) measure_space`;
        `(\z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num
        ->A->bool)->bool)). ring_mat2 (FST(FST z)) (ring_mul (adele_ring (k:A
        ring)) (FST(FST z)) (SND z)) (ring_0 (adele_ring (k:A ring))) (SND(FST
        z)))`; `(\b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))^2^2. ((b$1$1,b$2$2),ring_mul (adele_ring (k:A ring))
        (ring_inv (adele_ring (k:A ring)) (b$1$1)) (b$1$2)))`]
      PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC PROD_SIGMA_FINITE THEN CONJ_TAC THENL
         [MATCH_MP_TAC PROD_SIGMA_FINITE THEN CONJ_TAC; ALL_TAC] THEN
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        ASM_SMT_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
            SECOND_COUNTABLE_ADELE_TOPOLOGY];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        ASM_MESON_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
            SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY];
        ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN ONCE_REWRITE_TAC[FORALL_PAIR_THM]
            THEN
        MAP_EVERY X_GEN_TAC
            [`a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`;
            `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
            ->bool)->bool))`;
            `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)
            ->bool))`] THEN DISCH_TAC THEN
        CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a1 /\ ring_unit
            (adele_ring (k:A ring)) a2 /\ x IN ring_carrier (adele_ring (k:A
            ring))`
          STRIP_ASSUME_TAC THENL
         [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY;
             TOPSPACE_IDELE_TOPOLOGY;
            TOPSPACE_ADELE_TOPOLOGY; IN_CROSS; IN_ELIM_THM]; ALL_TAC] THEN
        REWRITE_TAC[FST; SND; RING_MAT2_COMPONENT; PAIR_EQ] THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_LID; RING_INV;
          RING_UNIT_IN_CARRIER];
        X_GEN_TAC
            `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)
            ->bool))^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`adele_ring (k:A ring)`;
            `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)
            ->bool))^2^2`] RING_GL2_UPPER_TRIANGULAR_DECOMP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
            CONJ_TAC THENL
         [ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY;
             TOPSPACE_ADELE_TOPOLOGY;
            IN_CROSS; IN_ELIM_THM; RING_MUL; RING_INV; RING_UNIT_IN_CARRIER];
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rhs(concl th) =
              `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
              ->bool)->bool))^2^2`)) THEN
          REWRITE_TAC[RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
          ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
            RING_UNIT_IN_CARRIER]]]; ALL_TAC] THEN
    REWRITE_TAC[]) in
  prove
   (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
       ->bool)->bool)) measure_space) (ma:(((A->complex)->complex)#((A->bool)
           ->(num->A->bool)#(num->A->bool)->bool)) measure_space) (mK:((((A
               ->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                   ->bool))^2^2) measure_space)
      (mG:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
          ->bool))^2^2) measure_space).
       number_field k /\ haar_measure (unit_group(adele_ring (k:A ring)))
           (idele_topology (k:A ring)) mi /\ haar_measure
               (ring_additive_group(adele_ring (k:A ring))) (adele_topology k)
                   ma /\ haar_measure (subgroup_generated (general_linear_group
                       (adele_ring (k:A ring))) (adelic_maximal_compact (k:A
                           ring))) (subtopology (general_linear_topology
                               (adele_ring (k:A ring)) (adele_topology k))
                                   (adelic_maximal_compact (k:A ring))) mK /\
                                    haar_measure (general_linear_group
                                    (adele_ring (k:A ring)))
                                    (general_linear_topology (adele_ring (k:A
                                        ring)) (adele_topology k)) mG
       ==> ?c. &0 < c /\
           !Fv:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
               ->bool)->bool))^2^2->real.
             borel_measurable_map (general_linear_topology (adele_ring (k:A
                 ring)) (adele_topology k),euclidean) (lift o Fv) /\
             (!g. g IN group_carrier(general_linear_group (adele_ring (k:A
                 ring))) ==> &0 <= Fv g)
             ==> (measure_real_integrable mG Fv <=>
                  measure_real_integrable (prod_measure (prod_measure
                      (prod_measure (mi:(((A->complex)->complex)#((A->bool)
                          ->(num->A->bool)#(num->A->bool)->bool)) measure_space)
                              mi) (ma:(((A->complex)->complex)#((A->bool)->(num
                                  ->A->bool)#(num->A->bool)->bool))
                                    measure_space)) (mK:((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                        ->A->bool)->bool))^2^2) measure_space))
                    (\z:(((((A->complex)->complex)#((A->bool)->(num->A
                        ->bool)#(num->A->bool)->bool))#(((A->complex)
                            ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                                ->bool)))#(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)
                                    ->bool)))#((((A->complex)->complex)#((A
                                    ->bool)->(num->A->bool)#(num->A->bool)
                                    ->bool))^2^2). Fv (group_mul
                                    (general_linear_group (adele_ring (k:A
                                    ring))) (ring_mat2 (FST(FST(FST z)))
                                    (ring_mul (adele_ring (k:A ring))
                                    (FST(FST(FST z))) (SND(FST z))) (ring_0
                                    (adele_ring (k:A ring))) (SND(FST(FST z))))
                                    (group_inv (general_linear_group (adele_ring
                                        (k:A ring))) (SND z))))) /\
                 measure_real_integral mG Fv =
                 c * measure_real_integral (prod_measure (prod_measure
                     (prod_measure (mi:(((A->complex)->complex)#((A->bool)->(num
                         ->A->bool)#(num->A->bool)->bool)) measure_space) mi)
                             (ma:(((A->complex)->complex)#((A->bool)->(num->A
                                 ->bool)#(num->A->bool)->bool)) measure_space))
                                    (mK:((((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))^2^2)
                                        measure_space))
                    (\z:(((((A->complex)->complex)#((A->bool)->(num->A
                        ->bool)#(num->A->bool)->bool))#(((A->complex)
                            ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                                ->bool)))#(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)
                                    ->bool)))#((((A->complex)->complex)#((A
                                    ->bool)->(num->A->bool)#(num->A->bool)
                                    ->bool))^2^2). Fv (group_mul
                                    (general_linear_group (adele_ring (k:A
                                    ring))) (ring_mat2 (FST(FST(FST z)))
                                    (ring_mul (adele_ring (k:A ring))
                                    (FST(FST(FST z))) (SND(FST z))) (ring_0
                                    (adele_ring (k:A ring))) (SND(FST(FST z))))
                                    (group_inv (general_linear_group (adele_ring
                                        (k:A ring))) (SND z))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `pushforward_measure (\z:((((A->complex)
        ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))#(((A
            ->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                ->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
                    ->bool)#(num->A->bool)->bool)). ring_mat2 (FST(FST z))
                        (ring_mul (adele_ring (k:A ring)) (FST(FST z)) (SND z))
                            (ring_0 (adele_ring (k:A ring))) (SND(FST z)))
                                {g:(((A->complex)->complex)#((A->bool)->(num->A
                                    ->bool)#(num->A->bool)->bool))^2^2 | g IN
                                    group_carrier(general_linear_group
                                    (adele_ring (k:A ring))) /\ g$2$1 = ring_0
                                    (adele_ring (k:A ring))} (prod_measure
                                    (prod_measure (mi:(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)) measure_space) mi)
                                    (ma:(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))
                                    measure_space))`; `mK:((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))^2^2) measure_space`;
                                    `mG:((((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))^2^2)
                                        measure_space`]
      ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [MATCH_MP_TAC ADELE_BOREL_COORD_PUSHFORWARD_HAAR THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `Fv:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))^2^2->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Fv:(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool))^2^2->real`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A
        ->bool)#(num->A->bool)->bool)) measure_space`; `ma:(((A->complex)
            ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                measure_space`; `mK:((((A->complex)->complex)#((A->bool)->(num
                    ->A->bool)#(num->A->bool)->bool))^2^2) measure_space`]
      lemma_pfk) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `measure_carrier(mi:(((A->complex)->complex)#((A->bool)->(num
        ->A->bool)#(num->A->bool)->bool)) measure_space) =
            topspace(idele_topology (k:A ring)) /\
                  measure_carrier(ma:(((A->complex)->complex)#((A->bool)->(num
                      ->A->bool)#(num->A->bool)->bool)) measure_space) =
                          topspace(adele_topology k)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure; radon_measure];
          ALL_TAC] THEN
    SUBGOAL_THEN `!z:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
        ->A->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)
                ->(num->A->bool)#(num->A->bool)->bool)))#((((A->complex)
                    ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                        ->bool))^2^2). z IN measure_carrier(prod_measure
                            (prod_measure (prod_measure (mi:(((A->complex)
                                ->complex)#((A->bool)->(num->A->bool)#(num->A
                                    ->bool)->bool)) measure_space) mi) (ma:(((A
                                    ->complex)->complex)#((A->bool)->(num->A
                                    ->bool)#(num->A->bool)->bool))
                                    measure_space)) (mK:((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                        ->A->bool)->bool))^2^2) measure_space))
                    ==> (ring_mat2 (FST(FST(FST z))) (ring_mul (adele_ring (k:A
                        ring)) (FST(FST(FST z))) (SND(FST z))) (ring_0
                            (adele_ring (k:A ring))) (SND(FST(FST z)))) IN
                                {g:(((A->complex)->complex)#((A->bool)->(num->A
                                    ->bool)#(num->A->bool)->bool))^2^2 | g IN
                                    group_carrier(general_linear_group
                                    (adele_ring (k:A ring))) /\ g$2$1 = ring_0
                                    (adele_ring (k:A ring))} /\ SND z IN
                                    measure_carrier (mK:((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                        ->A->bool)->bool))^2^2) measure_space)`
      ASSUME_TAC THENL
     [X_GEN_TAC `z:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
         ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A
             ->bool)#(num->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)
                 ->(num->A->bool)#(num->A->bool)->bool)))#((((A->complex)
                     ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                         ->bool))^2^2)` THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN ASM_REWRITE_TAC[]
          THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `k:A ring` ADELE_BOREL_COORD_CONTINUOUS) THEN
          ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      DISCH_THEN(MP_TAC o SPEC `FST(z:(((((A->complex)->complex)#((A->bool)
          ->(num->A->bool)#(num->A->bool)->bool))#(((A->complex)->complex)#((A
              ->bool)->(num->A->bool)#(num->A->bool)->bool)))#(((A->complex)
                  ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                      ->bool)))#((((A->complex)->complex)#((A->bool)->(num->A
                          ->bool)#(num->A->bool)->bool))^2^2))`) THEN
      ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS_FST_SND] THEN SIMP_TAC[];
          ALL_TAC] THEN
    SUBGOAL_THEN `!h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
        ->A->bool)->bool))^2^2)#((((A->complex)->complex)#((A->bool)->(num->A
            ->bool)#(num->A->bool)->bool))^2^2)->real.
       (measure_real_integrable (pushforward_measure (\z:(((((A->complex)
           ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))#(((A
               ->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                   ->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
                       ->bool)#(num->A->bool)->bool)))#((((A->complex)
                           ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                               ->bool))^2^2). ring_mat2 (FST(FST (FST z)))
                                   (ring_mul (adele_ring (k:A ring)) (FST(FST
                                    (FST z))) (SND (FST z))) (ring_0 (adele_ring
                                    (k:A ring))) (SND(FST (FST z))),SND z)
                                    ({g:(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))^2^2
                                    | g IN group_carrier(general_linear_group
                                    (adele_ring (k:A ring))) /\ g$2$1 = ring_0
                                    (adele_ring (k:A ring))} CROSS
                                    measure_carrier (mK:((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))^2^2) measure_space))
                                    (prod_measure (prod_measure (prod_measure
                                    (mi:(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))
                                    measure_space) mi) (ma:(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)) measure_space)) (mK:((((A
                                    ->complex)->complex)#((A->bool)->(num->A
                                    ->bool)#(num->A->bool)->bool))^2^2)
                                        measure_space))) h <=>
        measure_real_integrable (prod_measure (prod_measure (prod_measure
            (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
                ->bool)->bool)) measure_space) mi) (ma:(((A->complex)
                    ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                        measure_space)) (mK:((((A->complex)->complex)#((A->bool)
                            ->(num->A->bool)#(num->A->bool)->bool))^2^2)
                                measure_space)) (h o (\z:(((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))#(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)))#(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)))#((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))^2^2). ring_mat2 (FST(FST
                                    (FST z))) (ring_mul (adele_ring (k:A ring))
                                    (FST(FST (FST z))) (SND (FST z))) (ring_0
                                    (adele_ring (k:A ring))) (SND(FST (FST
                                        z))),SND z))) /\
       measure_real_integral (pushforward_measure (\z:(((((A->complex)
           ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))#(((A
               ->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                   ->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
                       ->bool)#(num->A->bool)->bool)))#((((A->complex)
                           ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                               ->bool))^2^2). ring_mat2 (FST(FST (FST z)))
                                   (ring_mul (adele_ring (k:A ring)) (FST(FST
                                    (FST z))) (SND (FST z))) (ring_0 (adele_ring
                                    (k:A ring))) (SND(FST (FST z))),SND z)
                                    ({g:(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))^2^2
                                    | g IN group_carrier(general_linear_group
                                    (adele_ring (k:A ring))) /\ g$2$1 = ring_0
                                    (adele_ring (k:A ring))} CROSS
                                    measure_carrier (mK:((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))^2^2) measure_space))
                                    (prod_measure (prod_measure (prod_measure
                                    (mi:(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))
                                    measure_space) mi) (ma:(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)) measure_space)) (mK:((((A
                                    ->complex)->complex)#((A->bool)->(num->A
                                    ->bool)#(num->A->bool)->bool))^2^2)
                                    measure_space))) h = measure_real_integral
                                    (prod_measure (prod_measure (prod_measure
                                    (mi:(((A->complex)->complex)#((A->bool)
                                    ->(num->A->bool)#(num->A->bool)->bool))
                                    measure_space) mi) (ma:(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)) measure_space)) (mK:((((A
                                    ->complex)->complex)#((A->bool)->(num->A
                                    ->bool)#(num->A->bool)->bool))^2^2)
                                    measure_space)) (h o (\z:(((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))#(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)))#(((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool)))#((((A->complex)
                                    ->complex)#((A->bool)->(num->A->bool)#(num
                                    ->A->bool)->bool))^2^2). ring_mat2 (FST(FST
                                    (FST z))) (ring_mul (adele_ring (k:A ring))
                                    (FST(FST (FST z))) (SND (FST z))) (ring_0
                                    (adele_ring (k:A ring))) (SND(FST (FST
                                        z))),SND z))`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_PUSHFORWARD THEN
      REWRITE_TAC[IN_CROSS; FST; SND] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `(a <=> a') /\ (x:real = x')
        ==> ((i <=> a) /\ (j:real) = c * x ==> (i <=> a') /\ j = c * x')`) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    X_GEN_TAC `z:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
        ->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num
            ->A->bool)->bool)))#(((A->complex)->complex)#((A->bool)->(num->A
                ->bool)#(num->A->bool)->bool)))#((((A->complex)->complex)#((A
                    ->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
                        DISCH_TAC THEN
    REWRITE_TAC[o_THM; FST; SND] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_MUL_RID
        THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(((((A->complex)->complex)#((A->bool)->(num
        ->A->bool)#(num->A->bool)->bool))#(((A->complex)->complex)#((A->bool)
            ->(num->A->bool)#(num->A->bool)->bool)))#(((A->complex)
                ->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
                    ->bool)))#((((A->complex)->complex)#((A->bool)->(num->A
                        ->bool)#(num->A->bool)->bool))^2^2)`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;
