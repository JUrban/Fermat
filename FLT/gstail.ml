(* ========================================================================= *)
(* The tail of the Poitou-Tate sequence at H^2 in poitou_tate_gw_q's form    *)
(* (II), for a finite discrete r[G_S]-module M, r a finite field of          *)
(* characteristic p odd.                                                     *)
(*                                                                           *)
(* GR-TAIL (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL): in GR-ORTH's  *)
(* setting (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_PAIRING_RECIPROCITY,       *)
(* gsreciprocity.ml), with the real place 0 IN W given by a complex          *)
(* conjugation ccj (Gv 0 = <ccj>, discrete), the sequence H^2(G_S,M) ->      *)
(* PV(M) -> dual H^0(G_S,Ms), Ms the dual of M under poitou_tate_gw_q's      *)
(* twisted action, is exact at PV(M), with RES_M the restrictions to the     *)
(* places v IN W and F6_M z = (d |-> sum over q IN W\{0} of theta_q (z q)    *)
(* (res_q d)), theta_q the local pairing of GR-ORTH at i = 2; and F6_M is    *)
(* onto.                                                                     *)
(*                                                                           *)
(* Route. GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_LOCAL_EXACTNESS: for Ind *)
(* = Coind from G_S(e) of a trivial module N at a level e containing         *)
(* mu_p, exactness at PV(Ind) and F6 onto, by linear algebra: the dimension  *)
(* count of gsreciprocity.ml bounds                                          *)
(* dim PV by dim im RES + the dimension of H^0 of the twisted dual of Ind,   *)
(* F6 is onto with kernel of dimension dim PV - dim H^0 (local duality in    *)
(* theta form, GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA, from     *)
(* gslocal's QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY with a normalized        *)
(* invariant map, PADIC_CYCLOTOMIC_TWIST_NORMALIZED_ISOMORPHISM), and F6 o   *)
(* RES = 0 by GR-ORTH                                                        *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_RES). For general M: a *)
(* level e of M (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_MODULE_LEVEL: G_S(e) open,  *)
(* acting trivially on M, mu_p in e), the trace tr : Ind -> M from Ind =     *)
(* Coind from G_S(e) of M (GROUP_COINDUCED_TRACE_SURJECTIVE) and its kernel  *)
(* K; the chase MODULE_EXACTNESS_DIAGRAM_CHASE along tr, fed by              *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_LOCAL_EXACTNESS for Ind, F6     *)
(* onto for K, the naturality of RES, theta and F6 in the module             *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_NATURAL, from the cup  *)
(* product naturality GROUP_CONTINUOUS_CUP_PRODUCT_DUAL_EVAL_NATURAL), the   *)
(* local surjectivity of tr_*                                                *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_SURJECTIVE: the real place by      *)
(* order-two vanishing, q IN W\{0} by duality,                               *)
(* MODULE_DUALITY_TRANSPOSE_SURJECTIVE) and the long exact sequences of 0 -> *)
(* K -> Ind -> M -> 0 and of its dual                                        *)
(* (DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE_COHOMOLOGY).                       *)
(*                                                                           *)
(* Needs: gsreciprocity.ml (the dimension count, GR-ORTH, the local          *)
(* pairing), gssurjm.ml (LOCAL_IMAGE) and brauer_reciprocity.ml              *)
(* (CFT_BRAUER_RECIPROCITY_PPOW); and localfield_eulerp.ml for               *)
(* FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 (H^0 of a finite module is finite).  *)
(* Size: GR-ORTH's hypotheses are repeated in 9 statements.                  *)
(* ========================================================================= *)

needs "FLT/gsreciprocity.ml";;
needs "FLT/gssurjm.ml";;
needs "FLT/brauer_reciprocity.ml";;
needs "FLT/localfield_eulerp.ml";;

let CYCLOTOMIC_TWIST_COHOMOLOGY_NORMALIZED_ISOMORPHISM = prove
 (`!(l:A ring) p z G (top:(A->A)topology) (r:K ring) lgm n f invf.
        field l /\ prime p /\ z IN ring_carrier l /\ ring_order l z = p /\
        profinite_group G top /\
        (!g. g IN group_carrier G ==> ring_automorphism l g) /\
        discrete_group_module integer_ring G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        discrete_group_module r G top (ring_additive_group r,ring_mul r)
          (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y) /\
        group_homomorphism
          (FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) p),
           ring_additive_group r) lgm /\
        lgm z = ring_1 r /\
        group_isomorphism
          (FST(group_continuous_cohomology G top
             (kummer_roots
               (unit_group l,\j x. group_zpow (unit_group l) x j) p)
             (\f x. f x) n),
           integer_mod_group p) f /\
        module_homomorphism r
          (group_continuous_cohomology G top
               (ring_additive_group r,ring_mul r)
               (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
               n,
           (ring_additive_group r,ring_mul r)) invf /\
        (!x. x IN group_carrier(FST(group_continuous_cohomology G top
                    (kummer_roots
                      (unit_group l,\j x. group_zpow (unit_group l) x j) p)
                    (\f x. f x) n))
             ==> invf(group_continuous_cohomology_map G top
                       (ring_additive_group r,ring_mul r)
                       (\g y. ring_mul r
                               (ring_of_int r (cyclotomic_character l p g)) y)
                       n lgm x) =
                 ring_of_int r (f x))
        ==> module_isomorphism r
              (group_continuous_cohomology G top
                 (ring_additive_group r,ring_mul r)
                 (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g))
                     y)
                 n,
               (ring_additive_group r,ring_mul r)) invf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    ALL_TAC] THEN
  SUBGOAL_THEN `topological_group (G:(A->A)group) top` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "snd"))) THEN
  SUBGOAL_THEN
   `(z:A) IN group_carrier(FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) x j) p))`
  ASSUME_TAC THENL
   [USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
    group_zpow (unit_group l) /\
    group_pow (FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
    ring_pow l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[kummer_roots; GROUP_ZPOW_SUBGROUP_GENERATED];
      REWRITE_TAC[kummer_roots; GROUP_POW_SUBGROUP_GENERATED; FUN_EQ_THM;
                  UNIT_GROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x0. x0 IN group_carrier(FST(group_continuous_cohomology
           (G:(A->A)group) top
           (kummer_roots (unit_group (l:A ring),
                          \j x. group_zpow (unit_group l) x j) p)
           (\f x. f x) n)) /\
         (f:(((num->A->A)->A)->bool)->int) x0 = &1`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "group_isomorphism")) THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `&1:int`) THEN
    ASM_SIMP_TAC[INT_POS; INT_OF_NUM_LT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((x0:((num->A->A)->A)->bool) =
      group_id(FST(group_continuous_cohomology (G:(A->A)group) top
        (kummer_roots (unit_group (l:A ring),
                       \j x. group_zpow (unit_group l) x j) p)
        (\f x. f x) n)))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "group_isomorphism")) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_GROUP; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(group_continuous_cohomology (G:(A->A)group) top
      (kummer_roots (unit_group (l:A ring),
                     \j x. group_zpow (unit_group l) x j) p)
      (\f x. f x) n)) HAS_SIZE p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`FST(group_continuous_cohomology (G:(A->A)group) top
        (kummer_roots (unit_group (l:A ring),
                       \j x. group_zpow (unit_group l) x j) p)
        (\f x. f x) n)`; `integer_mod_group p`]
      ISOMORPHIC_GROUP_CARD_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN
      EXISTS_TAC `f:(((num->A->A)->A)->bool)->int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th]) THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_GROUP;
                 ORDER_INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> cyclotomic_character (l:A ring) p g IN
          ring_carrier(integer_mod_ring p) /\
            !x. x IN group_carrier(FST(kummer_roots
                     (unit_group l,\j x. group_zpow (unit_group l) x j) p))
                ==> (g:A->A) x =
                    group_zpow (unit_group l) x
                      (cyclotomic_character (l:A ring) p g)`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cyclotomic_character l p (g:A->A) IN ring_carrier(integer_mod_ring p)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character l p (g:A->A)` MP_TAC THENL
     [UNDISCH_TAC
       `cyclotomic_character l p (g:A->A) IN
        ring_carrier(integer_mod_ring p)` THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
    REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(kummer_roots
            (unit_group l,\j x. group_zpow (unit_group l) x j) p))
        ==> (lgm:A->K) x IN ring_carrier r /\
            !m. lgm (group_zpow (unit_group l) x m) =
                ring_mul r (ring_of_int r m) (lgm x)`
  (LABEL_TAC "lgmz") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `lgm:A->K`)) (concl th) &&
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `x:A` (MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)) THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(REWRITE_RULE[ring_module] (ISPEC `r:K ring` MODULE_RING_MODULE))
        THEN
    DISCH_THEN(MP_TAC o SPECL [`m:int`; `(lgm:A->K) x`] o
      MATCH_MP MODULE_OF_INT_SMUL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (G:(A->A)group)
     (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p,
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a)))
     ((\f x. f x),
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)))
     (lgm:A->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN] THEN
    USE_THEN "snd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "lgmz" (fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN STRIP_TAC THEN
      USE_THEN "chi" (MP_TAC o C MP (ASSUME `(g:A->A) IN group_carrier G`) o
        SPEC `g:A->A`) THEN
      DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "lgmz" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring (G:(A->A)group) top
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a))
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `r:K ring`; `ring_of_int (r:K ring)`;
                   `G:(A->A)group`; `top:(A->A)topology`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`]
      DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism
      (FST(group_continuous_cohomology (G:(A->A)group) top
          (kummer_roots
            (unit_group (l:A ring),\j x. group_zpow (unit_group l) x j) p)
          (\f (x:A). f x) n),
        FST(group_continuous_cohomology (G:(A->A)group) top
          (ring_additive_group (r:K ring),ring_mul r)
          (\g y. ring_mul (r:K ring)
            (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))
      (group_continuous_cohomology_map (G:(A->A)group) top
        (ring_additive_group (r:K ring),ring_mul r)
        (\g y. ring_mul (r:K ring)
          (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
        (lgm:A->K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
       `kummer_roots
           (unit_group (l:A ring),\j x. group_zpow (unit_group l) x j) p`; `\f
           (x:A). (f:A->A) x`;
       `(ring_additive_group (r:K ring),\a. ring_mul r (ring_of_int r a)):K
           group#(int->K->K)`; `\g y. ring_mul (r:K ring)
           (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
           `lgm:A->K`; `n:num`]
       GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    SUBGOAL_THEN
        `FST(group_continuous_cohomology (G:(A->A)group) top
          (ring_additive_group (r:K ring),\a. ring_mul r (ring_of_int r a))
          (\g y. ring_mul (r:K ring)
            (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n) =
        FST(group_continuous_cohomology (G:(A->A)group) top
          (ring_additive_group (r:K ring),ring_mul r)
          (\g y. ring_mul (r:K ring)
            (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n) /\
        group_continuous_cohomology_map (G:(A->A)group) top
        (ring_additive_group (r:K ring),\a. ring_mul r (ring_of_int r a))
        (\g y. ring_mul (r:K ring)
          (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
        (lgm:A->K) = group_continuous_cohomology_map (G:(A->A)group) top
        (ring_additive_group (r:K ring),ring_mul r)
        (\g y. ring_mul (r:K ring)
          (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
        (lgm:A->K)`
      (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_SCALARS THEN REWRITE_TAC[];
      MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_continuous_cohomology_map (G:(A->A)group) top
      (ring_additive_group (r:K ring),ring_mul r)
      (\g y. ring_mul (r:K ring)
        (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
      (lgm:A->K) x0 IN
      group_carrier(FST(group_continuous_cohomology (G:(A->A)group) top
          (ring_additive_group (r:K ring),ring_mul r)
          (\g y. ring_mul (r:K ring)
            (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))`
      ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th ->
        name_of(fst(strip_comb(concl th))) = "group_homomorphism" &&
        rand(concl th) = `group_continuous_cohomology_map (G:(A->A)group) top
            (ring_additive_group (r:K ring),ring_mul r)
            (\g y. ring_mul (r:K ring)
              (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
            (lgm:A->K)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `G:(A->A)group`;
                 `top:(A->A)topology`; `r:K ring`; `lgm:A->K`; `n:num`;
                 `f:(((num->A->A)->A)->bool)->int`]
    CYCLOTOMIC_TWIST_COHOMOLOGY_INVARIANT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `invf0:(((num->A->A)->K)->bool)->K`
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MATCH_MP_TAC(REWRITE_RULE[ring_module] MODULE_FUNCTIONAL_ISOMORPHISM_RING)
      THEN
  MAP_EVERY EXISTS_TAC
   [`invf0:(((num->A->A)->K)->bool)->K`;
    `group_continuous_cohomology_map (G:(A->A)group) top
       (ring_additive_group (r:K ring),ring_mul r)
       (\g y. ring_mul (r:K ring)
         (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
       (lgm:A->K) x0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x0:((num->A->A)->A)->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `invf:(((num->A->A)->K)->bool)->K`)) (concl th))) THEN
  ASM_REWRITE_TAC[RING_OF_INT_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let PADIC_CYCLOTOMIC_TWIST_NORMALIZED_ISOMORPHISM = prove
 (`!p q (c:C ring) hq (qb:A ring) (j:A->C) (r:K ring) rt lgm invf.
        prime p /\ prime q /\
        algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\
        field qb /\ ring_monomorphism(qb,c) j /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        group_homomorphism
         (FST(kummer_roots
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 p),ring_additive_group r) lgm /\
        lgm (j rt) = ring_1 r /\
        module_homomorphism r
         (group_continuous_cohomology
               (galois_group(padic_number_field q,c) hq)
               (krull_topology(padic_number_field q,c) hq)
            (ring_additive_group r,ring_mul r)
                (\g a. ring_mul r
                  (ring_of_int r (cyclotomic_character c p g)) a) 2,
          (ring_additive_group r,ring_mul r)) invf /\
        (!x. x IN group_carrier(FST(group_continuous_cohomology
                   (galois_group(padic_number_field q,c) hq)
                       (krull_topology(padic_number_field q,c) hq)
                       (kummer_roots
                         (unit_group c,\n x. group_zpow (unit_group c) x
                           n) p) (\f x. f x) 2))
             ==> invf
                  (group_continuous_cohomology_map
                        (galois_group(padic_number_field q,c) hq)
                        (krull_topology(padic_number_field q,c) hq)
                     (ring_additive_group r,ring_mul r)
                         (\g a. ring_mul r
                           (ring_of_int r (cyclotomic_character c p g))
                           a) 2 lgm
                     x) =
                 ring_of_int r
                     ((@f.
                       group_isomorphism((FST(group_continuous_cohomology
                               (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (krull_topology((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (kummer_roots
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     p) (\f x. f x) 2)),integer_mod_group p) f /\
               (!N t s z.
                   0 < N /\ extension_degree((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),(subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c}))) I = p /\
                   t IN ring_carrier
                       (subring_generated (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {}))))
                {x | integral_element
                      (padic_integer_ring q,(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))))
                      (hq o padic_integer_inclusion q) x}) /\
                   maximal_ideal (subring_generated (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {}))))
                {x | integral_element
                      (padic_integer_ring q,(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))))
                      (hq o padic_integer_inclusion q) x})
                          (ideal_generated
                          (subring_generated (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {}))))
                {x | integral_element
                      (padic_integer_ring q,(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))))
                      (hq o padic_integer_inclusion q) x}) {t}) /\
                   s IN group_carrier
                       (quotient_group
                         (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))) /\
                   (!g x. g IN s /\ x IN ring_carrier c /\
                          ring_pow c x (q EXP N - 1) = ring_1 c
                          ==> g x = ring_pow c x
                                     (CARD(ring_carrier(quotient_ring
                                               (subring_generated
                                                 (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {}))))
                {x | integral_element
                      (padic_integer_ring q,(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))))
                      (hq o padic_integer_inclusion q) x})
                                            (ideal_generated
                                                  (subring_generated
                                                    (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {}))))
                {x | integral_element
                      (padic_integer_ring q,(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))))
                      (hq o padic_integer_inclusion q) x}) {t}))))) /\
                   z IN group_carrier
                       (FST(group_continuous_cohomology
                           (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (krull_topology((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (kummer_roots
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     p) (\f x. f x) 2)) /\
                   group_continuous_cohomology_map
                       (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (krull_topology((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     (\f x. f x) 2
                     (\x:C. x) z =
                   group_continuous_inflation
                       (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (krull_topology((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))
                          (unit_group c,\n x. group_zpow (unit_group c) x
                          n) (\f x. f x) 2
                     (right_coset
                       (subgroup_generated
                             (FST(group_cochains
                                 (quotient_group
                                   (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (subgroup_generated (unit_group c)
                  (group_invariants
                    (subgroup_generated
                          (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                    (unit_group c,\n x. group_zpow (unit_group c) x n)
                        (\f x. f x)),
                \n x. group_zpow (unit_group c) x n) 2))
                         (group_cocycles
                               (quotient_group
                                 (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (subgroup_generated (unit_group c)
                  (group_invariants
                    (subgroup_generated
                          (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                    (unit_group c,\n x. group_zpow (unit_group c) x n)
                        (\f x. f x)),
                \n x. group_zpow (unit_group c) x n)
                           (group_quotient_action (\f x. f x)) 2))
                       (group_coboundaries
                             (quotient_group
                               (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (subgroup_generated (unit_group c)
                  (group_invariants
                    (subgroup_generated
                          (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                    (unit_group c,\n x. group_zpow (unit_group c) x n)
                        (\f x. f x)),
                \n x. group_zpow (unit_group c) x n)
                         (group_quotient_action (\f x. f x)) 2)
                       (group_carry_cocycle
                             (quotient_group
                               (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (subgroup_generated (unit_group c)
                  (group_invariants
                    (subgroup_generated
                          (galois_group((subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))),c) I)
                     (group_carrier(galois_group((subfield_generated c
                (ring_carrier (subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j (ring_carrier(subfield_generated qb
                         {})))) UNION
                 {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                    (unit_group c,\n x. group_zpow (unit_group c) x n)
                        (\f x. f x)),
                \n x. group_zpow (unit_group c) x n) s t))
                   ==> f z = &1)) x))
        ==> module_isomorphism r
           (group_continuous_cohomology
                 (galois_group(padic_number_field q,c) hq)
                 (krull_topology(padic_number_field q,c) hq)
              (ring_additive_group r,ring_mul r)
                  (\g a. ring_mul r
                    (ring_of_int r (cyclotomic_character c p g)) a) 2,
            (ring_additive_group r,ring_mul r)) invf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (FST(group_continuous_cohomology
             (galois_group(padic_number_field q,c:C ring)
               (hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C))
             (krull_topology(padic_number_field q,c:C ring)
               (hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C))
             (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n)
               p)
            (\f x. f x) 2),integer_mod_group p)
     (@f. group_isomorphism((FST(group_continuous_cohomology
                 (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE (j:A->C)
                           (ring_carrier(subfield_generated (qb:A ring)
                               {})))),c) I)
                           (krull_topology((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (kummer_roots
                           (unit_group c,\n x. group_zpow (unit_group c) x n)
                           p) (\f x. f x) 2)),integer_mod_group p) f /\
                     (!N t s z.
                         0 < N /\ extension_degree((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),(subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c}))) I = p /\
                         t IN ring_carrier
                             (subring_generated (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {}))))
                      {x | integral_element
                            (padic_integer_ring q,(subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))))
                            (hq o padic_integer_inclusion q) x}) /\
                         maximal_ideal (subring_generated (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {}))))
                      {x | integral_element
                            (padic_integer_ring q,(subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))))
                            (hq o padic_integer_inclusion q) x})
                                (ideal_generated
                                (subring_generated (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {}))))
                      {x | integral_element
                            (padic_integer_ring q,(subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))))
                            (hq o padic_integer_inclusion q) x}) {t}) /\
                         s IN group_carrier
                             (quotient_group
                               (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier c /\
                                ring_pow c x (q EXP N - 1) = ring_1 c
                                ==> g x = ring_pow c x
                                           (CARD(ring_carrier(quotient_ring
                                                     (subring_generated
                                                       (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {}))))
                      {x | integral_element
                            (padic_integer_ring q,(subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))))
                            (hq o padic_integer_inclusion q) x})
                                                  (ideal_generated
                                                        (subring_generated
                                                          (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {}))))
                      {x | integral_element
                            (padic_integer_ring q,(subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))))
                            (hq o padic_integer_inclusion q) x}) {t}))))) /\
                         z IN group_carrier
                             (FST(group_continuous_cohomology
                                 (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (krull_topology((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (kummer_roots
                           (unit_group c,\n x. group_zpow (unit_group c) x n)
                           p) (\f x. f x) 2)) /\
                         group_continuous_cohomology_map
                             (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (krull_topology((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (unit_group c,\n x. group_zpow (unit_group c) x n)
                           (\f x. f x) 2
                           (\x:C. x) z =
                         group_continuous_inflation
                             (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (krull_topology((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))
                                (unit_group c,\n x. group_zpow (unit_group c) x
                                n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                                   (FST(group_cochains
                                       (quotient_group
                                         (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                                (subgroup_generated (unit_group c)
                        (group_invariants
                          (subgroup_generated
                                (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (unit_group c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x)),
                      \n x. group_zpow (unit_group c) x n) 2))
                               (group_cocycles
                                     (quotient_group
                                       (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                                (subgroup_generated (unit_group c)
                        (group_invariants
                          (subgroup_generated
                                (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (unit_group c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x)),
                      \n x. group_zpow (unit_group c) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                                   (quotient_group
                                     (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                                (subgroup_generated (unit_group c)
                        (group_invariants
                          (subgroup_generated
                                (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (unit_group c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x)),
                      \n x. group_zpow (unit_group c) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                                   (quotient_group
                                     (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                                (subgroup_generated (unit_group c)
                        (group_invariants
                          (subgroup_generated
                                (galois_group((subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))),c) I)
                           (group_carrier(galois_group((subfield_generated c
                      (ring_carrier (subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j (ring_carrier(subfield_generated qb
                               {})))) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                          (unit_group c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x)),
                      \n x. group_zpow (unit_group c) x n) s t))
                         ==> f z = &1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `q:num`; `c:C ring`;
      `hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C`;
      `IMAGE (hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C)
          (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C)
          (ring_carrier(subfield_generated (qb:A ring) {}))`]
          LOCAL_BRAUER_INVARIANTS_KUMMER_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_EXTENSION_PADIC_SUBFIELD_GENERATED_PRIME_SUBFIELD
          THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1 o SELECT_RULE)] THEN
    MP_TAC(ISPECL [`q:num`; `c:C ring`;
      `hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C`; `qb:A ring`;
      `j:A->C`] GALOIS_GROUP_PADIC_SUBFIELD_GENERATED_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->C) rt IN ring_carrier c /\ ring_order c (j rt) = p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_ORDER_MONOMORPHIC_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field q,c:C ring) hq /\
    profinite_group (galois_group(padic_number_field q,c) hq)
        (krull_topology(padic_number_field q,c) hq)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      DISCH_TAC THEN MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION]];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
    let sel = find_term is_select (concl th) in
    MP_TAC(ISPECL
          [`c:C ring`; `p:num`; `(j:A->C) rt`;
            `galois_group(padic_number_field q,c:C ring)
            (hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C)`;
            `krull_topology(padic_number_field q,c:C ring)
            (hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C)`;
      `r:K ring`; `lgm:C->K`; `2`; sel;
      `invf:(((num->C->C)->K)->bool)->K`]
      CYCLOTOMIC_TWIST_COHOMOLOGY_NORMALIZED_ISOMORPHISM)) o check (fun th ->
      can (find_term is_select) (concl th) &&
      name_of(fst(strip_comb(concl th))) = "group_isomorphism")) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[IN_GALOIS_GROUP];
      MATCH_MP_TAC(MESON[KUMMER_DISCRETE_GROUP_MODULE]
       `!r G (top:K topology) (M:B group#(A->B->B)) act n.
          discrete_group_module r G top M act
          ==> discrete_group_module r G top (kummer_roots M n) act`) THEN
      REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
      MP_TAC(ISPECL
       [`hq:((num-> int-> bool)#(num-> int-> bool)-> bool)-> C`;
        `padic_number_field q`; `c:C ring`; `(j:A->C) rt`; `p:num`;
        `r:K ring`;
        `(ring_additive_group (r:K ring),ring_mul r):K group#(K->K->K)`]
       DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; REWRITE_RULE[ring_module]
                   MODULE_RING_MODULE; SND]];
    DISCH_THEN ACCEPT_TAC]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool)
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M:X group#(K->X->X)) act.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M act /\
        FINITE(group_carrier(FST M))
        ==> !q. q IN W /\ ~(q = 0)
                ==> module_isomorphism r (group_continuous_cohomology (Gv q)
                    (topv q) M (\g. act(iv q g)) 2, dual_module r
                    (group_continuous_cohomology (Gv q) (topv q) (dual_module r
                    M) (\g. hom_module_action (galois_group(subfield_generated
                    qb {},subfield_generated qb
                    (maximal_unramified_outside (subfield_generated qb {},qb) I SI)) I) M act (\g. ring_mul r (ring_of_int r
                    (cyclotomic_character qb p g))) (iv q g)) 0))
                     (\a. RESTRICTION
                         (group_carrier(FST(group_continuous_cohomology (Gv q)
                         (topv q) (dual_module r M) (\g. hom_module_action
                         (galois_group(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I) M act
                         (\g. ring_mul r (ring_of_int r (cyclotomic_character
                         qb p g))) (iv q g)) 0))) (\b. invf q
                         (group_continuous_cup_product
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                         (ring_of_int r (cyclotomic_character (c q) p g)) a)
                         (hom_module_action (galois_group(padic_number_field q,
                         c q) (hq q)) M (\t. act(iv q (local_galois_to_global
                         (qb,c q) (j q) t))) (\g a. ring_mul r (ring_of_int r
                         (cyclotomic_character (c q) p g)) a)) (\(m:X) (f:X->
                         K). f m) 2 0
                         (group_continuous_compatible_cohomology_map
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q)) M
                         (\t. act(iv q (local_galois_to_global (qb,c q) (j q)
                         t))) 2 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                         a) (group_continuous_compatible_cohomology_map
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (dual_module r M) (hom_module_action
                         (galois_group(padic_number_field q,c q) (hq q)) M (\t.
                         act(iv q (local_galois_to_global (qb,c q) (j q) t)))
                         (\g a. ring_mul r (ring_of_int r (cyclotomic_character
                         (c q) p g)) a)) 0 (local_galois_to_global (qb,c q) (j
                         q)) (\x. x) b))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 (LABEL_TAC "SI")
  (CONJUNCTS_THEN2 (LABEL_TAC "place")
  (CONJUNCTS_THEN2 (LABEL_TAC "ivdef" o GEN_REWRITE_RULE I [GSYM I_THM])
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 (LABEL_TAC "dataA")
  (CONJUNCTS_THEN2 ASSUME_TAC
  ASSUME_TAC)))))))))))))))))) THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(qb:A ring) /\ ~(p = 0) /\ prime q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
    MP_TAC(MATCH_MP (SPEC `q:num` (ASSUME
      `!q. q IN (W:num->bool) ==> q = 0 \/ prime q`))
      (CONJUNCT1(ASSUME `q IN (W:num->bool) /\ ~(q = 0)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "place" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `q IN
      (W:num->bool) /\ ~(q = 0)`))) THEN
  REMOVE_THEN "dataA" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `q IN
      (W:num->bool) /\ ~(q = 0)`))) THEN
  MP_TAC(ISPECL [`p:num`; `q:num`; `(c:num->(((num->int->bool)#(num->int->
      bool)->bool)#num)ring) q`; `(hq:num->((num->int->bool)#(num->int->bool)->
      bool)->(((num->int->bool)#(num->int->bool)->bool)#num)) q`; `qb:A ring`;
                 `(j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
                     q`; `r:K ring`; `rt:A`; `(lgm:num->(((num->int->bool)#
                     (num->int->bool)->bool)#num)->K) q`; `(invf:num->((((num->
                     (((num->int->bool)#(num->int->bool)->bool)#num)->(((num->
                     int->bool)#(num->int->bool)->bool)#num))->K)->bool)->K))
                     q`]
    PADIC_CYCLOTOMIC_TWIST_NORMALIZED_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `(c:num->(((num->int->bool)#(num->int->bool)->bool)#
      num)ring) q`; `(hq:num->((num->int->bool)#(num->int->bool)->bool)->
      (((num->int->bool)#(num->int->bool)->bool)#num)) q`; `qb:A ring`;
      `(j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num)) q`;
                 `(Mv:num->A->bool) q`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `valuation_lies_over (qb:A ring)
      ((V:num->A->bool) q,(Mv:num->A->bool) q) q` THEN
    SIMP_TAC[valuation_lies_over];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l':(A->A)->(((num->int->
      bool)#(num->int->bool)->bool)#num)->(((num->int->bool)#(num->int->bool)->
      bool)#num)`)) THEN
  SUBGOAL_THEN
   `!t n. t IN group_carrier(galois_group(padic_number_field q,c q) (hq q)) /\
       ~(n = 0)
          ==> cyclotomic_character (qb:A ring) n (local_galois_to_global (qb,c
              q) (j q) t) =
              cyclotomic_character ((c:num->(((num->int->bool)#(num->int->
                  bool)->bool)#num)ring) q) n t`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:(((num->int->bool)#(num->int->bool)->bool)#num)->
       (((num->int->bool)#(num->int->bool)->bool)#num)`; `n:num`] THEN
       STRIP_TAC THEN
    MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL_CYCLOTOMIC_CHARACTER THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `(t:(((num->int->bool)#(num->int->bool)->bool)#num)->(((num->
        int->bool)#(num->int->bool)->bool)#num)) IN
        group_carrier(galois_group(padic_number_field q,c q) (hq q))` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `q:num`; `(c:num->(((num->
      int->bool)#(num->int->bool)->bool)#num)ring) q`;
                 `(hq:num->((num->int->bool)#(num->int->bool)->bool)->(((num->
                     int->bool)#(num->int->bool)->bool)#num)) q`; `(j:num->A->
                     (((num->int->bool)#(num->int->bool)->bool)#num)) q`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated qb {}))
      {ring_of_num (qb:A ring) p} IN SI`
  ASSUME_TAC THENL
   [USE_THEN "SI" (fun th -> REWRITE_TAC[th]) THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `r:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `topological_group (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I)
      (krull_topology(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [profinite_group] o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "profinite_group" &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "maximal_unramified_outside")) (concl th)));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I`;
      `krull_topology(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I`; `M:X group#(K->X->X)`;
                 `act:(A->A)->X->X`;
                 `\g. ring_of_int (r:K ring) (cyclotomic_character (qb:A ring)
                     p g)`]
    DISCRETE_GROUP_MODULE_DUAL_TWIST) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `{}:A->bool`; `SI:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0];
                  STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((Gv:num->(A->A)group) q,galois_group(subfield_generated
       (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
       SI)) I)
      ((iv:num->(A->A)->A->A) q) /\
    continuous_map((topv:num->(A->A)topology) q,
        krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (iv q)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ivdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    ASM_REWRITE_TAC[decomposition_group] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier((Gv:num->(A->A)group) q)
        ==> ring_of_int (r:K ring) (cyclotomic_character (qb:A ring) p
              ((iv:num->(A->A)->A->A) q g)) =
            ring_of_int r (cyclotomic_character qb p g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "ivdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
    ASM_REWRITE_TAC[EXP_1; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `(V:num->A->bool) q`;
                 `(Mv:num->A->bool) q`; `(Gv:num->(A->A)group) q`;
                 `(topv:num->(A->A)topology) q`;
                     `galois_group(subfield_generated (qb:A ring) {},
                     subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI)) I`;
                     `krull_topology(subfield_generated (qb:A ring) {},
                     subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI)) I`;
                 `(iv:num->(A->A)->A->A) q`; `r:K ring`; `p:num`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
                 `\g. ring_of_int (r:K ring) (cyclotomic_character (qb:A ring)
                     p g)`;
                 `(c:num->(((num->int->bool)#(num->int->bool)->bool)#num)ring)
                     q`; `(hq:num->((num->int->bool)#(num->int->bool)->bool)->
                     (((num->int->bool)#(num->int->bool)->bool)#num)) q`;
                 `local_galois_to_global (qb:A ring,(c:num->(((num->int->bool)#
                     (num->int->bool)->bool)#num)ring) q) ((j:num->A->(((num->
                     int->bool)#(num->int->bool)->bool)#num)) q)`;
                 `l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                     (((num->int->bool)#(num->int->bool)->bool)#num)`;
                 `(invf:num->((((num->(((num->int->bool)#(num->int->bool)->
                     bool)#num)->(((num->int->bool)#(num->int->bool)->bool)#
                     num))->K)->bool)->K)) q`]
    QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `2`) THEN REWRITE_TAC[LE_REFL; SUB_REFL]]);;

let MODULE_EXACTNESS_FROM_DIMENSION_FINITE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        field r /\ FINITE(ring_carrier r) /\
        module r M /\ module r N /\ module r P /\
        FINITE(group_carrier(FST N)) /\ FINITE(group_carrier(FST P)) /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,P) g /\
        IMAGE g (group_carrier(FST N)) = group_carrier(FST P) /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = group_id(FST P)) /\
        module_dimension r N <=
        module_dimension r
          (subgroup_generated (FST N) (group_image (FST M,FST N) f),SND N) +
        module_dimension r P
        ==> module_exactness r (M,N,P) (f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `G'':D group`; `e'':A->D->D`; `f:B->C`; `g:C->D`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[module_exactness] THEN
  SUBGOAL_THEN
   `finitely_generated_module r (G':C group,e':A->C->C) /\
    finitely_generated_module r (G'':D group,e'':A->D->D)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `G'':D group`;
                 `e'':A->D->D`; `g:C->D`] MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ASM_REWRITE_TAC[group_image; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (G':C group,e':A->C->C) (IMAGE (f:B->C) (group_carrier G)) /\
    submodule r (G',e') (group_kernel (G',G'':D group) (g:C->D))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM group_image] THEN
      MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
      EXISTS_TAC `e:A->B->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
      EXISTS_TAC `e'':A->D->D` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:B->C) (group_carrier G) SUBSET
    group_kernel (G':C group,G'':D group) (g:C->D)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((G:B group,e:A->B->B),(G':C group,e':A->C->C))
        (f:B->C)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; group_kernel;
                SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. submodule r (G':C group,e':A->C->C) u
        ==> FINITE u /\
            CARD u = CARD(ring_carrier r) EXP
                     module_dimension r (subgroup_generated G' u,e')`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G' u:C group,e':A->C->C)`]
      CARD_MODULE_DIMENSION) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `module r (subgroup_generated G' u:C group,e':A->C->C)`
    ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G':C group)` THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(r:A ring)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_EXP] THEN DISJ2_TAC THEN
  UNDISCH_TAC
   `module_dimension r (G':C group,e':A->C->C) <=
    module_dimension r
     (subgroup_generated G' (group_image (G:B group,G') (f:B->C)),e') +
    module_dimension r (G'':D group,e'':A->D->D)` THEN
  REWRITE_TAC[group_image] THEN ASM_ARITH_TAC);;

let MODULE_HOMOMORPHISM_LOCAL_FUNCTIONALS_SUM = prove
 (`!(r:K ring) (W:I->bool) Q (Z:I->C group#(K->C->C))
    (Y:I->D group#(K->D->D)) (X:B group#(K->B->B)) res th.
        FINITE Q /\ Q SUBSET W /\ module r X /\
        (!q. q IN Q ==> module r (Y q) /\
                        module_homomorphism r (X,Y q) (res q) /\
                        module_homomorphism r (Z q,dual_module r (Y q)) (th q))
        ==> module_homomorphism r (product_module W Z,dual_module r X)
             (\z. RESTRICTION (group_carrier(FST X))
                   (\d. ring_sum r Q (\q. th q (z q) (res q d))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z q. z IN group_carrier(FST(product_module W (Z:I->C group#(K->C->C)))) /\
           q IN W ==> z q IN group_carrier(FST(Z q))) /\
    (!z1 z2 q. q IN W
               ==> group_mul(FST(product_module W Z)) z1 z2 q =
                   group_mul(FST(Z q)) (z1 q) (z2 q)) /\
    (!a z q. q IN W ==> SND(product_module W Z) a z q = SND(Z q) a (z q))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[product_module; PRODUCT_GROUP; cartesian_product; IN_ELIM_THM;
                FST; SND] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q x. q IN Q /\ x IN group_carrier(FST(X:B group#(K->B->B)))
           ==> (res:I->B->D) q x IN group_carrier(FST((Y:I->D group#(K->D->D))
               q))) /\
    (!q x y. q IN Q /\ x IN group_carrier(FST X) /\ y IN group_carrier(FST X)
             ==> res q (group_mul (FST X) x y) =
                 group_mul (FST(Y q)) (res q x) (res q y)) /\
    (!q a x. q IN Q /\ a IN ring_carrier r /\ x IN group_carrier(FST X)
             ==> res q (SND X a x) = SND(Y q) a (res q x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:I` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `res:I->B->D`)) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE] THEN
    SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q c y. q IN Q /\ c IN group_carrier(FST((Z:I->C group#(K->C->C)) q)) /\
             y IN group_carrier(FST((Y:I->D group#(K->D->D)) q))
             ==> (th:I->C->D->K) q c y IN ring_carrier r) /\
    (!q c y1 y2. q IN Q /\ c IN group_carrier(FST(Z q)) /\
                 y1 IN group_carrier(FST(Y q)) /\ y2 IN group_carrier(FST(Y q))
                 ==> th q c (group_mul (FST(Y q)) y1 y2) =
                     ring_add r (th q c y1) (th q c y2)) /\
    (!q c a y. q IN Q /\ c IN group_carrier(FST(Z q)) /\
               a IN ring_carrier r /\ y IN group_carrier(FST(Y q))
               ==> th q c (SND(Y q) a y) = ring_mul r a (th q c y)) /\
    (!q c1 c2 y. q IN Q /\ c1 IN group_carrier(FST(Z q)) /\
                 c2 IN group_carrier(FST(Z q)) /\ y IN group_carrier(FST(Y q))
                 ==> th q (group_mul (FST(Z q)) c1 c2) y =
                     ring_add r (th q c1 y) (th q c2 y)) /\
    (!q a c y. q IN Q /\ a IN ring_carrier r /\ c IN group_carrier(FST(Z q)) /\
               y IN group_carrier(FST(Y q))
               ==> th q (SND(Z q) a c) y = ring_mul r a (th q c y))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!q. q IN Q
          ==> module r ((Y:I->D group#(K->D->D)) q) /\
              (!c. c IN group_carrier(FST((Z:I->C group#(K->C->C)) q))
                   ==> (th:I->C->D->K) q c IN
                       group_carrier(FST(dual_module r (Y q)))) /\
              (!c1 c2. c1 IN group_carrier(FST(Z q)) /\
                       c2 IN group_carrier(FST(Z q))
                       ==> th q (group_mul (FST(Z q)) c1 c2) =
                           group_mul (FST(dual_module r (Y q)))
                             (th q c1) (th q c2)) /\
              (!a c. a IN ring_carrier r /\ c IN group_carrier(FST(Z q))
                     ==> th q (SND(Z q) a c) =
                         SND(dual_module r (Y q)) a (th q c))`
    MP_TAC THENL
     [X_GEN_TAC `q:I` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:I` o check (fun th -> is_forall(concl th)
          &&
        can (find_term (fun t -> t = `th:I->C->D->K`)) (concl th))) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                      FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:I`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; DUAL_MODULE] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_DUAL_MODULE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
               FORALL_IN_IMAGE; DUAL_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
  SUBGOAL_THEN `!q. q IN Q ==> q IN (W:I->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z q. z IN group_carrier(FST(product_module W (Z:I->C group#(K->C->C)))) /\
          q IN Q ==> z q IN group_carrier(FST(Z q))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(MATCH_MP MODULE_SMUL_GEN
    (ASSUME `module r (X:B group#(K->B->B))`)) THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:I->C` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; RING_SUM];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      ASM_SIMP_TAC[GSYM RING_SUM_ADD] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:I` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:K`; `x:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      ASM_SIMP_TAC[GSYM RING_SUM_LMUL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:I` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z1:I->C`; `z2:I->C`] THEN STRIP_TAC THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `z:I->C`] THEN STRIP_TAC THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]]);;

let MODULE_LOCAL_FUNCTIONALS_SUM_SURJECTIVE = prove
 (`!(r:K ring) (W:I->bool) Q (Z:I->C group#(K->C->C))
    (Y:I->D group#(K->D->D)) (X:B group#(K->B->B)) res th q0.
        field r /\ FINITE Q /\ Q SUBSET W /\ q0 IN Q /\
        module r X /\
        (!q. q IN Q ==> module r (Y q) /\ finitely_generated_module r (Y q) /\
                        module_homomorphism r (X,Y q) (res q) /\
                        module_isomorphism r (Z q,dual_module r (Y q)) (th q))
                            /\
        (!x. x IN group_carrier(FST X) /\ res q0 x = group_id(FST(Y q0))
             ==> x = group_id(FST X))
        ==> IMAGE (\z. RESTRICTION (group_carrier(FST X))
                        (\d. ring_sum r Q (\q. th q (z q) (res q d))))
                  (group_carrier(FST(product_module W Z))) =
            group_carrier(FST(dual_module r X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `W:I->bool`; `Q:I->bool`;
                 `Z:I->C group#(K->C->C)`; `Y:I->D group#(K->D->D)`;
                 `X:B group#(K->B->B)`; `res:I->B->D`; `th:I->C->D->K`]
    MODULE_HOMOMORPHISM_LOCAL_FUNCTIONALS_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `lam:B->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [MATCH_MP IN_DUAL_MODULE (ASSUME `module r (X:B group#(K->B->B))`)]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN Q
        ==> module r ((Y:I->D group#(K->D->D)) q) /\
            (!x. x IN group_carrier(FST(X:B group#(K->B->B)))
                 ==> (res:I->B->D) q x IN group_carrier(FST(Y q))) /\
            (!x y. x IN group_carrier(FST X) /\ y IN group_carrier(FST X)
                   ==> res q (group_mul (FST X) x y) =
                       group_mul (FST(Y q)) (res q x) (res q y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier(FST X)
                   ==> res q (SND X a x) = SND(Y q) a (res q x)) /\
            (th:I->C->D->K) q (group_id(FST((Z:I->C group#(K->C->C)) q))) =
            RESTRICTION (group_carrier(FST(Y q))) (\y. ring_0 r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:I` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `th:I->C->D->K`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `module_homomorphism r
        (X:B group#(K->B->B),(Y:I->D group#(K->D->D)) q) ((res:I->B->D) q)` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[DUAL_MODULE]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(q0:I) IN Q`) o
    SPEC `q0:I` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `group_id:C group->C`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(q0:I) IN Q`) o
    SPEC `q0:I` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `th:I->C->D->K`)) (concl th) &&
      can (find_term (fun t -> t =
        `finitely_generated_module:K ring->D group#(K->D->D)->bool`))
        (concl th))) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(X:B group#(K->B->B))) /\
          y IN group_carrier(FST X) /\
          (res:I->B->D) q0 x = res q0 y
          ==> x = y`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_monomorphism (FST(X:B group#(K->B->B)),
                          FST((Y:I->D group#(K->D->D)) q0)) ((res:I->B->D) q0)`
    MP_TAC THENL
     [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[group_monomorphism] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(X:B group#(K->B->B)))
        ==> (@x'. x' IN group_carrier(FST X) /\
                  (res:I->B->D) q0 x' = res q0 x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r ((Y:I->D group#(K->D->D)) q0)
      (IMAGE ((res:I->B->D) q0) (group_carrier(FST(X:B group#(K->B->B)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBMODULE_GEN] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`FST(X:B group#(K->B->B))`;
                     `FST((Y:I->D group#(K->D->D)) q0)`; `(res:I->B->D) q0`]
        SUBGROUP_GROUP_IMAGE) THEN
      REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `SND(X:B group#(K->B->B)) a x` THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (X:B group#(K->B->B))`)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `(Y:I->D group#(K->D->D)) q0`;
                 `IMAGE ((res:I->B->D) q0)
                    (group_carrier(FST(X:B group#(K->B->B))))`;
                 `\y:D. (lam:B->K)
                     (@x. x IN group_carrier(FST(X:B group#(K->B->B))) /\
                          (res:I->B->D) q0 x = y)`]
    MODULE_HOMOMORPHISM_EXTEND_FROM_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [SUBMODULE_GEN] o
      check (fun th -> name_of(fst(strip_comb(concl th))) = "submodule")) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                 FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; FST; SND; ring_module;
                 RING_ADDITIVE_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(X:B group#(K->B->B)))
          ==> (lam:B->K) (@x'. x' IN group_carrier(FST X) /\
                               (res:I->B->D) q0 x' = res q0 x) = lam x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (FST((Y:I->D group#(K->D->D)) q0)) ((res:I->B->D) q0 x)
          (res q0 y) =
        res q0 (group_mul (FST(X:B group#(K->B->B))) x y) /\
        group_mul (FST X) x y IN group_carrier(FST X)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `group_mul (FST(X:B group#(K->B->B))) x y IN
                 group_carrier(FST X)`)]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term is_select) (concl th) &&
          can (find_term ((=) `lam:B->K`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `SND((Y:I->D group#(K->D->D)) q0) a ((res:I->B->D) q0 x) =
        res q0 (SND(X:B group#(K->B->B)) a x) /\
        SND X a x IN group_carrier(FST X)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_GEN
          (ASSUME `module r (X:B group#(K->B->B))`)];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `SND(X:B group#(K->B->B)) a x IN group_carrier(FST X)`)]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term is_select) (concl th) &&
          can (find_term ((=) `lam:B->K`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:D->K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(FST((Y:I->D group#(K->D->D)) q0))) (m:D->K) IN
    group_carrier(FST(dual_module r (Y q0)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o check (fun th ->
      concl th = `module_isomorphism r
        ((Z:I->C group#(K->C->C)) q0,
         dual_module r ((Y:I->D group#(K->D->D)) q0))
        ((th:I->C->D->K) q0)`)) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_carrier(FST((Y:I->D group#(K->D->D)) q0))) (m:D->K)`)
       THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    ASSUME_TAC)) THEN
  EXISTS_TAC
   `RESTRICTION W (\v. if v = q0 then a
                       else group_id(FST((Z:I->C group#(K->C->C)) v)))` THEN
  SUBGOAL_THEN `!q. q IN Q ==> q IN (W:I->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(X:B group#(K->B->B)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (Q:I->bool) (\q. if q = q0 then (lam:B->K) d else ring_0 r)`
         THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RESTRICTION; FUN_IN_IMAGE];
      FIRST_X_ASSUM(MP_TAC o SPEC `q:I` o check (fun th -> is_forall(concl th)
          &&
        can (find_term (fun t -> t = `group_id:C group->C`)) (concl th))) THEN
      ASM_SIMP_TAC[RESTRICTION]];
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID]]);;

let MODULE_LOCAL_PAIRINGS_SUM = prove
 (`!(r:K ring) (W:I->bool) Q (Z:I->C group#(K->C->C))
    (Y:I->D group#(K->D->D)) (X:B group#(K->B->B)) res P q0.
        field r /\ FINITE Q /\ Q SUBSET W /\ q0 IN Q /\ module r X /\
        (!q. q IN Q ==> module r (Y q) /\ finitely_generated_module r (Y q) /\
                        module_homomorphism r (X,Y q) (res q) /\
                        module_isomorphism r (Z q,dual_module r (Y q))
                          (\a. RESTRICTION (group_carrier(FST(Y q))) (P q a)))
                              /\
        (!x. x IN group_carrier(FST X) /\ res q0 x = group_id(FST(Y q0))
             ==> x = group_id(FST X))
        ==> module_homomorphism r (product_module W Z,dual_module r X)
             (\z. RESTRICTION (group_carrier(FST X))
                   (\d. ring_sum r Q (\q. P q (z q) (res q d)))) /\
            IMAGE (\z. RESTRICTION (group_carrier(FST X))
                        (\d. ring_sum r Q (\q. P q (z q) (res q d))))
                  (group_carrier(FST(product_module W Z))) =
            group_carrier(FST(dual_module r X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `W:I->bool`; `Q:I->bool`;
                 `Z:I->C group#(K->C->C)`; `Y:I->D group#(K->D->D)`;
                 `X:B group#(K->B->B)`; `res:I->B->D`;
                 `\q a. RESTRICTION (group_carrier(FST((Y:I->D group#(K->D->D))
                     q)))
                          ((P:I->C->D->K) q a)`; `q0:I`]
    MODULE_LOCAL_FUNCTIONALS_SUM_SURJECTIVE) THEN
  MP_TAC(ISPECL [`r:K ring`; `W:I->bool`; `Q:I->bool`;
                 `Z:I->C group#(K->C->C)`; `Y:I->D group#(K->D->D)`;
                 `X:B group#(K->B->B)`; `res:I->B->D`;
                 `\q a. RESTRICTION (group_carrier(FST((Y:I->D group#(K->D->D))
                     q)))
                          ((P:I->C->D->K) q a)`]
    MODULE_HOMOMORPHISM_LOCAL_FUNCTIONALS_SUM) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\z. RESTRICTION (group_carrier(FST(X:B group#(K->B->B))))
          (\d. ring_sum r Q
                (\q. RESTRICTION (group_carrier(FST((Y:I->D group#(K->D->D))
                    q)))
                       ((P:I->C->D->K) q (z q)) ((res:I->B->D) q d)))) =
    (\z. RESTRICTION (group_carrier(FST X))
          (\d. ring_sum r Q (\q. P q (z q) (res q d))))`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:I->C` THEN
    REWRITE_TAC[] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:I` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:I` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `P:I->C->D->K`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `d:B` o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
        THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool)
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M:X group#(K->X->X)) act.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M act /\
        FINITE(group_carrier(FST M))
        ==> profinite_group (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) /\
            group_homomorphism(galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I,unit_group r)
                (\g. ring_of_int r (cyclotomic_character qb p g)) /\
            discrete_group_module r (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                M) (hom_module_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) /\
            !q. q IN W /\ ~(q = 0)
                ==> profinite_group (Gv q) (topv q) /\
                    group_homomorphism(Gv q,galois_group(subfield_generated qb
                        {},subfield_generated qb
                        (maximal_unramified_outside (subfield_generated qb
                        {},qb) I SI)) I) (iv q) /\
                    continuous_map(topv q,krull_topology(subfield_generated qb
                        {},subfield_generated qb
                        (maximal_unramified_outside (subfield_generated qb
                        {},qb) I SI)) I) (iv q) /\
                    discrete_group_module r (Gv q) (topv q) M (\g. act(iv q g))
                        /\
                    discrete_group_module r (Gv q) (topv q) (dual_module r M)
                      (\g. hom_module_action (galois_group(subfield_generated
                          qb {},subfield_generated qb
                          (maximal_unramified_outside (subfield_generated qb
                          {},qb) I SI)) I) M act (\g. ring_mul r
                          (ring_of_int r (cyclotomic_character qb p g))) (iv q
                          g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 (LABEL_TAC "SI")
  (CONJUNCTS_THEN2 (LABEL_TAC "place")
  (CONJUNCTS_THEN2 (LABEL_TAC "ivdef" o GEN_REWRITE_RULE I [GSYM I_THM])
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 (LABEL_TAC "dataA")
  (CONJUNCTS_THEN2 ASSUME_TAC
  ASSUME_TAC)))))))))))))))))) THEN
  SUBGOAL_THEN `field(qb:A ring) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated qb {}))
      {ring_of_num (qb:A ring) p} IN SI`
  ASSUME_TAC THENL
   [USE_THEN "SI" (fun th -> REWRITE_TAC[th]) THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `profinite_group (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I)
      (krull_topology(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I)` ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `r:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `topological_group (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I)
      (krull_topology(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I`;
      `krull_topology(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I`; `M:X group#(K->X->X)`;
                 `act:(A->A)->X->X`;
                 `\g. ring_of_int (r:K ring) (cyclotomic_character (qb:A ring)
                     p g)`]
    DISCRETE_GROUP_MODULE_DUAL_TWIST) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`qb:A ring`; `{}:A->bool`; `SI:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0];
                  STRIP_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP (SPEC `q:num` (ASSUME
      `!q. q IN (W:num->bool) ==> q = 0 \/ prime q`))
      (CONJUNCT1(ASSUME `q IN (W:num->bool) /\ ~(q = 0)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "place" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `q IN
      (W:num->bool) /\ ~(q = 0)`))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `(V:num->A->bool) q`;
                 `(Mv:num->A->bool) q`; `(Gv:num->(A->A)group) q`;
                 `(topv:num->(A->A)topology) q`]
    QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((Gv:num->(A->A)group) q,galois_group(subfield_generated
       (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
       SI)) I)
      ((iv:num->(A->A)->A->A) q) /\
    continuous_map((topv:num->(A->A)topology) q,
        krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (iv q)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ivdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    ASM_REWRITE_TAC[decomposition_group] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) q) (topv q)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group] o
      check (fun th -> concl th =
        `profinite_group ((Gv:num->(A->A)group) q) (topv q)`));
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
  MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I SI)) I`; `krull_topology(subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I`] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_0_SAME = prove
 (`!r G (top:K topology) G' (top':K topology) (M:B group#(A->B->B))
    (act:K->B->B) (p:K->K) d.
        profinite_group G top /\ profinite_group G' top' /\
        discrete_group_module r G top M act /\
        discrete_group_module r G' top' M (\g. act(p g)) /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        d IN group_carrier(FST(group_continuous_cohomology G top M act 0))
        ==> group_continuous_compatible_cohomology_map G' top' M
              (\g. act(p g)) 0 p (\x. x) d = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `d IN group_carrier(FST(group_continuous_cohomology (G:K group) top
                              (M:B group#(A->B->B)) act 0))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[discrete_group_module]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G':K group`;
                 `top':K topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `\g:K. (act:K->B->B) ((p:K->K) g)`;
                     `p:K->K`;
                 `\x:B. x`; `x:B`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_0) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  SIMP_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_ONTO = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool)
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M:X group#(K->X->X)) act.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M act /\
        FINITE(group_carrier(FST M))
        ==> module_homomorphism r (product_module W (\v.
            group_continuous_cohomology (Gv v) (topv v) M (\g. act(iv v g)) 2),
            dual_module r (group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (dual_module r M)
            (hom_module_action (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act (\g.
            ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0)) (\z.
            RESTRICTION (group_carrier(FST(group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (dual_module r M)
            (hom_module_action (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act (\g.
            ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0)))
            (\d. ring_sum r {q | q IN W /\ ~(q = 0)} (\q. invf q
            (group_continuous_cup_product (galois_group(padic_number_field q,c
            q) (hq q)) (krull_topology(padic_number_field q,c q) (hq q))
            (ring_additive_group r,ring_mul r) (\g a. ring_mul r (ring_of_int r
            (cyclotomic_character (c q) p g)) a) (hom_module_action
            (galois_group(padic_number_field q,c q) (hq q)) M (\t. act(iv q
            (local_galois_to_global (qb,c q) (j q) t))) (\g a. ring_mul r
            (ring_of_int r (cyclotomic_character (c q) p g)) a)) (\(m:X) (f:X->
            K). f m) 2 0 (group_continuous_compatible_cohomology_map
            (galois_group(padic_number_field q,c q) (hq q))
            (krull_topology(padic_number_field q,c q) (hq q)) M (\t. act(iv q
            (local_galois_to_global (qb,c q) (j q) t))) 2
            (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
            (group_continuous_compatible_cohomology_map
            (galois_group(padic_number_field q,c q) (hq q))
            (krull_topology(padic_number_field q,c q) (hq q)) (dual_module r M)
            (hom_module_action (galois_group(padic_number_field q,c q) (hq q))
            M (\t. act(iv q (local_galois_to_global (qb,c q) (j q) t))) (\g a.
            ring_mul r (ring_of_int r (cyclotomic_character (c q) p g)) a)) 0
            (local_galois_to_global (qb,c q) (j q)) (\x. x)
            (group_continuous_compatible_cohomology_map (Gv q) (topv q)
            (dual_module r M) (\g. hom_module_action
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) M act (\g. ring_mul r (ring_of_int r
            (cyclotomic_character qb p g))) (iv q g)) 0 (iv q) (\x. x) d))))))
            /\
            IMAGE (\z. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                M) (hom_module_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0)))
                (\d. ring_sum r {q | q IN W /\ ~(q = 0)} (\q. invf q
                (group_continuous_cup_product (galois_group(padic_number_field
                q,c q) (hq q)) (krull_topology(padic_number_field q,c q) (hq
                q)) (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                (ring_of_int r (cyclotomic_character (c q) p g)) a)
                (hom_module_action (galois_group(padic_number_field q,c q) (hq
                q)) M (\t. act(iv q (local_galois_to_global (qb,c q) (j q) t)))
                (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                g)) a)) (\(m:X) (f:X->K). f m) 2 0
                (group_continuous_compatible_cohomology_map
                (galois_group(padic_number_field q,c q) (hq q))
                (krull_topology(padic_number_field q,c q) (hq q)) M (\t. act(iv
                q (local_galois_to_global (qb,c q) (j q) t))) 2
                (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
                (group_continuous_compatible_cohomology_map
                (galois_group(padic_number_field q,c q) (hq q))
                (krull_topology(padic_number_field q,c q) (hq q)) (dual_module
                r M) (hom_module_action (galois_group(padic_number_field q,c q)
                (hq q)) M (\t. act(iv q (local_galois_to_global (qb,c q) (j q)
                t))) (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c
                q) p g)) a)) 0 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                (group_continuous_compatible_cohomology_map (Gv q) (topv q)
                (dual_module r M) (\g. hom_module_action
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv q
                g)) 0 (iv q) (\x. x) d)))))) (group_carrier(FST(product_module
                W (\v. group_continuous_cohomology (Gv v) (topv v) M (\g.
                act(iv v g)) 2)))) = group_carrier(FST(dual_module r
                (group_continuous_cohomology (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                M) (hom_module_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g))))
                0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ld" (MATCH_MP
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA th) THEN
    MP_TAC(MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA th) THEN
    MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 (K ALL_TAC)
  (CONJUNCTS_THEN2 (K ALL_TAC)
  (CONJUNCTS_THEN2 (K ALL_TAC)
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 (K ALL_TAC)
  (CONJUNCTS_THEN2 ASSUME_TAC
  ASSUME_TAC)))))))))))))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc")))) THEN
  SUBGOAL_THEN `~(p = 0) /\ module (r:K ring) (M:X group#(K->X->X))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; discrete_group_module; group_module]; ALL_TAC]
       THEN
  SUBGOAL_THEN
   `module r (dual_module r (M:X group#(K->X->X))) /\
    FINITE(group_carrier(FST(dual_module r M)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:K ring`; `M:X group#(K->X->X)`]
      MODULE_DIMENSION_DUAL_MODULE) THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE; MODULE_DUAL_MODULE] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:K ring`; `dual_module r (M:X group#(K->X->X))`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN (W:num->bool) /\ ~(q = 0)
         ==> module (r:K ring) (group_continuous_cohomology ((Gv:num->(A->
             A)group) q) ((topv:num->(A->A)topology) q) (dual_module r (M:X
             group#(K->X->X))) (\g. hom_module_action
             (galois_group(subfield_generated (qb:A ring) {},
             subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I SI)) I) M (act:(A->A)->X->
             X) (\g. ring_mul r (ring_of_int r (cyclotomic_character qb p g)))
             ((iv:num->(A->A)->A->A) q g)) 0) /\
             finitely_generated_module r (group_continuous_cohomology (Gv q)
                 (topv q) (dual_module r M) (\g. hom_module_action
                 (galois_group(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) M act (\g.
                 ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                 q g)) 0) /\
             module_homomorphism r (group_continuous_cohomology
                 (galois_group(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I)
                 (krull_topology(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) (dual_module
                 r M) (hom_module_action (galois_group(subfield_generated qb
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) M act (\g.
                 ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0,
                 group_continuous_cohomology (Gv q) (topv q) (dual_module r M)
                 (\g. hom_module_action (galois_group(subfield_generated qb
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) M act (\g.
                 ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                 q g)) 0) (group_continuous_compatible_cohomology_map (Gv q)
                 (topv q) (dual_module r M) (\g. hom_module_action
                 (galois_group(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) M act (\g.
                 ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                 q g)) 0 (iv q) (\x. x)) /\
             module_isomorphism r (group_continuous_cohomology (Gv q) (topv q)
                 M (\g. act(iv q g)) 2,dual_module r
                 (group_continuous_cohomology (Gv q) (topv q) (dual_module r M)
                 (\g. hom_module_action (galois_group(subfield_generated qb
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) M act (\g.
                 ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                 q g)) 0)) (\a. RESTRICTION
                 (group_carrier(FST(group_continuous_cohomology (Gv q) (topv q)
                 (dual_module r M) (\g. hom_module_action
                 (galois_group(subfield_generated qb {},
                 subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I) M act (\g.
                 ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                 q g)) 0))) (\b. (invf:num->((((num->(((num->int->bool)#(num->
                 int->bool)->bool)#num)->(((num->int->bool)#(num->int->bool)->
                 bool)#num))->K)->bool)->K)) q (group_continuous_cup_product
                 (galois_group(padic_number_field q,(c:num->(((num->int->bool)#
                 (num->int->bool)->bool)#num)ring) q) ((hq:num->((num->int->
                 bool)#(num->int->bool)->bool)->(((num->int->bool)#(num->int->
                 bool)->bool)#num)) q)) (krull_topology(padic_number_field q,c
                 q) (hq q)) (ring_additive_group r,ring_mul r) (\g a. ring_mul
                 r (ring_of_int r (cyclotomic_character (c q) p g)) a)
                 (hom_module_action (galois_group(padic_number_field q,c q) (hq
                 q)) M (\t. act(iv q (local_galois_to_global (qb,c q) ((j:num->
                 A->(((num->int->bool)#(num->int->bool)->bool)#num)) q) t)))
                 (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                 g)) a)) (\(m:X) (f:X->K). f m) 2 0
                 (group_continuous_compatible_cohomology_map
                 (galois_group(padic_number_field q,c q) (hq q))
                 (krull_topology(padic_number_field q,c q) (hq q)) M (\t.
                 act(iv q (local_galois_to_global (qb,c q) (j q) t))) 2
                 (local_galois_to_global (qb,c q) (j q)) (\x. x) a)
                 (group_continuous_compatible_cohomology_map
                 (galois_group(padic_number_field q,c q) (hq q))
                 (krull_topology(padic_number_field q,c q) (hq q)) (dual_module
                 r M) (hom_module_action (galois_group(padic_number_field q,c
                 q) (hq q)) M (\t. act(iv q (local_galois_to_global (qb,c q) (j
                 q) t))) (\g a. ring_mul r (ring_of_int r (cyclotomic_character
                 (c q) p g)) a)) 0 (local_galois_to_global (qb,c q) (j q)) (\x.
                 x) b))))` (LABEL_TAC "perq") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o C MP (ASSUME `q IN (W:num->bool) /\ ~(q = 0)`) o
        SPEC `q:num`) THEN
    STRIP_TAC THEN
    USE_THEN "ld" (MP_TAC o C MP (ASSUME `q IN (W:num->bool) /\ ~(q = 0)`) o
        SPEC `q:num`) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `module r (group_continuous_cohomology ((Gv:num->(A->A)group)
        q) ((topv:num->(A->A)topology) q) (dual_module (r:K ring) (M:X group#
        (K->X->X))) (\g. hom_module_action (galois_group(subfield_generated
        (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated qb {},qb) I
        SI)) I) M (act:(A->A)->X->X) (\g. ring_mul r (ring_of_int r
        (cyclotomic_character qb p g))) ((iv:num->(A->A)->A->A) q g)) 0)`
        ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:K ring`; `(Gv:num->(A->A)group) q`;
                     `(topv:num->(A->A)topology) q`;
                     `dual_module r (M:X group#(K->X->X))`;
                     `\g. hom_module_action (galois_group(subfield_generated
                         (qb:A ring) {},subfield_generated qb
                         (maximal_unramified_outside (subfield_generated (qb:A
                         ring) {},qb) I SI)) I) (M:X group#(K->X->X))
                         (act:(A->A)->X->X) (\g. ring_mul (r:K ring)
                         (ring_of_int r (cyclotomic_character qb p g)))
                         ((iv:num->(A->A)->A->A) q g)`]
        GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(dual_module r (M:X group#(K->X->X))))` THEN
      ASM_REWRITE_TAC[group_invariants; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`r:K ring`; `galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I`;
          `krull_topology(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I`;
                     `(Gv:num->(A->A)group) q`; `(topv:num->(A->A)topology) q`;
                     `dual_module r (M:X group#(K->X->X))`; `hom_module_action
                         (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                         (subfield_generated (qb:A ring) {},qb) I SI))
                         I) (M:X group#(K->X->X)) (act:(A->A)->X->X) (\g.
                         ring_mul (r:K ring) (ring_of_int r
                         (cyclotomic_character qb p g)))`;
                     `dual_module r (M:X group#(K->X->X))`; `\g.
                         hom_module_action (galois_group(subfield_generated
                         (qb:A ring) {},subfield_generated qb
                         (maximal_unramified_outside (subfield_generated (qb:A
                         ring) {},qb) I SI)) I) (M:X group#(K->X->X))
                         (act:(A->A)->X->X) (\g. ring_mul (r:K ring)
                         (ring_of_int r (cyclotomic_character qb p g)))
                         ((iv:num->(A->A)->A->A) q g)`;
                     `(iv:num->(A->A)->A->A) q`; `\x:X->K. x`; `0`]
        GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `W:num->bool`; `{q | q IN (W:num->bool) /\ ~(q =
      0)}`; `\v. group_continuous_cohomology ((Gv:num->(A->A)group) v)
      ((topv:num->(A->A)topology) v) (M:X group#(K->X->X)) (\g. (act:(A->A)->X->
      X)((iv:num->(A->A)->A->A) v g)) 2`; `\q. group_continuous_cohomology
      ((Gv:num->(A->A)group) q) ((topv:num->(A->A)topology) q) (dual_module
      (r:K ring) (M:X group#(K->X->X))) (\g. hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I) M (act:(A->A)->X->X) (\g. ring_mul r
      (ring_of_int r (cyclotomic_character qb p g))) ((iv:num->(A->A)->A->A) q
      g)) 0`; `group_continuous_cohomology (galois_group(subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) I SI)) I)
      (krull_topology(subfield_generated qb {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I SI))
      I) (dual_module (r:K ring) (M:X group#(K->X->X))) (hom_module_action
      (galois_group(subfield_generated qb {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I SI))
      I) M (act:(A->A)->X->X) (\g. ring_mul r (ring_of_int r
      (cyclotomic_character qb p g)))) 0`;
                 `\q. group_continuous_compatible_cohomology_map ((Gv:num->(A->
                     A)group) q) ((topv:num->(A->A)topology) q) (dual_module
                     (r:K ring) (M:X group#(K->X->X))) (\g. hom_module_action
                     (galois_group(subfield_generated (qb:A ring) {},
                     subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI)) I) M
                     (act:(A->A)->X->X) (\g. ring_mul r (ring_of_int r
                     (cyclotomic_character qb p g))) ((iv:num->(A->A)->A->A) q
                     g)) 0 (iv q) (\x. x)`; `\q a b. (invf:num->((((num->
                     (((num->int->bool)#(num->int->bool)->bool)#num)->(((num->
                     int->bool)#(num->int->bool)->bool)#num))->K)->bool)->K)) q
                     (group_continuous_cup_product
                     (galois_group(padic_number_field q,(c:num->(((num->int->
                     bool)#(num->int->bool)->bool)#num)ring) q) ((hq:num->
                     ((num->int->bool)#(num->int->bool)->bool)->(((num->int->
                     bool)#(num->int->bool)->bool)#num)) q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group (r:K ring),ring_mul r) (\g a.
                     ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                     g)) a) (hom_module_action (galois_group(padic_number_field
                     q,c q) (hq q)) (M:X group#(K->X->X)) (\t. (act:(A->A)->X->
                     X)((iv:num->(A->A)->A->A) q (local_galois_to_global ((qb:A
                     ring),c q) ((j:num->A->(((num->int->bool)#(num->int->
                     bool)->bool)#num)) q) t))) (\g a. ring_mul r (ring_of_int
                     r (cyclotomic_character (c q) p g)) a)) (\(m:X) (f:X->K).
                     f m) 2 0 (group_continuous_compatible_cohomology_map
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q)) M (\t.
                     act(iv q (local_galois_to_global (qb,c q) (j q) t))) 2
                     (local_galois_to_global (qb,c q) (j q)) (\x. x) a)
                     (group_continuous_compatible_cohomology_map
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (dual_module r M) (hom_module_action
                     (galois_group(padic_number_field q,c q) (hq q)) M (\t.
                     act(iv q (local_galois_to_global (qb,c q) (j q) t))) (\g
                     a. ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                     g)) a)) 0 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                     b))`; `p:num`]
    MODULE_LOCAL_PAIRINGS_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r (group_continuous_cohomology
      (galois_group(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I SI)) I) (krull_topology(subfield_generated
      qb {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I) (dual_module (r:K ring)
      (M:X group#(K->X->X))) (hom_module_action
      (galois_group(subfield_generated qb {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I SI))
      I) M (act:(A->A)->X->X) (\g. ring_mul r (ring_of_int r
      (cyclotomic_character qb p g)))) 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  USE_THEN "loc" (MP_TAC o C MP (CONJ (ASSUME `p IN (W:num->bool)`) (ASSUME
      `~(p = 0)`)) o SPEC `p:num`) THEN
  STRIP_TAC THEN
  USE_THEN "perq" (MP_TAC o C MP (CONJ (ASSUME `p IN (W:num->bool)`) (ASSUME
      `~(p = 0)`)) o SPEC `p:num`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(FST(group_continuous_cohomology
       (galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) I SI)) I) (krull_topology(subfield_generated
       qb {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated qb {},qb) I SI)) I) (dual_module (r:K ring)
       (M:X group#(K->X->X))) (hom_module_action
       (galois_group(subfield_generated qb {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
       SI)) I) M (act:(A->A)->X->X) (\g. ring_mul r (ring_of_int r
       (cyclotomic_character qb p g)))) 0)) ==>
       (group_continuous_compatible_cohomology_map ((Gv:num->(A->A)group) p)
       ((topv:num->(A->A)topology) p) (dual_module (r:K ring) (M:X group#(K->X->
       X))) (\g. hom_module_action (galois_group(subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated qb {},qb) I SI)) I) M (act:(A->A)->X->X)
       (\g. ring_mul r (ring_of_int r (cyclotomic_character qb p g))) ((iv:num->
       (A->A)->A->A) p g)) 0 (iv p) (\x. x)) d = d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_0_SAME THEN
    MAP_EVERY EXISTS_TAC [`r:K ring`; `galois_group(subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I`;
        `krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I`] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:((num->A->A)->X->K)->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "module_homomorphism")) THEN
  ASM_SIMP_TAC[GROUP_ID] THEN ASM_SMT_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_RES = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool)
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M:X group#(K->X->X)) act.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M act /\
        FINITE(group_carrier(FST M))
        ==> !x. x IN group_carrier(FST(group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act 2))
                ==> (\z. RESTRICTION
                    (group_carrier(FST(group_continuous_cohomology
                    (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I)
                    (krull_topology(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I)
                    (dual_module r M) (hom_module_action
                    (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I) M act (\g.
                    ring_mul r (ring_of_int r (cyclotomic_character qb p g))))
                    0))) (\d. ring_sum r {q | q IN W /\ ~(q = 0)} (\q. invf q
                    (group_continuous_cup_product
                    (galois_group(padic_number_field q,c q) (hq q))
                    (krull_topology(padic_number_field q,c q) (hq q))
                    (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                    (ring_of_int r (cyclotomic_character (c q) p g)) a)
                    (hom_module_action (galois_group(padic_number_field q,c q)
                    (hq q)) M (\t. act(iv q (local_galois_to_global (qb,c q) (j
                    q) t))) (\g a. ring_mul r (ring_of_int r
                    (cyclotomic_character (c q) p g)) a)) (\(m:X) (f:X->K). f
                    m) 2 0 (group_continuous_compatible_cohomology_map
                    (galois_group(padic_number_field q,c q) (hq q))
                    (krull_topology(padic_number_field q,c q) (hq q)) M (\t.
                    act(iv q (local_galois_to_global (qb,c q) (j q) t))) 2
                    (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
                    (group_continuous_compatible_cohomology_map
                    (galois_group(padic_number_field q,c q) (hq q))
                    (krull_topology(padic_number_field q,c q) (hq q))
                    (dual_module r M) (hom_module_action
                    (galois_group(padic_number_field q,c q) (hq q)) M (\t.
                    act(iv q (local_galois_to_global (qb,c q) (j q) t))) (\g a.
                    ring_mul r (ring_of_int r (cyclotomic_character (c q) p g))
                    a)) 0 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                    (group_continuous_compatible_cohomology_map (Gv q) (topv q)
                    (dual_module r M) (\g. hom_module_action
                    (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I) M act (\g.
                    ring_mul r (ring_of_int r (cyclotomic_character qb p g)))
                    (iv q g)) 0 (iv q) (\x. x) d)))))) ((\x. RESTRICTION W (\v.
                    group_continuous_compatible_cohomology_map (Gv v) (topv v)
                    M (\g. act(iv v g)) 2 (iv v) (\x. x) x)) x) =
                    group_id(FST(dual_module r (group_continuous_cohomology
                    (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I)
                    (krull_topology(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I)
                    (dual_module r M) (hom_module_action
                    (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I SI)) I) M act (\g.
                    ring_mul r (ring_of_int r (cyclotomic_character qb p g))))
                    0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `2` o
    MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_PAIRING_RECIPROCITY) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL] THEN DISCH_THEN(LABEL_TAC "orth") THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_conj(concl th))) THEN
  X_GEN_TAC `x:((num->A->A)->X)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module r (group_continuous_cohomology
      (galois_group(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I SI)) I) (krull_topology(subfield_generated
      qb {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I) (dual_module (r:K ring)
      (M:X group#(K->X->X))) (hom_module_action
      (galois_group(subfield_generated qb {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I SI))
      I) M (act:(A->A)->X->X) (\g. ring_mul r (ring_of_int r
      (cyclotomic_character qb p g)))) 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_MODULE] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `d:((num->A->A)->X->K)->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "orth" (MP_TAC o SPECL [`x:((num->A->A)->X)->bool`;
                                   `d:((num->A->A)->X->K)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM
      th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_SETTING = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq j e (r:K
     ring) (N:X group#(K->X->X)).
    ring_char (qb:A ring) = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated (qb:A ring) {},qb) I /\
     field (r:K ring) /\ FINITE(ring_carrier r) /\ ring_char r = p /\ ~(p = 2)
       /\
     FINITE (W:num->bool) /\ 0 IN W /\ p IN W /\ (!v. v IN W ==> v = 0 \/ prime
       v) /\
     (!P. P IN (SI:(A->bool)->bool) <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated (ring_of_integers(subfield_generated (qb:A
                ring) {})) {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0) ==> valuation_lies_over qb ((V:num->A->bool)
       q,(Mv:num->A->bool) q) q) /\
     (ccj:A->A) IN group_carrier(galois_group(subfield_generated (qb:A ring)
       {},qb) I) /\
     group_mul (galois_group(subfield_generated (qb:A ring) {},qb) I)
       ccj ccj = group_id (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated (qb:A ring) {},qb) I)) /\
     (Gv:num->(A->A)group) 0 = subgroup_generated
       (galois_group(subfield_generated (qb:A ring) {},qb) I) {ccj} /\
     (topv:num->(A->A)topology) 0 = discrete_topology(group_carrier(Gv 0)) /\
     (!q. q IN W /\ ~(q = 0)
          ==> Gv q = decomposition_group(subfield_generated (qb:A ring) {},qb) I (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology (krull_topology(subfield_generated (qb:A
                ring) {},qb) I) (group_carrier(Gv q))) /\
     (!v. (iv:num->(A->A)->A->A) v = (\f x. if x IN maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)
       then f x else x)) /\
     (!q. q IN W /\ ~(q = 0)
          ==> algebraic_extension(padic_number_field q,(c:num->(((num->int->
            bool)#(num->int->bool)->bool)#num) ring) q) (hq q) /\
              algebraically_closed_field (c q) /\
              ring_monomorphism(qb,c q) (j q) /\
              {x | x IN ring_carrier qb /\
                   integral_element (padic_integer_ring q,c q)
                     (hq q o padic_integer_inclusion q) (j q x)} = V q) /\
     (e:A->bool) subfield_of qb /\ e SUBSET maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool) /\
     number_field(subfield_generated qb e) /\
     (!z. z IN ring_carrier qb /\ ring_pow qb z p = ring_1 qb ==> z IN e) /\
     module r (N:X group#(K->X->X)) /\ FINITE(group_carrier(FST N))
     ==> discrete_group_module (r:K ring) (galois_group(subfield_generated
         (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I) (krull_topology(subfield_generated
         (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I) (group_coinduced
         (galois_group(subfield_generated (qb:A ring) {},
         subfield_generated qb (maximal_unramified_outside (subfield_generated
         (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
         (group_carrier(galois_group(subfield_generated qb (e:A->bool),
         subfield_generated qb (maximal_unramified_outside (subfield_generated
         (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)) (N:X group#
         (K->X->X)) (\g x. x)) (group_coinduced_action
         (galois_group(subfield_generated (qb:A ring) {},
         subfield_generated qb (maximal_unramified_outside (subfield_generated
         (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)) /\
         FINITE(group_carrier(FST(group_coinduced
             (galois_group(subfield_generated (qb:A ring) {},
             subfield_generated qb (maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
             bool))) I) (group_carrier(galois_group(subfield_generated qb (e:A->
             bool),subfield_generated qb (maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
             bool))) I)) (N:X group#(K->X->X)) (\g x. x)))) /\
         group_carrier((Gv:num->(A->A)group) 0) HAS_SIZE 2 /\
         (!v. v IN W
              ==> profinite_group (Gv v) ((topv:num->(A->A)topology) v) /\
                  group_homomorphism (Gv v,galois_group(subfield_generated
                      (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) I (SI:(A->bool)->bool))) I)
                      ((iv:num->(A->A)->A->A) v) /\
                  continuous_map (topv v,krull_topology(subfield_generated
                      (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) I (SI:(A->bool)->bool))) I) (iv
                      v))`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "SI" o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "ivr" o GEN_REWRITE_RULE I [GSYM I_THM] o check (fun
    th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_eq b && is_comb(lhs b) &&
     (try fst(dest_var(rator(lhs b))) = "iv" with Failure _ -> false)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "val" o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b &&
     (try fst(dest_const(fst(strip_comb(snd(dest_imp b))))) =
          "valuation_lies_over" with Failure _ -> false)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Gvq" o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_conj(snd(dest_imp b)) &&
     (try fst(dest_var(rator(lhs(fst(dest_conj(snd(dest_imp b))))))) = "Gv"
      with Failure _ -> false)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "cq" o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_conj(snd(dest_imp b)) &&
     (try fst(dest_const(fst(strip_comb(fst(dest_conj(snd(dest_imp b))))))) =
          "algebraic_extension" with Failure _ -> false)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "mup" o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "z"))
      THEN
  FIRST_X_ASSUM(LABEL_TAC "Wp" o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_disj(snd(dest_imp b)))))) THEN
  (SUBGOAL_THEN `field(qb:A ring) /\ integral_domain qb /\ prime p /\ ~(p = 0)
    /\ 1 < p /\ ODD p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
     FIELD_IMP_INTEGRAL_DOMAIN] THEN
    SUBGOAL_THEN `prime p` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_char (r:K ring) = p`)) THEN
      MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`]
    NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `{}:A->bool`; `SI:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `FINITE {left_coset (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I) g
     (group_carrier(galois_group(subfield_generated qb (e:A->
     bool),subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)) | g |
            g IN group_carrier(galois_group(subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
              bool))) I)} /\
    FINITE {right_coset (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
      (group_carrier(galois_group(subfield_generated qb (e:A->
      bool),subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
      I)) g | g |
            g IN group_carrier(galois_group(subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
              bool))) I)} /\
    topspace(krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I) =
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I) /\
    topological_group (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
      (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
      EXISTS_TAC `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I`; `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I`; `group_carrier(galois_group(subfield_generated qb (e:A->
        bool),subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I)`]
        PROFINITE_GROUP_FINITE_INDEX) THEN
      ASM_REWRITE_TAC[group_cosets];
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `profinite_group (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
          bool))) I) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
          bool))) I)`)) THEN
      SIMP_TAC[profinite_group; topological_group];
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `profinite_group (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
          bool))) I) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
          bool))) I)`)) THEN
      SIMP_TAC[profinite_group]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module (r:K ring) (subgroup_generated
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
     (group_carrier(galois_group(subfield_generated qb (e:A->
     bool),subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)))
      (subtopology (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I) (group_carrier(galois_group(subfield_generated qb (e:A->
        bool),subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I))) (N:X group#(K->X->X)) (\g x. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `profinite_group (galois_group(subfield_generated qb (e:A->
        bool),subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I) (krull_topology(subfield_generated qb (e:A->bool),subfield_generated
        qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)`)) THEN
    SIMP_TAC[profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module (r:K ring) (galois_group(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I) (group_coinduced
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
     (group_carrier(galois_group(subfield_generated qb (e:A->
     bool),subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)) (N:X group#(K->X->
     X)) (\g x. x))
      (group_coinduced_action (galois_group(subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I)) /\
    module r (group_coinduced (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
      I) (group_carrier(galois_group(subfield_generated qb (e:A->
      bool),subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
      I)) (N:X group#(K->X->X)) (\g x. x)) /\
    FINITE(group_carrier(FST(group_coinduced (galois_group(subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
      I) (group_carrier(galois_group(subfield_generated qb (e:A->
      bool),subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
      I)) (N:X group#(K->X->X)) (\g x. x))))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_module (r:K ring) (subgroup_generated
       (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) I (SI:(A->bool)->bool))) I)
       (group_carrier(galois_group(subfield_generated qb (e:A->
       bool),subfield_generated qb (maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
       I)))
        (N:X group#(K->X->X)) (\g x. x)`
    ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:K ring`; `galois_group(subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)))
        I`; `N:X group#(K->X->X)`;
                     `\g:A->A x:X. x`;
                       `group_carrier(galois_group(subfield_generated qb (e:A->
                       bool),subfield_generated qb (maximal_unramified_outside
                       (subfield_generated (qb:A ring) {},qb) I
                       (SI:(A->bool)->bool))) I)`] GROUP_COINDUCED) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_GROUP_COINDUCED THEN EXISTS_TAC `r:K ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_element_order (galois_group(subfield_generated (qb:A ring) {},qb) I) ccj = 2 /\
    FINITE(group_carrier(subgroup_generated (galois_group(subfield_generated
      (qb:A ring) {},qb) I) {ccj:A->A})) /\
    group_carrier(subgroup_generated (galois_group(subfield_generated (qb:A
      ring) {},qb) I) {ccj:A->A}) HAS_SIZE 2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] GROUP_ELEMENT_ORDER_EQ_2) THEN
      ASM_SIMP_TAC[GROUP_POW_2];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] FINITE_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN W
        ==> profinite_group ((Gv:num->(A->A)group) v) ((topv:num->(A->
          A)topology) v) /\
            group_homomorphism (Gv v,galois_group(subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
              bool))) I) ((iv:num->(A->A)->A->A) v) /\
            continuous_map (topv v,krull_topology(subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
              bool))) I) (iv v)`
  (LABEL_TAC "place") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "ivr" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    ASM_CASES_TAC `v = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN

      ASM_SIMP_TAC[PROFINITE_GROUP_FINITE_DISCRETE;
                   GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                   CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED o
        check (fun th -> can (term_match []
          `group_homomorphism (galois_group(subfield_generated (qb:A ring)
            {},qb) I,galois_group(subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->
            bool))) I) f`) (concl th))) THEN
      DISCH_THEN(MP_TAC o SPEC `{ccj:A->A}`) THEN
      REWRITE_TAC[group_homomorphism] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `prime v` ASSUME_TAC THENL
     [USE_THEN "Wp" (MP_TAC o C MP (ASSUME `(v:num) IN W`) o SPEC `v:num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "Gvq" (MP_TAC o C MP (CONJ (ASSUME `(v:num) IN W`)
      (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
    STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o C MP (CONJ (ASSUME `(v:num) IN W`)
      (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
    DISCH_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`qb:A ring`; `v:num`; `(V:num->A->bool) v`; `(Mv:num->A->
       bool) v`;
                     `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`]
        QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[decomposition_group] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CONTINUOUS_MAP_FROM_SUBTOPOLOGY];
    ALL_TAC]) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_PRODUCT_MODULE_FINITE = prove
 (`!r (W:I->bool) (Z:I->Y group#(K->Y->Y)).
        FINITE W /\
        (!v. v IN W ==> module r (Z v) /\ FINITE(group_carrier(FST(Z v))))
        ==> module r (product_module W Z) /\
            FINITE(group_carrier(FST(product_module W Z)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`W:I->bool`; `Z:I->Y group#(K->Y->Y)`]
      CARD_PRODUCT_MODULE) THEN
    ASM_SIMP_TAC[]]);;

let FINITE_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ FINITE(ring_carrier r) /\ module r M /\
        FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier(FST(dual_module r M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    MODULE_DIMENSION_DUAL_MODULE) THEN
  ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    CARD_MODULE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE]);;

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO = prove
 (`!r (G:K group) top (M:B group#(A->B->B)) (act:K->B->B) n.
        group_carrier G HAS_SIZE 2 /\
        top = discrete_topology(group_carrier G) /\
        discrete_group_module r G top M act /\
        field r /\ FINITE(ring_carrier r) /\ ~(ring_char r = 2) /\
        FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier(FST(group_continuous_cohomology G top M
                                       act n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
    EXISTS_TAC `r:A ring` THEN ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  MATCH_MP_TAC TRIVIAL_IMP_FINITE_GROUP THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO_ODD THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPEC `r:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (SUBST1_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[ODD_EXP] THEN DISJ1_TAC THEN DISJ1_TAC THEN
  SUBGOAL_THEN `prime(ring_char(r:A ring))` MP_TAC THENL
   [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_MESON_TAC[PRIME_ODD]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_LOCAL_EXACTNESS = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq j e (r:K
     ring) (N:X group#(K->X->X)) rt lgm invf.
        (ring_char (qb:A ring) = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated (qb:A ring) {},qb) I /\
     field (r:K ring) /\ FINITE(ring_carrier r) /\ ring_char r = p /\ ~(p = 2)
       /\
     FINITE (W:num->bool) /\ 0 IN W /\ p IN W /\ (!v. v IN W ==> v = 0 \/ prime
       v) /\
     (!P. P IN (SI:(A->bool)->bool) <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated (ring_of_integers(subfield_generated (qb:A
                ring) {})) {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0) ==> valuation_lies_over qb ((V:num->A->bool)
       q,(Mv:num->A->bool) q) q) /\
     (ccj:A->A) IN group_carrier(galois_group(subfield_generated (qb:A ring)
       {},qb) I) /\
     group_mul (galois_group(subfield_generated (qb:A ring) {},qb) I)
       ccj ccj = group_id (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated (qb:A ring) {},qb) I)) /\
     (Gv:num->(A->A)group) 0 = subgroup_generated
       (galois_group(subfield_generated (qb:A ring) {},qb) I) {ccj} /\
     (topv:num->(A->A)topology) 0 = discrete_topology(group_carrier(Gv 0)) /\
     (!q. q IN W /\ ~(q = 0)
          ==> Gv q = decomposition_group(subfield_generated (qb:A ring) {},qb) I (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology (krull_topology(subfield_generated (qb:A
                ring) {},qb) I) (group_carrier(Gv q))) /\
     (!v. (iv:num->(A->A)->A->A) v = (\f x. if x IN maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool)
       then f x else x)) /\
     (!q. q IN W /\ ~(q = 0)
          ==> algebraic_extension(padic_number_field q,(c:num->(((num->int->
            bool)#(num->int->bool)->bool)#num) ring) q) (hq q) /\
              algebraically_closed_field (c q) /\
              ring_monomorphism(qb,c q) (j q) /\
              {x | x IN ring_carrier qb /\
                   integral_element (padic_integer_ring q,c q)
                     (hq q o padic_integer_inclusion q) (j q x)} = V q) /\
     (e:A->bool) subfield_of qb /\ e SUBSET maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) I (SI:(A->bool)->bool) /\
     number_field(subfield_generated qb e) /\
     (!z. z IN ring_carrier qb /\ ring_pow qb z p = ring_1 qb ==> z IN e) /\
     module r (N:X group#(K->X->X)) /\ FINITE(group_carrier(FST N))) /\
        (        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))))
        ==> module_exactness r (group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) 2,product_module
            W (\v. group_continuous_cohomology (Gv v) (topv v) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)) (\g.
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I))(iv v g)) 2),
            dual_module r (group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (dual_module r
            (group_coinduced (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
            (hom_module_action (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) (\g. ring_mul r
            (ring_of_int r (cyclotomic_character qb p g)))) 0)) ((\x.
            RESTRICTION W (\v. group_continuous_compatible_cohomology_map (Gv
            v) (topv v) (group_coinduced (galois_group(subfield_generated qb
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)) (\g.
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I))(iv v g)) 2 (iv v)
            (\x. x) x)),(\z. RESTRICTION
            (group_carrier(FST(group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (dual_module r
            (group_coinduced (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
            (hom_module_action (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) (\g. ring_mul r
            (ring_of_int r (cyclotomic_character qb p g)))) 0))) (\d. ring_sum
            r {q | q IN W /\ ~(q = 0)} (\q. invf q
            (group_continuous_cup_product (galois_group(padic_number_field q,c
            q) (hq q)) (krull_topology(padic_number_field q,c q) (hq q))
            (ring_additive_group r,ring_mul r) (\g a. ring_mul r (ring_of_int r
            (cyclotomic_character (c q) p g)) a) (hom_module_action
            (galois_group(padic_number_field q,c q) (hq q)) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)) (\t.
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I))(iv q
            (local_galois_to_global (qb,c q) (j q) t))) (\g a. ring_mul r
            (ring_of_int r (cyclotomic_character (c q) p g)) a)) (\(m:(A->A)->
            X) (f:((A->A)->X)->K). f m) 2 0
            (group_continuous_compatible_cohomology_map
            (galois_group(padic_number_field q,c q) (hq q))
            (krull_topology(padic_number_field q,c q) (hq q)) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)) (\t.
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I))(iv q
            (local_galois_to_global (qb,c q) (j q) t))) 2
            (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
            (group_continuous_compatible_cohomology_map
            (galois_group(padic_number_field q,c q) (hq q))
            (krull_topology(padic_number_field q,c q) (hq q)) (dual_module r
            (group_coinduced (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
            (hom_module_action (galois_group(padic_number_field q,c q) (hq q))
            (group_coinduced (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)) (\t.
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I))(iv q
            (local_galois_to_global (qb,c q) (j q) t))) (\g a. ring_mul r
            (ring_of_int r (cyclotomic_character (c q) p g)) a)) 0
            (local_galois_to_global (qb,c q) (j q)) (\x. x)
            (group_continuous_compatible_cohomology_map (Gv q) (topv q)
            (dual_module r (group_coinduced (galois_group(subfield_generated qb
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
            (\g. hom_module_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (group_coinduced
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (group_carrier(galois_group(subfield_generated qb e,
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
            (group_coinduced_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)) (\g. ring_mul r
            (ring_of_int r (cyclotomic_character qb p g))) (iv q g)) 0 (iv q)
            (\x. x) d))))))) /\
            IMAGE (\z. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
                (hom_module_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (group_coinduced_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) (\g. ring_mul
                r (ring_of_int r (cyclotomic_character qb p g)))) 0))) (\d.
                ring_sum r {q | q IN W /\ ~(q = 0)} (\q. invf q
                (group_continuous_cup_product (galois_group(padic_number_field
                q,c q) (hq q)) (krull_topology(padic_number_field q,c q) (hq
                q)) (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                (ring_of_int r (cyclotomic_character (c q) p g)) a)
                (hom_module_action (galois_group(padic_number_field q,c q) (hq
                q)) (group_coinduced (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (\t. (group_coinduced_action (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I))(iv q (local_galois_to_global (qb,c q) (j q) t)))
                (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                g)) a)) (\(m:(A->A)->X) (f:((A->A)->X)->K). f m) 2 0
                (group_continuous_compatible_cohomology_map
                (galois_group(padic_number_field q,c q) (hq q))
                (krull_topology(padic_number_field q,c q) (hq q))
                (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (\t. (group_coinduced_action (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I))(iv q (local_galois_to_global (qb,c q) (j q) t)))
                2 (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
                (group_continuous_compatible_cohomology_map
                (galois_group(padic_number_field q,c q) (hq q))
                (krull_topology(padic_number_field q,c q) (hq q)) (dual_module
                r (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
                (hom_module_action (galois_group(padic_number_field q,c q) (hq
                q)) (group_coinduced (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (\t. (group_coinduced_action (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I))(iv q (local_galois_to_global (qb,c q) (j q) t)))
                (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                g)) a)) 0 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                (group_continuous_compatible_cohomology_map (Gv q) (topv q)
                (dual_module r (group_coinduced
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
                (\g. hom_module_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (group_coinduced_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) (\g. ring_mul
                r (ring_of_int r (cyclotomic_character qb p g))) (iv q g)) 0
                (iv q) (\x. x) d)))))) (group_carrier(FST(product_module W (\v.
                group_continuous_cohomology (Gv v) (topv v) (group_coinduced
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (\g. (group_coinduced_action (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I))(iv v g)) 2)))) = group_carrier(FST(dual_module r
                (group_continuous_cohomology (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x)))
                (hom_module_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_coinduced (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (group_carrier(galois_group(subfield_generated qb e,
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) N (\g x. x))
                (group_coinduced_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)) (\g. ring_mul
                r (ring_of_int r (cyclotomic_character qb p g)))) 0)))`,
  let vl_r5t w =
    let ex = fst(dest_conj w) in
    let exa = snd(strip_comb ex) in
    let r = el 0 exa and tri = el 1 exa and pr = el 2 exa in
    let h2,rest = dest_pair tri in let pv,dual = dest_pair rest in
    let res,f6 = dest_pair pr in
    let h0 = rand dual in
    let h2a = snd(strip_comb h2) and h0a = snd(strip_comb h0) in
    (r,h2,pv,dual,res,f6,h0,el 0 h2a,el 1 h2a,el 2 h2a,el 2 h0a,el 3 h0a) in
  let vl_modt r t = list_mk_icomb "module" [r; t] in
  let vl_fint t = list_mk_icomb "FINITE" [list_mk_icomb "group_carrier"
      [list_mk_icomb "FST" [t]]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let r4h = CONJUNCT1 th and grb = CONJUNCT2 th in
    MP_TAC(MATCH_MP
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_COHOMOLOGY_2_DIMENSION
             r4h) THEN
    MP_TAC(MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_SETTING r4h) THEN
    LABEL_TAC "grb" (GEN_REWRITE_RULE I [GSYM I_THM] grb) THEN
    LABEL_TAC "r4h" (GEN_REWRITE_RULE I [GSYM I_THM] r4h)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dind") (CONJUNCTS_THEN2
    (LABEL_TAC "find") (CONJUNCTS_THEN2 (LABEL_TAC "gv0") (LABEL_TAC "plc"))))
        THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r4hom") (LABEL_TAC "r4dim")) THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let unI th = GEN_REWRITE_RULE I [I_THM] th in
    let grb = unI(lab "grb") in
    let dind = lab "dind" and fin = lab "find" in
    let rec rebuild th =
      if is_conj(concl th) then CONJ (CONJUNCT1 th) (rebuild(CONJUNCT2 th))
      else CONJ th (CONJ dind fin) in
    let grbi = rebuild grb in
    let ex = fst(dest_conj w) in
    let h2 = hd(tl(snd(strip_comb ex))) in
    let h2t = fst(dest_pair h2) in
    let args = snd(strip_comb h2t) in
    let ind = el 2 args and coact = el 3 args in
    let fv = frees(concl grb) @ frees w in
    let var s = find (fun v -> fst(dest_var v) = s) fv in
    let vs = map var ["p";"qb";"W";"SI";"V";"Mv";"Gv";"topv";"iv";"c";"hq";"j";
                      "r";"rt";"lgm";"invf"] @ [ind; coact] in
    let onto = MP (ISPECL vs
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_ONTO)
                  grbi
    and resz = MP (ISPECL vs
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_RES)
                  grbi
    and pd = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA grbi
    and ld = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA
               grbi in
    LABEL_TAC "onto" onto THEN LABEL_TAC "resz" resz THEN
    LABEL_TAC "pd" pd THEN LABEL_TAC "ld" ld) THEN
  USE_THEN "r4h" (fun th -> MAP_EVERY ASSUME_TAC
    (CONJUNCTS(GEN_REWRITE_RULE I [I_THM] th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "ivr" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check (fun th -> is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in
       is_eq b && is_comb(lhs b) &&
       (try fst(dest_var(rator(lhs b))) = "iv" with Failure _ -> false)))) THEN
  USE_THEN "pd" (fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC (el 0 cs) THEN ASSUME_TAC (el 2 cs) THEN
    LABEL_TAC "pdloc" (el 3 cs)) THEN
  SUBGOAL_THEN `module (r:K ring) (N:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    SUBGOAL_THEN (vl_modt r ind) ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        list_mk_icomb "discrete_group_module"
          [r; gs; ts; ind; el 3 (snd(strip_comb h2))])) THEN
      SIMP_TAC[discrete_group_module; group_module];
      ALL_TAC]) THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    SUBGOAL_THEN (vl_fint dind) ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_DUAL_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    SUBGOAL_THEN (vl_modt r h2) ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    SUBGOAL_THEN (mk_conj(vl_modt r h0, vl_fint h0)) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
        EXISTS_TAC r THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
          list_mk_icomb "discrete_group_module" [r; gs; ts; dind; acts])) THEN
        SIMP_TAC[discrete_group_module]];
      ALL_TAC]) THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    SUBGOAL_THEN (mk_conj(vl_modt r dual, vl_fint dual)) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_DUAL_MODULE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_DUAL_MODULE THEN ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    SUBGOAL_THEN (mk_conj(vl_modt r pv, vl_fint pv)) STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE_FINITE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "plc" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
        SPEC `v:num`) THEN
      W(fun (asl',w') ->
        let hv = rand(fst(dest_conj w')) in
        let hva = snd(strip_comb hv) in
        let disc = list_mk_icomb "discrete_group_module"
                     [r; el 0 hva; el 1 hva; el 2 hva; el 3 hva] in
        SUBGOAL_THEN disc ASSUME_TAC THENL
         [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
          MAP_EVERY EXISTS_TAC [gs; ts] THEN REWRITE_TAC[ETA_AX] THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [profinite_group] o
            check (fun th -> concl th =
              list_mk_icomb "profinite_group" [el 0 hva; el 1 hva]));
          ALL_TAC]) THEN
      MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        DISCH_TAC] THEN
      ASM_CASES_TAC `v = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO THEN
        EXISTS_TAC r THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ld" (fun th ->
        let th' = MP (SPEC `v:num` th)
                    (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`)) in
        let ia = snd(strip_comb(concl th')) in
        let mn = el 1 ia and f = el 2 ia in
        let m,n = dest_pair mn in
        MP_TAC(ISPECL [r; m; n; f] MODULE_ISOMORPHISM_FINITE_DIMENSION) THEN
        REWRITE_TAC[th'] THEN
        USE_THEN "pdloc" (MP_TAC o C MP (CONJ (ASSUME `(v:num) IN W`)
          (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
        STRIP_TAC THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN (vl_modt r (rand n)) ASSUME_TAC THENL
           [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC MODULE_DUAL_MODULE THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC FINITE_DUAL_MODULE THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
            EXISTS_TAC r THEN ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM(MP_TAC o check (fun th -> let c = concl th in
              name_of(fst(strip_comb c)) = "discrete_group_module" &&
              (let a = snd(strip_comb c) in
               el 3 a = dind && not(el 1 a = gs)))) THEN
            SIMP_TAC[discrete_group_module]];
          SIMP_TAC[]]);
      ALL_TAC]) THEN
  W(fun (asl,w) -> let (r,h2,pv,dual,res,f6,h0,gs,ts,ind,dind,acts) = vl_r5t w
      in
    MP_TAC(ISPECL [r; h2; pv; dual; res; f6]
      MODULE_EXACTNESS_FROM_DIMENSION_FINITE)) THEN
  USE_THEN "onto" (CONJUNCTS_THEN ASSUME_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[group_image] THEN
    W(fun (asl,w) ->
      let dm = rand(rand(rand w)) in
      MP_TAC(ISPECL [rand(rator dm); rand dm] MODULE_DIMENSION_DUAL_MODULE))
          THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "r4dim" ACCEPT_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULE_FUNCTIONAL_FACTOR_THROUGH = prove
 (`!r (X:B group#(K->B->B)) (Y:D group#(K->D->D)) h lam.
        field r /\ module r X /\ module r Y /\ finitely_generated_module r Y /\
        module_homomorphism r (X,Y) h /\
        lam IN group_carrier(FST(dual_module r X)) /\
        (!x. x IN group_carrier(FST X) /\ h x = group_id(FST Y)
             ==> lam x = ring_0 r)
        ==> ?mu. mu IN group_carrier(FST(dual_module r Y)) /\
                 !x. x IN group_carrier(FST X) ==> mu(h x) = lam x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [MATCH_MP IN_DUAL_MODULE (ASSUME `module r (X:B group#(K->B->B))`)]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(X:B group#(K->B->B)))
         ==> (h:B->D) x IN group_carrier(FST(Y:D group#(K->D->D)))) /\
    (!x y. x IN group_carrier(FST X) /\ y IN group_carrier(FST X)
           ==> h(group_mul (FST X) x y) = group_mul (FST Y) (h x) (h y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST X)
           ==> h(SND X a x) = SND Y a (h x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r
      (X:B group#(K->B->B),Y:D group#(K->D->D)) (h:B->D)` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x'. x IN group_carrier(FST(X:B group#(K->B->B))) /\
           x' IN group_carrier(FST X) /\ (h:B->D) x = h x'
           ==> (lam:B->K) x = lam x'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (FST(X:B group#(K->B->B)),FST(Y:D group#(K->D->D)))
        (h:B->D) /\
      group_homomorphism (FST X,ring_additive_group r) (lam:B->K)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
        EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                        RING_ADDITIVE_GROUP] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `group_mul (FST(X:B group#(K->B->B))) x (group_inv (FST X) x')` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `ring_0 (r:K ring)`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV; RING_ADDITIVE_GROUP;
      MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
        `group_homomorphism (FST(X:B group#(K->B->B)),FST(Y:D group#(K->D->D)))
           (h:B->D)`);
      REWRITE_RULE[RING_ADDITIVE_GROUP] (MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
        `group_homomorphism (FST(X:B group#(K->B->B)),ring_additive_group r)
           (lam:B->K)`))] THEN
    ASM_SIMP_TAC[GSYM ring_sub; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(X:B group#(K->B->B)))
        ==> (lam:B->K) (@x'. x' IN group_carrier(FST X) /\
                             (h:B->D) x' = h x) = lam x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@x'. x' IN group_carrier(FST(X:B group#(K->B->B))) /\
            (h:B->D) x' = h x) IN group_carrier(FST X) /\
      h (@x'. x' IN group_carrier(FST X) /\ h x' = h x) = h x`
    MP_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV SELECT_CONV) THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (Y:D group#(K->D->D))
      (IMAGE (h:B->D) (group_carrier(FST(X:B group#(K->B->B)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBMODULE_GEN] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`FST(X:B group#(K->B->B))`;
                     `FST(Y:D group#(K->D->D))`; `h:B->D`]
        SUBGROUP_GROUP_IMAGE) THEN
      REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `SND(X:B group#(K->B->B)) a x` THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (X:B group#(K->B->B))`)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `Y:D group#(K->D->D)`;
                 `IMAGE (h:B->D) (group_carrier(FST(X:B group#(K->B->B))))`;
                 `\y:D. (lam:B->K)
                     (@x. x IN group_carrier(FST(X:B group#(K->B->B))) /\
                          (h:B->D) x = y)`]
    MODULE_HOMOMORPHISM_EXTEND_FROM_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [SUBMODULE_GEN] o
      check (fun th -> name_of(fst(strip_comb(concl th))) = "submodule")) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                 FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; FST; SND; ring_module;
                 RING_ADDITIVE_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (FST(Y:D group#(K->D->D))) ((h:B->D) x) (h y) =
        h (group_mul (FST(X:B group#(K->B->B))) x y) /\
        group_mul (FST X) x y IN group_carrier(FST X)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `group_mul (FST(X:B group#(K->B->B))) x y IN
                 group_carrier(FST X)`)]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term is_select) (concl th))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `SND(Y:D group#(K->D->D)) a ((h:B->D) x) =
        h (SND(X:B group#(K->B->B)) a x) /\
        SND X a x IN group_carrier(FST X)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_GEN
          (ASSUME `module r (X:B group#(K->B->B))`)];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `SND(X:B group#(K->B->B)) a x IN group_carrier(FST X)`)]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term is_select) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:D->K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (group_carrier(FST(Y:D group#(K->D->D)))) (m:D->K)`
      THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; FUN_IN_IMAGE]]);;

let MODULE_DUALITY_TRANSPOSE_SURJECTIVE = prove
 (`!r (Z1:B group#(K->B->B)) (Z2:C group#(K->C->C)) (Y1:D group#(K->D->D))
    (Y2:E group#(K->E->E)) D1 D2 f g.
        field r /\ module r Z1 /\ module r Z2 /\ module r Y1 /\ module r Y2 /\
        finitely_generated_module r Y1 /\
        module_isomorphism r (Z1,dual_module r Y1) D1 /\
        module_isomorphism r (Z2,dual_module r Y2) D2 /\
        module_homomorphism r (Z1,Z2) f /\ module_homomorphism r (Y2,Y1) g /\
        (!y. y IN group_carrier(FST Y2) /\ g y = group_id(FST Y1)
             ==> y = group_id(FST Y2)) /\
        (!a y. a IN group_carrier(FST Z1) /\ y IN group_carrier(FST Y2)
               ==> D2 (f a) y = D1 a (g y))
        ==> IMAGE f (group_carrier(FST Z1)) = group_carrier(FST Z2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check
      (fun th -> rand(concl th) = `f:B->C`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier(FST(Z1:B group#(K->B->B)))
         ==> (D1:B->D->K) a IN group_carrier(FST(dual_module r
               (Y1:D group#(K->D->D))))) /\
    (!z. z IN group_carrier(FST(Z2:C group#(K->C->C)))
         ==> (D2:C->E->K) z IN group_carrier(FST(dual_module r
               (Y2:E group#(K->E->E))))) /\
    (!z z'. z IN group_carrier(FST Z2) /\ z' IN group_carrier(FST Z2) /\
            D2 z = D2 z' ==> z = z') /\
    IMAGE D1 (group_carrier(FST Z1)) = group_carrier(FST(dual_module r Y1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check
        (fun th -> rand(concl th) = `D1:B->D->K`)) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check
        (fun th -> rand(concl th) = `D2:C->E->K`)) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `D2:C->E->K`)) THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN MESON_TAC[];
      FIRST_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `D1:B->D->K`)) THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `Y2:E group#(K->E->E)`; `Y1:D group#(K->D->D)`;
                 `g:E->D`; `(D2:C->E->K) z`]
    MODULE_FUNCTIONAL_FACTOR_THROUGH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `y:E` THEN STRIP_TAC THEN
    SUBGOAL_THEN `y = group_id(FST(Y2:E group#(K->E->E)))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism r (Y2:E group#(K->E->E),ring_module r)
        ((D2:C->E->K) z)`
    MP_TAC THENL
     [MP_TAC(MP (SPEC `z:C` (ASSUME
       `!z. z IN group_carrier(FST(Z2:C group#(K->C->C)))
            ==> (D2:C->E->K) z IN group_carrier(FST(dual_module r
                  (Y2:E group#(K->E->E))))`))
       (ASSUME `(z:C) IN group_carrier(FST(Z2:C group#(K->C->C)))`)) THEN
      SIMP_TAC[MATCH_MP DUAL_MODULE
        (ASSUME `module r (Y2:E group#(K->E->E))`); IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:D->K` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `IMAGE (D1:B->D->K) (group_carrier(FST(Z1:B group#(K->B->B)))) =
    group_carrier(FST(dual_module r (Y1:D group#(K->D->D))))` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `mu:D->K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    ASSUME_TAC)) THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME
    `module_homomorphism r (Z1:B group#(K->B->B),Z2:C group#(K->C->C))
       (f:B->C)`)] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(Y2:E group#(K->E->E)))` THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(dual_module r (Y2:E group#(K->E->E))))
        ==> w IN EXTENSIONAL (group_carrier(FST Y2))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME
    `module_homomorphism r (Z1:B group#(K->B->B),Z2:C group#(K->C->C))
       (f:B->C)`)] THEN
  X_GEN_TAC `y:E` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_EXACTNESS_DIAGRAM_CHASE = prove
 (`!r (HI:A group#(K->A->A)) (PI:B group#(K->B->B)) (QI:C group#(K->C->C))
    (HM:D group#(K->D->D)) (PM:E group#(K->E->E)) (QM:F group#(K->F->F))
    (PK:G group#(K->G->G)) (QK:H group#(K->H->H))
    resI fI resM fM fK trH trP iP trD iD.
        field r /\
        module r HI /\ module r PI /\ module r QI /\ module r HM /\
        module r PM /\ module r QM /\ module r PK /\ module r QK /\
        finitely_generated_module r QK /\
        module_homomorphism r (HI,PI) resI /\
        module_homomorphism r (PI,dual_module r QI) fI /\
        module_homomorphism r (HM,PM) resM /\
        module_homomorphism r (PM,dual_module r QM) fM /\
        module_homomorphism r (PK,dual_module r QK) fK /\
        module_homomorphism r (HI,HM) trH /\
        module_homomorphism r (PI,PM) trP /\
        module_homomorphism r (PK,PI) iP /\
        module_homomorphism r (QM,QI) trD /\
        module_homomorphism r (QI,QK) iD /\
        group_image (FST HI,FST PI) resI =
        group_kernel (FST PI,FST(dual_module r QI)) fI /\
        IMAGE fK (group_carrier(FST PK)) =
        group_carrier(FST(dual_module r QK)) /\
        IMAGE trP (group_carrier(FST PI)) = group_carrier(FST PM) /\
        (!y. y IN group_carrier(FST HI) ==> trP(resI y) = resM(trH y)) /\
        (!z d. z IN group_carrier(FST PI) /\ d IN group_carrier(FST QM)
               ==> fM (trP z) d = fI z (trD d)) /\
        (!w e. w IN group_carrier(FST PK) /\ e IN group_carrier(FST QI)
               ==> fI (iP w) e = fK w (iD e)) /\
        (!w. w IN group_carrier(FST PK) ==> trP(iP w) = group_id(FST PM)) /\
        (!e. e IN group_carrier(FST QI) /\ iD e = group_id(FST QK)
             ==> ?d. d IN group_carrier(FST QM) /\ trD d = e)
        ==> !z. z IN group_carrier(FST PM) /\
                fM z = group_id(FST(dual_module r QM))
                ==> ?y. y IN group_carrier(FST HM) /\ resM y = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:E` THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th -> rand(concl th) = t)))
   [`resI:A->B`; `fI:B->C->K`; `resM:D->E`; `fM:E->F->K`; `fK:G->H->K`;
    `trH:A->D`; `trP:B->E`; `iP:G->B`; `trD:F->C`; `iD:C->H`] THEN
  UNDISCH_TAC `IMAGE (trP:B->E) (group_carrier(FST(PI:B group#(K->B->B)))) =
               group_carrier(FST(PM:E group#(K->E->E)))` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `z:E`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z':B` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:K ring`; `QI:C group#(K->C->C)`; `QK:H group#(K->H->H)`;
                 `iD:C->H`; `(fI:B->C->K) z'`]
                     MODULE_FUNCTIONAL_FACTOR_THROUGH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `e:C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:C` o check (fun th -> is_forall(concl th) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:F` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPECL [`z':B`; `d:F`] th)
      (CONJ (ASSUME `(z':B) IN group_carrier(FST(PI:B group#(K->B->B)))`)
            (ASSUME `(d:F) IN group_carrier(FST(QM:F group#(K->F->F)))`)))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fM:E->F->K`)) (concl th) &&
        can (find_term ((=) `trD:F->C`)) (concl th))) THEN
    ASM_SIMP_TAC[DUAL_MODULE_APPLY];
    DISCH_THEN(X_CHOOSE_THEN `mu:H->K` STRIP_ASSUME_TAC)] THEN
  UNDISCH_TAC `IMAGE (fK:G->H->K) (group_carrier(FST(PK:G group#(K->G->G)))) =
               group_carrier(FST(dual_module r (QK:H group#(K->H->H))))` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `mu:H->K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:G` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `(fI:B->C->K) ((iP:G->B) w) = fI z'` ASSUME_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(QI:C group#(K->C->C)))` THEN
    SUBGOAL_THEN
     `!u. u IN group_carrier(FST(dual_module r (QI:C group#(K->C->C))))
          ==> u IN EXTENSIONAL (group_carrier(FST QI))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z'' = group_mul (FST(PI:B group#(K->B->B))) z'
                      (group_inv (FST PI) ((iP:G->B) w))` THEN
  SUBGOAL_THEN
   `(z'':B) IN group_carrier(FST(PI:B group#(K->B->B))) /\
    (fI:B->C->K) z'' = group_id(FST(dual_module r (QI:C group#(K->C->C)))) /\
    (trP:B->E) z'' = z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z''" THEN
    SUBGOAL_THEN
     `group_homomorphism (FST(PI:B group#(K->B->B)),
                          FST(dual_module r (QI:C group#(K->C->C)))) (fI:B->C->
                              K) /\
      group_homomorphism (FST PI,FST(PM:E group#(K->E->E))) (trP:B->E)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
         THEN
      EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism (FST(PI:B group#(K->B->B)),
                            FST(dual_module r (QI:C group#(K->C->C))))
          (fI:B->C->K)`);
      MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism (FST(PI:B group#(K->B->B)),
                            FST(dual_module r (QI:C group#(K->C->C))))
          (fI:B->C->K)`);
      MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism (FST(PI:B group#(K->B->B)),FST(PM:E group#(K->E->E)))
          (trP:B->E)`);
      MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism (FST(PI:B group#(K->B->B)),FST(PM:E group#(K->E->E)))
          (trP:B->E)`)] THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_INV_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_image (FST(HI:A group#(K->A->A)),FST(PI:B group#(K->B->B)))
      (resI:A->B) =
    group_kernel (FST PI,FST(dual_module r (QI:C group#(K->C->C)))) fI` THEN
  REWRITE_TAC[EXTENSION; group_image; group_kernel; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z'':B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y'':A` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  EXISTS_TAC `(trH:A->D) y''` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPEC `y'':A` th)
    (ASSUME `(y'':A) IN group_carrier(FST(HI:A group#(K->A->A)))`))]) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `resM:D->E`)) (concl th) &&
      can (find_term ((=) `trH:A->D`)) (concl th))) THEN
  ASM_SMT_TAC[]);;

let GROUP_CONTINUOUS_CUP_PRODUCT_DUAL_EVAL_NATURAL = prove
 (`!r G (top:H topology) (M1:B group#(K->B->B)) (act1:H->B->B)
    (M2:C group#(K->C->C)) (act2:H->C->C) (rho:H->K->K) f p q x y.
        profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top (ring_additive_group r,ring_mul r) rho /\
        discrete_group_module r G top (dual_module r M1)
          (hom_module_action G M1 act1 rho) /\
        discrete_group_module r G top (dual_module r M2)
          (hom_module_action G M2 act2 rho) /\
        group_module_homomorphism r G (M1,M2) (act1,act2) f /\
        x IN group_carrier(FST(group_continuous_cohomology G top M1 act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top
               (dual_module r M2) (hom_module_action G M2 act2 rho) q))
        ==> group_continuous_cup_product G top (ring_additive_group r,ring_mul
            r)
              rho (hom_module_action G M2 act2 rho) (\(m:C) (u:C->K). u m) p q
              (group_continuous_cohomology_map G top M2 act2 p f x) y =
            group_continuous_cup_product G top (ring_additive_group r,ring_mul
                r)
              rho (hom_module_action G M1 act1 rho) (\(m:B) (u:B->K). u m) p q
              x
              (group_continuous_cohomology_map G top (dual_module r M1)
                 (hom_module_action G M1 act1 rho) q (dual_module_map M1 f)
                 y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (M1:B group#(K->B->B)) (act1:H->B->B) /\
    group_module r G (M2:C group#(K->C->C)) (act2:H->C->C) /\
    group_module r G (ring_module r) (rho:H->K->K) /\
    group_module r G (dual_module r M1) (hom_module_action G M1 act1 rho) /\
    group_module r G (dual_module r M2) (hom_module_action G M2 act2 rho)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_module] THEN
    ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (M1:B group#(K->B->B)) /\ module r (M2:C group#(K->C->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_pairing r G
      (M1:B group#(K->B->B),dual_module r (M2:C group#(K->C->C)),
       (ring_additive_group r,ring_mul r))
      (act1:H->B->B,hom_module_action G M2 (act2:H->C->C) (rho:H->K->K),rho)
      (\m u. u((f:B->C) m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:K ring`; `G:H group`; `M2:C group#(K->C->C)`;
                   `act2:H->C->C`; `rho:H->K->K`]
      GROUP_MODULE_PAIRING_DUAL_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_module_pairing; ring_module] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_module_homomorphism r G
      (M1:B group#(K->B->B),M2:C group#(K->C->C))
      (act1:H->B->B,act2:H->C->C) (f:B->C)` THEN
    REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:C->K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(\m. (u:C->K) ((f:B->C) m)) = u o f` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M2:C group#(K->C->C)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:K ring`; `M2:C group#(K->C->C)`; `u:C->K`]
        IN_DUAL_MODULE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ring_module];
      X_GEN_TAC `m:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[ring_module] MODULE_HOMOMORPHISM_DUAL_EVAL) THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME
        `module_homomorphism r (M1:B group#(K->B->B),M2:C group#(K->C->C))
           (f:B->C)`)];
      MAP_EVERY X_GEN_TAC [`g:H`; `m:B`; `u:C->K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:H`; `(f:B->C) m`; `u:C->K`] o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 3)) THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME
        `module_homomorphism r (M1:B group#(K->B->B),M2:C group#(K->C->C))
           (f:B->C)`)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `G:H group`; `M2:C group#(K->C->C)`;
                 `act2:H->C->C`; `rho:H->K->K`] GROUP_MODULE_PAIRING_DUAL_EVAL)
                     THEN
  MP_TAC(ISPECL [`r:K ring`; `G:H group`; `M1:B group#(K->B->B)`;
                 `act1:H->B->B`; `rho:H->K->K`] GROUP_MODULE_PAIRING_DUAL_EVAL)
                     THEN
  ASM_REWRITE_TAC[ring_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `G:H group`; `M1:B group#(K->B->B)`;
                 `M2:C group#(K->C->C)`; `act1:H->B->B`; `act2:H->C->C`;
                 `rho:H->K->K`; `f:B->C`]
                     GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:K ring`; `G:H group`; `top:H topology`; `M1:B group#(K->B->B)`;
    `dual_module r (M2:C group#(K->C->C))`;
    `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
    `M2:C group#(K->C->C)`; `dual_module r (M2:C group#(K->C->C))`;
    `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
    `act1:H->B->B`; `hom_module_action (G:H group) (M2:C group#(K->C->C)) act2
        (rho:H->K->K)`;
    `rho:H->K->K`; `act2:H->C->C`;
    `hom_module_action (G:H group) (M2:C group#(K->C->C)) act2 (rho:H->K->K)`;
        `rho:H->K->K`;
    `\(m:B) (u:C->K). u((f:B->C) m)`; `\(m:C) (u:C->K). u m`;
    `f:B->C`; `\u:C->K. u`; `\a:K. a`; `p:num`; `q:num`;
    `x:((num->H)->B)->bool`; `y:((num->H)->C->K)->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:K ring`; `G:H group`; `top:H topology`; `M1:B group#(K->B->B)`;
    `dual_module r (M2:C group#(K->C->C))`;
    `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
    `M1:B group#(K->B->B)`; `dual_module r (M1:B group#(K->B->B))`;
    `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
    `act1:H->B->B`; `hom_module_action (G:H group) (M2:C group#(K->C->C)) act2
        (rho:H->K->K)`;
    `rho:H->K->K`; `act1:H->B->B`;
    `hom_module_action (G:H group) (M1:B group#(K->B->B)) act1 (rho:H->K->K)`;
        `rho:H->K->K`;
    `\(m:B) (u:C->K). u((f:B->C) m)`; `\(m:B) (u:B->K). u m`;
    `\m:B. m`; `dual_module_map (M1:B group#(K->B->B)) (f:B->C)`; `\a:K. a`;
    `p:num`; `q:num`;
    `x:((num->H)->B)->bool`; `y:((num->H)->C->K)->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP_CUP_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    SIMP_TAC[dual_module_map; RESTRICTION];
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top (dual_module r (M2:C group#(K->C->C)))
      (hom_module_action (G:H group) M2 (act2:H->C->C) (rho:H->K->K)) q
      (\u:C->K. u) y = y /\
    group_continuous_cohomology_map G (top:H topology) (M1:B group#(K->B->B))
      (act1:H->B->B) p (\m:B. m) x = x`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    CONJ_TAC THEN MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID
        THEN
    EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> t = `f:B->C`)) (rand(concl th)) &&
    not(can (find_term (fun t -> t = `dual_module_map:(B group#(K->B->B))->(B->
        C)->(C->K)->B->K`)) (rand(concl th))))) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_GALOIS_DATA = prove
 (`!(qb:A ring) SI p q (V:A->bool) (Mv:A->bool) (Gq:(A->A)group)
    (topq:(A->A)topology) (iv:(A->A)->A->A) (c:C ring) hq (j:A->C)
    (r:K ring) rt (M:X group#(K->X->X)) act.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\
        ideal_generated (ring_of_integers(subfield_generated qb {}))
          {ring_of_num qb p} IN SI /\
        prime q /\ valuation_lies_over qb (V,Mv) q /\
        Gq = decomposition_group(subfield_generated qb {},qb) I
               (Mv INTER ring_carrier(ring_of_integers qb)) /\
        topq = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gq) /\
        iv = (\f x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I SI
                    then f x else x) /\
        algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\ ring_monomorphism(qb,c) j /\
        {x | x IN ring_carrier qb /\
             integral_element (padic_integer_ring q,c)
               (hq o padic_integer_inclusion q) (j x)} = V /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M act /\
        FINITE(group_carrier(FST M)) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (dual_module r M)
          (hom_module_action
             (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                  (subfield_generated qb {},qb) I SI)) I) M act
             (\g. ring_mul r (ring_of_int r (cyclotomic_character qb p g))))
        ==> profinite_group (galois_group(padic_number_field q,c) hq)
            (krull_topology(padic_number_field q,c) hq) /\
            profinite_group Gq topq /\
            group_homomorphism (Gq,galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) iv /\
            continuous_map (topq,krull_topology(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) iv /\
            group_homomorphism (galois_group(padic_number_field q,c) hq,Gq)
                (local_galois_to_global (qb,c) j) /\
            continuous_map (krull_topology(padic_number_field q,c) hq,topq)
                (local_galois_to_global (qb,c) j) /\
            discrete_group_module r (galois_group(padic_number_field q,c) hq)
                (krull_topology(padic_number_field q,c) hq) M (\t.
                act(iv(local_galois_to_global (qb,c) j t))) /\
            discrete_group_module r (galois_group(padic_number_field q,c) hq)
                (krull_topology(padic_number_field q,c) hq) (dual_module r M)
                (hom_module_action (galois_group(padic_number_field q,c) hq) M
                (\t. act(iv(local_galois_to_global (qb,c) j t))) (\g a.
                ring_mul r (ring_of_int r (cyclotomic_character c p g)) a)) /\
            discrete_group_module r (galois_group(padic_number_field q,c) hq)
                (krull_topology(padic_number_field q,c) hq)
                (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                (ring_of_int r (cyclotomic_character c p g)) a) /\
            discrete_group_module r Gq topq M (\g. act(iv g)) /\
            discrete_group_module r Gq topq (dual_module r M) (\g.
                hom_module_action (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                g)) /\
            (!t f. t IN group_carrier(galois_group(padic_number_field q,c) hq)
                   ==> hom_module_action (galois_group(subfield_generated qb
                       {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated qb
                       {},qb) I SI)) I) M act (\g. ring_mul r
                       (ring_of_int r (cyclotomic_character qb p g)))
                       (iv(local_galois_to_global (qb,c) j t)) f =
                       hom_module_action (galois_group(padic_number_field q,c)
                       hq) M (\t. act(iv(local_galois_to_global (qb,c) j t)))
                       (\g a. ring_mul r (ring_of_int r (cyclotomic_character c
                       p g)) a) t f)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Q0 = subfield_generated (qb:A ring) {}` THEN
  ABBREV_TAC `MUO = maximal_unramified_outside (Q0,qb) (I:A->A) SI` THEN
  ABBREV_TAC `GS = galois_group(Q0,subfield_generated qb MUO) (I:A->A)` THEN
  ABBREV_TAC `TS = krull_topology(Q0,subfield_generated qb MUO) (I:A->A)` THEN
  ABBREV_TAC `Gal = galois_group(padic_number_field q,c:C ring) hq` THEN
  ABBREV_TAC `kr = krull_topology(padic_number_field q,c:C ring) hq` THEN
  ABBREV_TAC `L = local_galois_to_global (qb,c) (j:A->C)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `Gq:(A->A)group`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `topq:(A->A)topology`)) THEN
  SUBGOAL_THEN `~(p = 0) /\ field(qb:A ring) /\ field(c:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier qb /\ ring_pow qb z p = ring_1 qb
        ==> (z:A) IN MUO`
  (LABEL_TAC "mu") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `z:A`; `1`]
      ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_REWRITE_TAC[EXP_1; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier Gal
        ==> cyclotomic_character (qb:A ring) p
              ((\g y. if y IN MUO then (L:(C->C)->A->A) g y else y) g) =
            cyclotomic_character (c:C ring) p g`
  (LABEL_TAC "cycq") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`;
                   `(L:(C->C)->A->A) g`]
      CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "L" THEN
    MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL_CYCLOTOMIC_CHARACTER THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:C->C) IN group_carrier Gal` THEN EXPAND_TAC "Gal" THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated qb V) (Mv:A->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_lies_over (qb:A ring) (V,Mv) q` THEN
    SIMP_TAC[valuation_lies_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism(Gal,Gq) (L:(C->C)->A->A) /\
    homeomorphic_map(kr,topq) L`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `c:C ring`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `qb:A ring`; `j:A->C`; `Mv:A->bool`]
      LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace kr = group_carrier(Gal:(C->C)group) /\
    topspace TS = group_carrier(GS:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `profinite_group (Gal:(C->C)group) kr`));
      FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `profinite_group (GS:(A->A)group) TS`))] THEN
    SIMP_TAC[profinite_group; topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN `profinite_group (Gq:(A->A)group) (topq:(A->A)topology)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS] o
      check (fun th -> can (term_match []
        `homeomorphic_map (a,b) (f:A->B)`) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_TAC `l':(A->A)->C->C`) THEN
    MATCH_MP_TAC(INST_TYPE [`:C->C`,`:B`]
      PROFINITE_GROUP_HOMEOMORPHIC_ISOMORPHISM) THEN
    MAP_EVERY EXISTS_TAC
     [`Gal:(C->C)group`; `kr:(C->C)topology`; `l':(A->A)->C->C`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "topq" THEN EXPAND_TAC "Gq" THEN
      REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY;
                  TOPSPACE_SUBTOPOLOGY] THEN
      REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET;
                  SET_RULE `(s:(A->A)->bool) INTER t = t <=> t SUBSET s`];
      MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `L:(C->C)->A->A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [homeomorphic_maps] o check (fun th ->
          can (term_match [] `homeomorphic_maps (a,b) (f:A->B,g)`)
              (concl th))) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_SYM] o
        check (fun th -> can (term_match []
          `homeomorphic_maps (a,b) (f:A->B,g)`) (concl th))) THEN
      SMT_TAC[HOMEOMORPHIC_MAPS_MAP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(Gq,GS) (\f (x:A). if x IN MUO then f x else x) /\
    continuous_map(topq,TS) (\f (x:A). if x IN MUO then f x else x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `{}:A->bool`;
                   `SI:(A->bool)->bool`]
      GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0] THEN STRIP_TAC THEN
    EXPAND_TAC "topq" THEN EXPAND_TAC "Gq" THEN
    REWRITE_TAC[decomposition_group] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CONTINUOUS_MAP_FROM_SUBTOPOLOGY];
    ALL_TAC] THEN
  REMOVE_THEN "cycq" (LABEL_TAC "cycq" o BETA_RULE) THEN
  SUBGOAL_THEN
   `topological_group (Gal:(C->C)group) kr /\
    topological_group (GS:(A->A)group) TS /\
    topological_group (Gq:(A->A)group) topq`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `profinite_group (Gal:(C->C)group) kr`));
      FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `profinite_group (GS:(A->A)group) TS`));
      FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `profinite_group (Gq:(A->A)group) topq`))] THEN
    SIMP_TAC[profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier Gal
        ==> (\y. if y IN MUO then (L:(C->C)->A->A) g y else y) IN
            group_carrier GS`
  (LABEL_TAC "phic") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> can (term_match [`Gal:(C->C)group`; `GS:(A->A)group`]
        `group_homomorphism (Gal:(C->C)group,GS:(A->A)group) f`)
        (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `g:C->C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `GS:(A->A)group`; `TS:(A->A)topology`;
                 `Gq:(A->A)group`; `topq:(A->A)topology`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
                 `\f (x:A). if x IN MUO then f x else x`]
    DISCRETE_GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`r:K ring`; `GS:(A->A)group`; `TS:(A->A)topology`;
                 `Gq:(A->A)group`; `topq:(A->A)topology`;
                 `dual_module (r:K ring) (M:X group#(K->X->X))`;
                 `hom_module_action (GS:(A->A)group) (M:X group#(K->X->X))
                    act (\g. ring_mul (r:K ring)
                           (ring_of_int r
                              (cyclotomic_character (qb:A ring) p g)))`;
                 `\f (x:A). if x IN MUO then f x else x`]
    DISCRETE_GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`r:K ring`; `GS:(A->A)group`; `TS:(A->A)topology`;
                 `Gal:(C->C)group`; `kr:(C->C)topology`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
                 `\g y. if y IN MUO then (L:(C->C)->A->A) g y else y`]
    DISCRETE_GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  SUBGOAL_THEN
   `(j:A->C) rt IN ring_carrier c /\ ring_order (c:C ring) (j rt) = p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_ORDER_MONOMORPHIC_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (Gal:(C->C)group) kr
      (ring_additive_group (r:K ring),ring_mul r)
      (\g a. ring_mul (r:K ring)
         (ring_of_int r (cyclotomic_character (c:C ring) p g)) (a:K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
      `padic_number_field q`; `c:C ring`; `(j:A->C) rt`; `p:num`;
      `r:K ring`;
      `(ring_additive_group (r:K ring),ring_mul r):K group#(K->K->K)`]
     DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; REWRITE_RULE[ring_module]
                 MODULE_RING_MODULE; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `number_field (Q0:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "Q0" THEN ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(MUO:A->bool) subfield_of qb` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `SI:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rt:A) IN MUO` ASSUME_TAC THENL
   [USE_THEN "mu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_order (qb:A ring) rt = p`)) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rt:A) IN ring_carrier(subfield_generated qb MUO) /\
    ring_order (subfield_generated qb MUO) rt = p /\
    field (subfield_generated (qb:A ring) MUO)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_ORDER_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cyclotomic_character (subfield_generated qb MUO) p =
    cyclotomic_character (qb:A ring) p`
  (LABEL_TAC "cycS") THENL
   [REWRITE_TAC[FUN_EQ_THM; cyclotomic_character; RING_POW_SUBFIELD_GENERATED;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    X_GEN_TAC `g:A->A` THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:int` THEN AP_TERM_TAC THEN EQ_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qb:A ring`; `MUO:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (GS:(A->A)group) TS
      (ring_additive_group (r:K ring),ring_mul r)
      (\g. ring_mul (r:K ring)
         (ring_of_int r (cyclotomic_character (qb:A ring) p g)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\g. ring_mul (r:K ring)
         (ring_of_int r (cyclotomic_character (qb:A ring) p g))) =
      (\g a. ring_mul (r:K ring)
         (ring_of_int r (cyclotomic_character
            (subfield_generated qb MUO) p g)) (a:K))`
    SUBST1_TAC THENL
     [USE_THEN "cycS" (fun th -> REWRITE_TAC[th; FUN_EQ_THM]); ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `subfield_generated (qb:A ring) MUO`;
      `rt:A`; `p:num`; `r:K ring`;
      `(ring_additive_group r,ring_mul r):K group#(K->K->K)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; REWRITE_RULE[ring_module]
                 MODULE_RING_MODULE; SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `r:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `group_homomorphism(Gal,unit_group r)
      (\g. ring_of_int (r:K ring) (cyclotomic_character (c:C ring) p g)) /\
    open_in kr
      {g | g IN group_carrier Gal /\
           ring_of_int (r:K ring) (cyclotomic_character (c:C ring) p g) =
           ring_1 r}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC
       `(\g. ring_of_int (r:K ring) (cyclotomic_character (qb:A ring) p g)) o
        (\g y. if y IN MUO then (L:(C->C)->A->A) g y else y)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `GS:(A->A)group` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        USE_THEN "cycq" (fun th -> ASM_SIMP_TAC[th])];
      SUBGOAL_THEN
       `{g | g IN group_carrier Gal /\
             ring_of_int (r:K ring) (cyclotomic_character (c:C ring) p g) =
             ring_1 r} =
        {g | g IN topspace kr /\
             (\g y. if y IN MUO then (L:(C->C)->A->A) g y else y) g IN
             {h | h IN group_carrier GS /\
                  ring_of_int r (cyclotomic_character (qb:A ring) p h) =
                  ring_1 r}}`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:C->C` THEN
        ASM_CASES_TAC `(g:C->C) IN group_carrier Gal` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "cycq" (fun th -> ASM_SIMP_TAC[th]) THEN
        USE_THEN "phic" (fun th -> ASM_SIMP_TAC[th]);
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `TS:(A->A)topology` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (Gal:(C->C)group) kr (dual_module r M)
      (hom_module_action Gal (M:X group#(K->X->X))
         (\t. act (\x. if x IN MUO then (L:(C->C)->A->A) t x else x))
         (\g a. ring_mul (r:K ring)
            (ring_of_int r (cyclotomic_character (c:C ring) p g)) a))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\g a. ring_mul (r:K ring)
         (ring_of_int r (cyclotomic_character (c:C ring) p g)) a) =
      (\g. ring_mul r
        ((\g. ring_of_int r (cyclotomic_character (c:C ring) p g)) g))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_TWIST THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "discrete_group_module" &&
      rator(rator(concl th)) = `discrete_group_module r (Gal:(C->C)group) kr
                                  (M:X group#(K->X->X))`)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g (f:X->K).
      g IN group_carrier Gal
      ==> hom_module_action (GS:(A->A)group) (M:X group#(K->X->X)) act
            (\g. ring_mul (r:K ring)
                   (ring_of_int r (cyclotomic_character (qb:A ring) p g)))
            (\x. if x IN MUO then (L:(C->C)->A->A) g x else x) f =
          hom_module_action Gal M
            (\t. act (\x. if x IN MUO then L t x else x))
            (\g a. ring_mul r
                     (ring_of_int r (cyclotomic_character (c:C ring) p g)) a)
            g f`
  (LABEL_TAC "hmaeq") THENL
   [MAP_EVERY X_GEN_TAC [`g:C->C`; `f:X->K`] THEN DISCH_TAC THEN
    REWRITE_TAC[hom_module_action] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:C->C` o MATCH_MP GROUP_HOMOMORPHISM_INV o
      check (fun th -> can (term_match [`Gal:(C->C)group`; `GS:(A->A)group`]
        `group_homomorphism (Gal:(C->C)group,GS:(A->A)group) f`)
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cycq" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_pairing r (GS:(A->A)group)
      (M:X group#(K->X->X),dual_module (r:K ring) M,
       (ring_additive_group r,ring_mul r))
      (act,
       hom_module_action GS M act
         (\g. ring_mul r
                (ring_of_int r (cyclotomic_character (qb:A ring) p g))),
       (\g. ring_mul r (ring_of_int r (cyclotomic_character qb p g))))
      (\(m:X) (f:X->K). f m) /\
    group_module_pairing r (Gal:(C->C)group)
      (M,dual_module r M,(ring_additive_group r,ring_mul r))
      ((\t. act (\x. if x IN MUO then (L:(C->C)->A->A) t x else x)),
       hom_module_action Gal M
         (\t. act (\x. if x IN MUO then L t x else x))
         (\g a. ring_mul r
                  (ring_of_int r (cyclotomic_character (c:C ring) p g)) a),
       (\g a. ring_mul r
                (ring_of_int r (cyclotomic_character (c:C ring) p g)) a))
      (\(m:X) (f:X->K). f m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[GSYM ring_module] THEN
    MATCH_MP_TAC GROUP_MODULE_PAIRING_DUAL_EVAL THEN
    REWRITE_TAC[ring_module] THEN ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM;
      HOMEOMORPHIC_IMP_CONTINUOUS_MAP]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_PAIRING_NATURAL = prove
 (`!(qb:A ring) SI p q (V:A->bool) (Mv:A->bool) (Gq:(A->A)group)
    (topq:(A->A)topology) (iv:(A->A)->A->A) (c:C ring) hq (j:A->C)
    (r:K ring) rt (M1:X group#(K->X->X)) act1 (M2:Y group#(K->Y->Y)) act2 f a b.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\
        ideal_generated (ring_of_integers(subfield_generated qb {}))
          {ring_of_num qb p} IN SI /\
        prime q /\ valuation_lies_over qb (V,Mv) q /\
        Gq = decomposition_group(subfield_generated qb {},qb) I
               (Mv INTER ring_carrier(ring_of_integers qb)) /\
        topq = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gq) /\
        iv = (\f x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I SI
                    then f x else x) /\
        algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\ ring_monomorphism(qb,c) j /\
        {x | x IN ring_carrier qb /\
             integral_element (padic_integer_ring q,c)
               (hq o padic_integer_inclusion q) (j x)} = V /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M1 act1 /\
        FINITE(group_carrier(FST M1)) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (dual_module r M1)
          (hom_module_action
             (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                  (subfield_generated qb {},qb) I SI)) I) M1 act1
             (\g. ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M2 act2 /\
        FINITE(group_carrier(FST M2)) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (dual_module r M2)
          (hom_module_action
             (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                  (subfield_generated qb {},qb) I SI)) I) M2 act2
             (\g. ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) /\
        group_module_homomorphism r (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (M1,M2) (act1,
            act2) f /\
        a IN group_carrier(FST(group_continuous_cohomology Gq topq M1 (\g.
            act1(iv g)) 2)) /\
        b IN group_carrier(FST(group_continuous_cohomology Gq topq (dual_module
            r M2)
               (\g. hom_module_action (galois_group(subfield_generated qb
                   {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I SI)) I) M2 act2 (\g. ring_mul r (ring_of_int r
                   (cyclotomic_character qb p g))) (iv g)) 0))
        ==> group_continuous_cup_product (galois_group(padic_number_field q,c)
            hq) (krull_topology(padic_number_field q,c) hq)
            (ring_additive_group r,ring_mul r) (\g a. ring_mul r (ring_of_int r
            (cyclotomic_character c p g)) a) (hom_module_action
            (galois_group(padic_number_field q,c) hq) M2 (\t.
            act2(iv(local_galois_to_global (qb,c) j t))) (\g a. ring_mul r
            (ring_of_int r (cyclotomic_character c p g)) a)) (\(m:Y) (u:Y->K).
            u m) 2 0
              (group_continuous_compatible_cohomology_map
                  (galois_group(padic_number_field q,c) hq)
                  (krull_topology(padic_number_field q,c) hq) M2 (\t.
                  act2(iv(local_galois_to_global (qb,c) j t))) 2
                  (local_galois_to_global (qb,c) j) (\x. x)
                  (group_continuous_cohomology_map Gq topq M2 (\g. act2(iv g))
                  2 f a))
              (group_continuous_compatible_cohomology_map
                  (galois_group(padic_number_field q,c) hq)
                  (krull_topology(padic_number_field q,c) hq) (dual_module r
                  M2) (hom_module_action (galois_group(padic_number_field q,c)
                  hq) M2 (\t. act2(iv(local_galois_to_global (qb,c) j t))) (\g
                  a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                  a)) 0 (local_galois_to_global (qb,c) j) (\x. x) (b)) =
            group_continuous_cup_product (galois_group(padic_number_field q,c)
                hq) (krull_topology(padic_number_field q,c) hq)
                (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                (ring_of_int r (cyclotomic_character c p g)) a)
                (hom_module_action (galois_group(padic_number_field q,c) hq) M1
                (\t. act1(iv(local_galois_to_global (qb,c) j t))) (\g a.
                ring_mul r (ring_of_int r (cyclotomic_character c p g)) a))
                (\(m:X) (u:X->K). u m) 2 0
              (group_continuous_compatible_cohomology_map
                  (galois_group(padic_number_field q,c) hq)
                  (krull_topology(padic_number_field q,c) hq) M1 (\t.
                  act1(iv(local_galois_to_global (qb,c) j t))) 2
                  (local_galois_to_global (qb,c) j) (\x. x) (a))
              (group_continuous_compatible_cohomology_map
                  (galois_group(padic_number_field q,c) hq)
                  (krull_topology(padic_number_field q,c) hq) (dual_module r
                  M1) (hom_module_action (galois_group(padic_number_field q,c)
                  hq) M1 (\t. act1(iv(local_galois_to_global (qb,c) j t))) (\g
                  a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                  a)) 0 (local_galois_to_global (qb,c) j) (\x. x)
                  (group_continuous_cohomology_map Gq topq (dual_module r M1)
                  (\g. hom_module_action (galois_group(subfield_generated qb
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated qb {},qb) I SI)) I) M1 act1 (\g.
                  ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv
                  g)) 0 (dual_module_map M1 f) b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `q:num`; `V:A->
      bool`;
                 `Mv:A->bool`; `Gq:(A->A)group`; `topq:(A->A)topology`;
                 `iv:(A->A)->A->A`; `c:C ring`; `hq:((num->int->bool)#(num->
                     int->bool)->bool)->C`; `j:A->C`;
                 `r:K ring`; `rt:A`; `M1:X group#(K->X->X)`; `act1:(A->A)->X->
                     X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_GALOIS_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `q:num`; `V:A->
      bool`;
                 `Mv:A->bool`; `Gq:(A->A)group`; `topq:(A->A)topology`;
                 `iv:(A->A)->A->A`; `c:C ring`; `hq:((num->int->bool)#(num->
                     int->bool)->bool)->C`; `j:A->C`;
                 `r:K ring`; `rt:A`; `M2:Y group#(K->Y->Y)`; `act2:(A->A)->Y->
                     Y`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_GALOIS_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ivdef" o GEN_REWRITE_RULE I [GSYM I_THM] o check
      (fun th ->
    is_eq(concl th) && lhs(concl th) = `iv:(A->A)->A->A`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "gqdef" o GEN_REWRITE_RULE I [GSYM I_THM] o check
      (fun th ->
    is_eq(concl th) && lhs(concl th) = `Gq:(A->A)group`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "tqdef" o GEN_REWRITE_RULE I [GSYM I_THM] o check
      (fun th ->
    is_eq(concl th) && lhs(concl th) = `topq:(A->A)topology`)) THEN
  SUBGOAL_THEN
   `group_module r (galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside (subfield_generated qb
       {},qb) I SI)) I) (M1:X group#(K->X->X)) act1 /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) act2 /\
    group_module r (galois_group(padic_number_field q,(c:C ring)) (hq:((num->
        int->bool)#(num->int->bool)->bool)->C)) (M1:X group#(K->X->X)) (\t.
        (act1:(A->A)->X->X) ((iv:(A->A)->A->A) (local_galois_to_global ((qb:A
        ring),(c:C ring)) (j:A->C) t))) /\
    group_module r (galois_group(padic_number_field q,(c:C ring)) (hq:((num->
        int->bool)#(num->int->bool)->bool)->C)) (M2:Y group#(K->Y->Y)) (\t.
        (act2:(A->A)->Y->Y) ((iv:(A->A)->A->A) (local_galois_to_global ((qb:A
        ring),(c:C ring)) (j:A->C) t)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier (Gq:(A->A)group)
         ==> (iv:(A->A)->A->A) g IN
             group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I SI)) I)) /\
    (!t. t IN group_carrier(galois_group(padic_number_field q,(c:C ring))
        (hq:((num->int->bool)#(num->int->bool)->bool)->C)) ==>
        local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C) t IN
        group_carrier Gq)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `group_homomorphism (Gq:(A->A)group,
         galois_group(subfield_generated (qb:A ring) {},
         subfield_generated qb (maximal_unramified_outside (subfield_generated
         qb {},qb) I SI)) I)
                       (iv:(A->A)->A->A)`);
      MP_TAC(ASSUME `group_homomorphism (galois_group(padic_number_field q,(c:C
          ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C),Gq:(A->
          A)group) (local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->
          C))`)] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ASSUME `group_module_homomorphism r (galois_group(subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I)
     (M1:X group#(K->X->X),M2:Y group#(K->Y->Y)) (act1,act2) (f:X->Y)`) THEN
  REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!g x. g IN group_carrier (Gq:(A->A)group) /\
           x IN group_carrier(FST(M1:X group#(K->X->X)))
           ==> (f:X->Y) ((act1:(A->A)->X->X) ((iv:(A->A)->A->A) g) x) =
               (act2:(A->A)->Y->Y) (iv g) (f x)) /\
    (!t x. t IN group_carrier(galois_group(padic_number_field q,(c:C ring))
        (hq:((num->int->bool)#(num->int->bool)->bool)->C)) /\ x IN
        group_carrier(FST M1)
           ==> f (act1 (iv(local_galois_to_global ((qb:A ring),(c:C ring))
               (j:A->C) t)) x) = act2 (iv(local_galois_to_global ((qb:A ring),
               (c:C ring)) (j:A->C) t)) (f x))`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I SI)) I`; `M1:X group#(K->X->X)`;
                 `M2:Y group#(K->Y->Y)`; `act1:(A->A)->X->X`; `act2:(A->A)->Y->
                     Y`;
                 `\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character
                     (qb:A ring) p g))`;
                 `f:X->Y`] GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `galois_group(padic_number_field q,(c:C ring))
      (hq:((num->int->bool)#(num->int->bool)->bool)->C)`; `M1:X group#(K->X->
      X)`;
                 `M2:Y group#(K->Y->Y)`; `(\t. (act1:(A->A)->X->X) ((iv:(A->A)->
                     A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t)))`; `(\t. (act2:(A->A)->Y->Y) ((iv:(A->A)->A->
                     A) (local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->
                     C) t)))`; `(\g a. ring_mul (r:K ring) (ring_of_int r
                     (cyclotomic_character (c:C ring) p g)) a)`;
                 `f:X->Y`] GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP) THEN
  ASM_SIMP_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_continuous_compatible_cohomology_map (galois_group(padic_number_field
       q,(c:C ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
       (krull_topology(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
       (num->int->bool)->bool)->C)) (M2:Y group#(K->Y->Y)) (\t. (act2:(A->A)->
       Y->Y) ((iv:(A->A)->A->A) (local_galois_to_global ((qb:A ring),(c:C
       ring)) (j:A->C) t))) 2 (local_galois_to_global ((qb:A ring),(c:C ring))
       (j:A->C)) (\x. x)
      (group_continuous_cohomology_map (Gq:(A->A)group) (topq:(A->A)topology)
          M2 (\g. (act2:(A->A)->Y->Y) ((iv:(A->A)->A->A) g)) 2 (f:X->Y) a) =
    group_continuous_cohomology_map (galois_group(padic_number_field q,(c:C
        ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
        (krull_topology(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
        (num->int->bool)->bool)->C)) M2 (\t. (act2:(A->A)->Y->Y) ((iv:(A->A)->
        A->A) (local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C) t))) 2 f
      (group_continuous_compatible_cohomology_map
          (galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
          (num->int->bool)->bool)->C)) (krull_topology(padic_number_field q,
          (c:C ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C)) (M1:X
          group#(K->X->X)) (\t. (act1:(A->A)->X->X) ((iv:(A->A)->A->A)
          (local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C) t))) 2
          (local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C)) (\x. x) a)`
  (LABEL_TAC "E1") THENL
   [REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MP_TAC(ISPECL [`r:K ring`; `Gq:(A->A)group`; `topq:(A->A)topology`; `M1:X
      group#(K->X->X)`; `(\g. (act1:(A->A)->X->X) ((iv:(A->A)->A->A) g))`;
                 `Gq:(A->A)group`; `topq:(A->A)topology`; `M2:Y group#(K->Y->
                     Y)`; `(\g. (act2:(A->A)->Y->Y) ((iv:(A->A)->A->A) g))`;
                 `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->
                     bool)#(num->int->bool)->bool)->C)`;
                     `krull_topology(padic_number_field q,(c:C ring))
                     (hq:((num->int->bool)#(num->int->bool)->bool)->C)`; `M2:Y
                     group#(K->Y->Y)`; `(\t. (act2:(A->A)->Y->Y) ((iv:(A->A)->
                     A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t)))`;
                 `\x:A->A. x`; `f:X->Y`; `local_galois_to_global ((qb:A ring),
                     (c:C ring)) (j:A->C)`; `\x:Y. x`; `2`; `a:((num->A->A)->
                     X)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
       MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`r:K ring`; `Gq:(A->A)group`; `topq:(A->A)topology`; `M1:X
      group#(K->X->X)`; `(\g. (act1:(A->A)->X->X) ((iv:(A->A)->A->A) g))`;
                 `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->
                     bool)#(num->int->bool)->bool)->C)`;
                     `krull_topology(padic_number_field q,(c:C ring))
                     (hq:((num->int->bool)#(num->int->bool)->bool)->C)`; `M1:X
                     group#(K->X->X)`; `(\t. (act1:(A->A)->X->X) ((iv:(A->A)->
                     A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t)))`;
                 `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->
                     bool)#(num->int->bool)->bool)->C)`;
                     `krull_topology(padic_number_field q,(c:C ring))
                     (hq:((num->int->bool)#(num->int->bool)->bool)->C)`; `M2:Y
                     group#(K->Y->Y)`; `(\t. (act2:(A->A)->Y->Y) ((iv:(A->A)->
                     A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t)))`;
                 `local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C)`;
                     `\x:X. x`; `\x:C->C. x`; `f:X->Y`; `2`; `a:((num->A->A)->
                     X)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
       MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_THM_TAC THEN BINOP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_compatible_cohomology_map (galois_group(padic_number_field
       q,(c:C ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
       (krull_topology(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
       (num->int->bool)->bool)->C)) (dual_module (r:K ring) (M1:X group#(K->X->
       X))) (hom_module_action (galois_group(padic_number_field q,(c:C ring))
       (hq:((num->int->bool)#(num->int->bool)->bool)->C)) (M1:X group#(K->X->
       X)) (\t. (act1:(A->A)->X->X) ((iv:(A->A)->A->A) (local_galois_to_global
       ((qb:A ring),(c:C ring)) (j:A->C) t))) (\g a. ring_mul (r:K ring)
       (ring_of_int r (cyclotomic_character (c:C ring) p g)) a)) 0
       (local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C)) (\x. x)
      (group_continuous_cohomology_map (Gq:(A->A)group) (topq:(A->A)topology)
          (dual_module r M1) (\g. hom_module_action
          (galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I) (M1:X group#(K->X->X)) (act1:(A->A)->X->
          X) (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character
          (qb:A ring) p g))) ((iv:(A->A)->A->A) g)) 0 (dual_module_map (M1:X
          group#(K->X->X)) (f:X->Y)) b) =
    group_continuous_cohomology_map (galois_group(padic_number_field q,(c:C
        ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
        (krull_topology(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
        (num->int->bool)->bool)->C)) (dual_module r M1) (hom_module_action
        (galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
        (num->int->bool)->bool)->C)) (M1:X group#(K->X->X)) (\t. (act1:(A->A)->
        X->X) ((iv:(A->A)->A->A) (local_galois_to_global ((qb:A ring),(c:C
        ring)) (j:A->C) t))) (\g a. ring_mul (r:K ring) (ring_of_int r
        (cyclotomic_character (c:C ring) p g)) a)) 0 (dual_module_map (M1:X
        group#(K->X->X)) (f:X->Y))
      (group_continuous_compatible_cohomology_map
          (galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
          (num->int->bool)->bool)->C)) (krull_topology(padic_number_field q,
          (c:C ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
          (dual_module r (M2:Y group#(K->Y->Y))) (hom_module_action
          (galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
          (num->int->bool)->bool)->C)) (M2:Y group#(K->Y->Y)) (\t. (act2:(A->
          A)->Y->Y) ((iv:(A->A)->A->A) (local_galois_to_global ((qb:A ring),
          (c:C ring)) (j:A->C) t))) (\g a. ring_mul (r:K ring) (ring_of_int r
          (cyclotomic_character (c:C ring) p g)) a)) 0 (local_galois_to_global
          ((qb:A ring),(c:C ring)) (j:A->C)) (\x. x) b)`
  (LABEL_TAC "E2") THENL
   [REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MP_TAC(ISPECL [`r:K ring`; `Gq:(A->A)group`; `topq:(A->A)topology`;
      `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`; `\g. hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->Y) (\g.
      ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A ring) p
      g))) ((iv:(A->A)->A->A) g)`;
                 `Gq:(A->A)group`; `topq:(A->A)topology`; `dual_module (r:K
                     ring) (M1:X group#(K->X->X))`; `\g. hom_module_action
                     (galois_group(subfield_generated (qb:A ring) {},
                     subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI)) I) (M1:X
                     group#(K->X->X)) (act1:(A->A)->X->X) (\g. ring_mul (r:K
                     ring) (ring_of_int r (cyclotomic_character (qb:A ring) p
                     g))) ((iv:(A->A)->A->A) g)`;
                 `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->
                     bool)#(num->int->bool)->bool)->C)`;
                     `krull_topology(padic_number_field q,(c:C ring))
                     (hq:((num->int->bool)#(num->int->bool)->bool)->C)`;
                     `dual_module (r:K ring) (M1:X group#(K->X->X))`;
                     `hom_module_action (galois_group(padic_number_field q,(c:C
                     ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
                     (M1:X group#(K->X->X)) (\t. (act1:(A->A)->X->X) ((iv:(A->
                     A)->A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t))) (\g a. ring_mul (r:K ring) (ring_of_int r
                     (cyclotomic_character (c:C ring) p g)) a)`;
                 `\x:A->A. x`; `dual_module_map (M1:X group#(K->X->X)) (f:X->
                     Y)`; `local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C)`; `\x:X->K. x`; `0`; `b:((num->A->A)->Y->K)->
                     bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
       MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`r:K ring`; `Gq:(A->A)group`; `topq:(A->A)topology`;
      `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`; `\g. hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},
      subfield_generated qb (maximal_unramified_outside (subfield_generated qb
      {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->Y) (\g.
      ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A ring) p
      g))) ((iv:(A->A)->A->A) g)`;
                 `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->
                     bool)#(num->int->bool)->bool)->C)`;
                     `krull_topology(padic_number_field q,(c:C ring))
                     (hq:((num->int->bool)#(num->int->bool)->bool)->C)`;
                     `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`;
                     `hom_module_action (galois_group(padic_number_field q,(c:C
                     ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
                     (M2:Y group#(K->Y->Y)) (\t. (act2:(A->A)->Y->Y) ((iv:(A->
                     A)->A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t))) (\g a. ring_mul (r:K ring) (ring_of_int r
                     (cyclotomic_character (c:C ring) p g)) a)`;
                 `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->
                     bool)#(num->int->bool)->bool)->C)`;
                     `krull_topology(padic_number_field q,(c:C ring))
                     (hq:((num->int->bool)#(num->int->bool)->bool)->C)`;
                     `dual_module (r:K ring) (M1:X group#(K->X->X))`;
                     `hom_module_action (galois_group(padic_number_field q,(c:C
                     ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
                     (M1:X group#(K->X->X)) (\t. (act1:(A->A)->X->X) ((iv:(A->
                     A)->A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t))) (\g a. ring_mul (r:K ring) (ring_of_int r
                     (cyclotomic_character (c:C ring) p g)) a)`;
                 `local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C)`;
                     `\x:Y->K. x`; `\x:C->C. x`; `dual_module_map (M1:X group#
                     (K->X->X)) (f:X->Y)`; `0`; `b:((num->A->A)->Y->K)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
       MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_THM_TAC THEN BINOP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `Gq:(A->A)group`; `topq:(A->A)topology`;
      `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
      (num->int->bool)->bool)->C)`; `krull_topology(padic_number_field q,(c:C
      ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C)`;
                 `M1:X group#(K->X->X)`; `(\g. (act1:(A->A)->X->X) ((iv:(A->A)->
                     A->A) g))`; `M1:X group#(K->X->X)`; `(\t. (act1:(A->A)->X->
                     X) ((iv:(A->A)->A->A) (local_galois_to_global ((qb:A ring),
                     (c:C ring)) (j:A->C) t)))`;
                 `local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C)`;
                     `\x:X. x`; `2`]
                     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(MP_TAC o SPEC `a:((num->A->A)->X)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `Gq:(A->A)group`; `topq:(A->A)topology`;
      `galois_group(padic_number_field q,(c:C ring)) (hq:((num->int->bool)#
      (num->int->bool)->bool)->C)`; `krull_topology(padic_number_field q,(c:C
      ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C)`;
                 `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`;
                 `\g. hom_module_action (galois_group(subfield_generated (qb:A
                     ring) {},subfield_generated qb
                     (maximal_unramified_outside (subfield_generated qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->
                     Y) (\g. ring_mul (r:K ring) (ring_of_int r
                     (cyclotomic_character (qb:A ring) p g))) ((iv:(A->A)->A->
                     A) g)`;
                 `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`;
                     `hom_module_action (galois_group(padic_number_field q,(c:C
                     ring)) (hq:((num->int->bool)#(num->int->bool)->bool)->C))
                     (M2:Y group#(K->Y->Y)) (\t. (act2:(A->A)->Y->Y) ((iv:(A->
                     A)->A->A) (local_galois_to_global ((qb:A ring),(c:C ring))
                     (j:A->C) t))) (\g a. ring_mul (r:K ring) (ring_of_int r
                     (cyclotomic_character (c:C ring) p g)) a)`;
                 `local_galois_to_global ((qb:A ring),(c:C ring)) (j:A->C)`;
                     `\x:Y->K. x`; `0`]
                     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(MP_TAC o SPEC `b:((num->A->A)->Y->K)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "E1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "E2" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_CUP_PRODUCT_DUAL_EVAL_NATURAL THEN
  ASM_REWRITE_TAC[group_module_homomorphism]);;

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_NATURAL = prove
 (`!r G (top:K topology) H (topH:L topology) (rho:L->K)
    (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) f n x.
        profinite_group G top /\ profinite_group H topH /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        group_homomorphism(H,G) rho /\ continuous_map(topH,top) rho /\
        group_module_homomorphism r G (M1,M2) (act1,act2) f /\
        x IN group_carrier(FST(group_continuous_cohomology G top M1 act1 n))
        ==> group_continuous_compatible_cohomology_map H topH M2
              (\h. act2(rho h)) n rho (\x. x)
              (group_continuous_cohomology_map G top M2 act2 n f x) =
            group_continuous_cohomology_map H topH M2 (\h. act2(rho h)) n f
              (group_continuous_compatible_cohomology_map H topH M1
                 (\h. act1(rho h)) n rho (\x. x) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `discrete_group_module r H topH (M1:B group#(A->B->B))
      (\h. (act1:K->B->B) ((rho:L->K) h)) /\
    discrete_group_module r H (topH:L topology) (M2:C group#(A->C->C))
      (\h. (act2:K->C->C) ((rho:L->K) h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `top:K topology`] THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_module_homomorphism]) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H ==> (rho:L->K) h IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_homomorphism(H,G) (rho:L->K)`) THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `G:K group`; `top:K topology`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `H:L group`; `topH:L topology`; `M2:C group#(A->C->C)`;
                 `\h. (act2:K->C->C) ((rho:L->K) h)`;
                 `\x:K. x`; `f:B->C`; `rho:L->K`; `\x:C. x`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                 MODULE_HOMOMORPHISM_ID] THEN
    ASM_MESON_TAC[discrete_group_module; group_module];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `H:L group`; `topH:L topology`; `M1:B group#(A->B->B)`;
                 `\h. (act1:K->B->B) ((rho:L->K) h)`;
                 `H:L group`; `topH:L topology`; `M2:C group#(A->C->C)`;
                 `\h. (act2:K->C->C) ((rho:L->K) h)`;
                 `rho:L->K`; `\x:B. x`; `\x:L. x`; `f:B->C`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                 MODULE_HOMOMORPHISM_ID] THEN
    ASM_MESON_TAC[discrete_group_module; group_module];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN BINOP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]);;

let GROUP_COINDUCED_TRIVIAL_ACTION = prove
 (`!G h (M:B group#(A->B->B)) (act:K->B->B).
        (!y x. y IN h /\ x IN group_carrier(FST M) ==> act y x = x)
        ==> group_coinduced G h M act = group_coinduced G h M (\g x. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_coinduced; PAIR_EQ] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `f:K->B` THEN REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
  ASM_CASES_TAC `EXTENSIONAL (group_carrier G) (f:K->B)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!i. i IN group_carrier G
                     ==> (f:K->B) i IN group_carrier(FST(M:B group#(A->B->B)))`
                         THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_MODULE_LEVEL = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:K ring) (M:X group#(K->X->X)) act.
     prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     discrete_group_module r
       (galois_group(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside (subfield_generated k {},k) I S))
              I)
       (krull_topology(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside (subfield_generated k {},k) I S))
              I)
       M act /\
     FINITE(group_carrier(FST M))
     ==> ?e. e subfield_of k /\ number_field(subfield_generated k e) /\
             e SUBSET maximal_unramified_outside
                        (subfield_generated k {},k) I S /\
             (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> z IN e)
                 /\
             group_carrier(galois_group(subfield_generated k e,
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I) subgroup_of
             galois_group(subfield_generated k {},subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k)
                   I S)) I /\
             open_in (krull_topology(subfield_generated k {},
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I)
               (group_carrier(galois_group(subfield_generated k e,
                  subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)) /\
             (!g x. g IN group_carrier(galois_group(subfield_generated k e,
                      subfield_generated k (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) I) /\
                    x IN group_carrier(FST M)
                    ==> act g x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`;
                 `integer_mod_ring p`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?S0. S0 subgroup_of galois_group(subfield_generated (k:A ring) {},
       subfield_generated k (maximal_unramified_outside (subfield_generated k
       {},k) I (S:(A->bool)->bool))) I /\ open_in
       (krull_topology(subfield_generated (k:A ring) {},
       subfield_generated k (maximal_unramified_outside (subfield_generated k
       {},k) I (S:(A->bool)->bool))) I) S0 /\
         (!g:A->A. g IN S0
                   ==> ring_of_int (integer_mod_ring p)
                         (cyclotomic_character (k:A ring) p g) =
                       ring_1 (integer_mod_ring p)) /\
         (!g x. g IN S0 /\ x IN group_carrier(FST(M:X group#(K->X->X)))
                ==> (act:(A->A)->X->X) g x = x)`
  (X_CHOOSE_THEN `S0:(A->A)->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `{g | g IN group_carrier(galois_group(subfield_generated (k:A ring)
         {},subfield_generated k (maximal_unramified_outside
         (subfield_generated k {},k) I (S:(A->bool)->bool))) I) /\
           !x. x IN group_carrier(FST(M:X group#(K->X->X)))
               ==> (act:(A->A)->X->X) g x = x} INTER
      {g | g IN group_carrier(galois_group(subfield_generated (k:A ring)
          {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I) /\
           ring_of_int (integer_mod_ring p) (cyclotomic_character (k:A ring) p
               g) =
           ring_1 (integer_mod_ring p)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN CONJ_TAC THENL
       [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
        MATCH_MP_TAC NORMAL_SUBGROUP_ACTION_KERNEL THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst(strip_comb
          (concl th)))) = "discrete_group_module" with Failure _ -> false)) THEN
        SIMP_TAC[discrete_group_module; group_module];
        MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},
            subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
            `unit_group(integer_mod_ring p)`;
                       `\g:A->A. ring_of_int (integer_mod_ring p)
                                   (cyclotomic_character (k:A ring) p g)`]
          SUBGROUP_GROUP_KERNEL) THEN
        ASM_REWRITE_TAC[group_kernel; UNIT_GROUP]];
      MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_DISCRETE_GROUP_MODULE_KERNEL THEN
      EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_INTER; IN_ELIM_THM];
      SIMP_TAC[IN_INTER; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `S0:(A->A)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_OPEN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN
     `!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
          ==> (z:A) IN maximal_unramified_outside
                         (subfield_generated k {},k) I S`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_REWRITE_TAC[EXP_1; ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`]
           ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (X_CHOOSE_THEN `zr:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_pow k (zr:A) p = ring_1 k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:A->A. g IN S0
            ==> !z. z IN ring_carrier k /\ ring_pow k z p = ring_1
              k ==> g z = z`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  (let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))` in
    SUBGOAL_THEN (list_mk_icomb "ring_automorphism" [ls; `g:A->A`])
      ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->A) IN S0` THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
        check (fun th -> is_eq(concl th) && rhs(concl th) = `S0:(A->A)->bool` &&
          can (find_term (fun t -> try fst(dest_const t) = "group_carrier"
                                   with Failure _ -> false))
                                     (lhs(concl th)))) THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [ls; `p:num`; `zr:A`; `g:A->A`] CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED;
                   PRIME_IMP_NZ] THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      SUBGOAL_THEN (list_mk_icomb "IN"
                    [`zr:A`; list_mk_icomb "ring_carrier" [ls]])
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED];
      ALL_TAC]) THEN
  (let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))`
    and kk = `maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)` in
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
                     MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_eq(list_mk_icomb "cyclotomic_character" [ls; `p:num`],
                        list_mk_icomb "cyclotomic_character"
                          [`k:A ring`; `p:num`]))
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; cyclotomic_character; RING_POW_SUBFIELD_GENERATED;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      X_GEN_TAC `f:A->A` THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o check (fun th ->
        concl th = list_mk_icomb "subfield_of" [kk; `k:A ring`])) THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) kk)) (concl th) &&
        not(can (find_term
                 (fun t -> try fst(dest_const t) = "cyclotomic_character"
                                     with Failure _ -> false)) (concl th)) &&
        can (find_term ((=) `ring_1(k:A ring)`)) (concl th))) THEN
      MESON_TAC[SUBSET];
      ALL_TAC]) THEN
  (DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cyclotomic_character (k:A ring) p g = &1` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:A->A) IN S0`) o
                  check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_of_int"
                                 with Failure _ -> false)) (concl th))) THEN
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CLAUSES] THEN
      SUBGOAL_THEN `cyclotomic_character (k:A ring) p g rem &p =
                    cyclotomic_character k p g /\
                    &1 rem &p = &1`
        (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM; INT_POS; INT_OF_NUM_LT;
                      INT_OF_NUM_EQ] THEN
      DISJ2_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2 o check
                  (fun th -> concl th = `prime p`)) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN maximal_unramified_outside
                  (subfield_generated k {},k) I S`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "num_of_int"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_POW_SUBFIELD_GENERATED;
                 CONJUNCT2 SUBFIELD_GENERATED; NUM_OF_INT_OF_NUM; RING_POW_1]);
  (let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))`
    and kk = `maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)` in
    SUBGOAL_THEN `!z. z IN ring_carrier k /\ ring_pow k z p = ring_1
                  k ==> (z:A) IN e`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN REPEAT
        STRIP_TAC THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; ls;
                     `e:A->bool`]
        FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ; IMAGE_I] THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; kk]
             SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
                      ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `S0:(A->A)->bool` &&
        can (find_term (fun t -> try fst(dest_const t) = "group_carrier"
                                 with Failure _ -> false))
                                   (lhs(concl th)))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
                      ALL_TAC] THEN
      X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:A->A) IN S0`) o
                  check (fun th ->
        is_forall(concl th) &&
        (let b = snd(dest_forall(concl th)) in
         is_imp b && is_forall(rand b) &&
         can (find_term ((=) `S0:(A->A)->bool`)) (lhand b)))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  FIRST_ASSUM ACCEPT_TAC]));;

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_0_INJECTIVE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (act':K->C->C) u y.
        profinite_group G top /\
        discrete_group_module r G top M act /\
        discrete_group_module r G top N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
               u x = u y ==> x = y) /\
        y IN group_carrier(FST(group_continuous_cohomology G top M act 0)) /\
        group_continuous_cohomology_map G top N act' 0 u y =
        group_id(FST(group_continuous_cohomology G top N act' 0))
        ==> y = group_id(FST(group_continuous_cohomology G top M act 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`; `0`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `!y1 y2. y1 IN group_carrier(FST(group_continuous_cohomology G top
                (M:B group#(A->B->B)) (act:K->B->B) 0)) /\
            y2 IN group_carrier(FST(group_continuous_cohomology G top M act 0))
                /\
            group_continuous_cohomology_map G top (N:C group#(A->C->C))
              (act':K->C->C) 0 (u:B->C) y1 =
            group_continuous_cohomology_map G top N act' 0 u y2
            ==> y1 = y2`
  MATCH_MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x1:B` THEN DISCH_TAC THEN X_GEN_TAC `x2:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [group_module_homomorphism]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G:K group`;
                   `top:K topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `N:C group#(A->C->C)`; `act':K->C->C`; `\x:K. x`;
                   `u:B->C`] GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_0) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                 GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[SET_RULE `{a:A} = {b} <=> a = b`] THEN
    DISCH_THEN(MP_TAC o C AP_THM `\n:num. group_id(G:K group)`) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ABS_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_invariants; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]));;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_NATURAL = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool)
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M1:X group#(K->X->X)) act1 (M2:Y group#(K->Y->Y))
        act2 u.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M1 act1 /\
        FINITE(group_carrier(FST M1)) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M2 act2 /\
        FINITE(group_carrier(FST M2)) /\
        group_module_homomorphism r (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (M1,M2) (act1,
            act2) u /\
        (!v. v IN W ==> profinite_group (Gv v) (topv v) /\
                         group_homomorphism (Gv v,
                             galois_group(subfield_generated qb {},
                             subfield_generated qb (maximal_unramified_outside
                             (subfield_generated qb {},qb) I SI)) I)
                             (iv v) /\
                         continuous_map (topv v,
                             krull_topology(subfield_generated qb {},
                             subfield_generated qb (maximal_unramified_outside
                             (subfield_generated qb {},qb) I SI)) I)
                             (iv v))
        ==> module_homomorphism r (product_module W (\v.
            group_continuous_cohomology (Gv v) (topv v) M1 (\g. act1(iv v g))
            2),product_module W (\v. group_continuous_cohomology (Gv v) (topv
            v) M2 (\g. act2(iv v g)) 2)) (\z. RESTRICTION W (\v.
            group_continuous_cohomology_map (Gv v) (topv v) M2 (\g. act2(iv v
            g)) 2 u (z v))) /\
            (!y. y IN group_carrier(FST(group_continuous_cohomology
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M1 act1 2))
                 ==> (\x. RESTRICTION W (\v.
                     group_continuous_compatible_cohomology_map (Gv v) (topv v)
                     M2 (\g. act2(iv v g)) 2 (iv v) (\x. x) x))
                     (group_continuous_cohomology_map
                     (galois_group(subfield_generated qb {},
                     subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI)) I)
                     (krull_topology(subfield_generated qb {},
                     subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI)) I) M2 act2 2
                     u y) = (\z. RESTRICTION W (\v.
                     group_continuous_cohomology_map (Gv v) (topv v) M2 (\g.
                     act2(iv v g)) 2 u (z v))) ((\x. RESTRICTION W (\v.
                     group_continuous_compatible_cohomology_map (Gv v) (topv v)
                     M1 (\g. act1(iv v g)) 2 (iv v) (\x. x) x)) y)) /\
            (!q a b. q IN W /\ ~(q = 0) /\
                     a IN group_carrier(FST(group_continuous_cohomology (Gv q)
                         (topv q) M1 (\g. act1(iv q g)) 2)) /\
                     b IN group_carrier(FST(group_continuous_cohomology (Gv q)
                         (topv q) (dual_module r M2) (\g. hom_module_action
                         (galois_group(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I) M2
                         act2 (\g. ring_mul r (ring_of_int r
                         (cyclotomic_character qb p g))) (iv q g)) 0))
                     ==> invf q (group_continuous_cup_product
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                         (ring_of_int r (cyclotomic_character (c q) p g)) a)
                         (hom_module_action (galois_group(padic_number_field q,
                         c q) (hq q)) M2 (\t. act2(iv q (local_galois_to_global
                         (qb,c q) (j q) t))) (\g a. ring_mul r (ring_of_int r
                         (cyclotomic_character (c q) p g)) a)) (\(m:Y) (f:Y->
                         K). f m) 2 0
                         (group_continuous_compatible_cohomology_map
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q)) M2
                         (\t. act2(iv q (local_galois_to_global (qb,c q) (j q)
                         t))) 2 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                         (group_continuous_cohomology_map (Gv q) (topv q) M2
                         (\g. act2(iv q g)) 2 u a))
                         (group_continuous_compatible_cohomology_map
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (dual_module r M2) (hom_module_action
                         (galois_group(padic_number_field q,c q) (hq q)) M2
                         (\t. act2(iv q (local_galois_to_global (qb,c q) (j q)
                         t))) (\g a. ring_mul r (ring_of_int r
                         (cyclotomic_character (c q) p g)) a)) 0
                         (local_galois_to_global (qb,c q) (j q)) (\x. x) (b))) =
                         invf q (group_continuous_cup_product
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q) (hq q))
                             (ring_additive_group r,ring_mul r) (\g a. ring_mul
                             r (ring_of_int r (cyclotomic_character (c q) p g))
                             a) (hom_module_action
                             (galois_group(padic_number_field q,c q) (hq q)) M1
                             (\t. act1(iv q (local_galois_to_global (qb,c q) (j
                             q) t))) (\g a. ring_mul r (ring_of_int r
                             (cyclotomic_character (c q) p g)) a)) (\(m:X)
                             (f:X->K). f m) 2 0
                             (group_continuous_compatible_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q) (hq q))
                             M1 (\t. act1(iv q (local_galois_to_global (qb,c q)
                             (j q) t))) 2 (local_galois_to_global (qb,c q) (j
                             q)) (\x. x) (a))
                             (group_continuous_compatible_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q) (hq q))
                             (dual_module r M1) (hom_module_action
                             (galois_group(padic_number_field q,c q) (hq q)) M1
                             (\t. act1(iv q (local_galois_to_global (qb,c q) (j
                             q) t))) (\g a. ring_mul r (ring_of_int r
                             (cyclotomic_character (c q) p g)) a)) 0
                             (local_galois_to_global (qb,c q) (j q)) (\x. x)
                             (group_continuous_cohomology_map (Gv q) (topv q)
                             (dual_module r M1) (\g. hom_module_action
                             (galois_group(subfield_generated qb {},
                             subfield_generated qb (maximal_unramified_outside
                             (subfield_generated qb {},qb) I SI)) I)
                             M1 act1 (\g. ring_mul r (ring_of_int r
                             (cyclotomic_character qb p g))) (iv q g)) 0
                             (dual_module_map M1 u) b)))) /\
            (!z d. z IN group_carrier(FST(product_module W (\v.
                group_continuous_cohomology (Gv v) (topv v) M1 (\g. act1(iv v
                g)) 2))) /\
                   d IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (dual_module r M2) (hom_module_action
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I) M2 act2
                       (\g. ring_mul r (ring_of_int r (cyclotomic_character qb
                       p g)))) 0))
                   ==> (\z. RESTRICTION
                       (group_carrier(FST(group_continuous_cohomology
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (dual_module r M2) (hom_module_action
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I) M2 act2
                       (\g. ring_mul r (ring_of_int r (cyclotomic_character qb
                       p g)))) 0))) (\d. ring_sum r {q | q IN W /\ ~(q = 0)}
                       (\q. invf q (group_continuous_cup_product
                       (galois_group(padic_number_field q,c q) (hq q))
                       (krull_topology(padic_number_field q,c q) (hq q))
                       (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a)
                       (hom_module_action (galois_group(padic_number_field q,c
                       q) (hq q)) M2 (\t. act2(iv q (local_galois_to_global (qb,
                       c q) (j q) t))) (\g a. ring_mul r (ring_of_int r
                       (cyclotomic_character (c q) p g)) a)) (\(m:Y) (f:Y->K).
                       f m) 2 0 (group_continuous_compatible_cohomology_map
                       (galois_group(padic_number_field q,c q) (hq q))
                       (krull_topology(padic_number_field q,c q) (hq q)) M2
                       (\t. act2(iv q (local_galois_to_global (qb,c q) (j q)
                       t))) 2 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                       (z q)) (group_continuous_compatible_cohomology_map
                       (galois_group(padic_number_field q,c q) (hq q))
                       (krull_topology(padic_number_field q,c q) (hq q))
                       (dual_module r M2) (hom_module_action
                       (galois_group(padic_number_field q,c q) (hq q)) M2 (\t.
                       act2(iv q (local_galois_to_global (qb,c q) (j q) t)))
                       (\g a. ring_mul r (ring_of_int r (cyclotomic_character
                       (c q) p g)) a)) 0 (local_galois_to_global (qb,c q) (j
                       q)) (\x. x) (group_continuous_compatible_cohomology_map
                       (Gv q) (topv q) (dual_module r M2) (\g.
                       hom_module_action (galois_group(subfield_generated qb
                       {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated qb
                       {},qb) I SI)) I) M2 act2 (\g. ring_mul r
                       (ring_of_int r (cyclotomic_character qb p g))) (iv q g))
                       0 (iv q) (\x. x) d)))))) ((\z. RESTRICTION W (\v.
                       group_continuous_cohomology_map (Gv v) (topv v) M2 (\g.
                       act2(iv v g)) 2 u (z v))) z) d = (\z. RESTRICTION
                       (group_carrier(FST(group_continuous_cohomology
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (dual_module r M1) (hom_module_action
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I) M1 act1
                       (\g. ring_mul r (ring_of_int r (cyclotomic_character qb
                       p g)))) 0))) (\d. ring_sum r {q | q IN W /\ ~(q = 0)}
                       (\q. invf q (group_continuous_cup_product
                       (galois_group(padic_number_field q,c q) (hq q))
                       (krull_topology(padic_number_field q,c q) (hq q))
                       (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a)
                       (hom_module_action (galois_group(padic_number_field q,c
                       q) (hq q)) M1 (\t. act1(iv q (local_galois_to_global (qb,
                       c q) (j q) t))) (\g a. ring_mul r (ring_of_int r
                       (cyclotomic_character (c q) p g)) a)) (\(m:X) (f:X->K).
                       f m) 2 0 (group_continuous_compatible_cohomology_map
                       (galois_group(padic_number_field q,c q) (hq q))
                       (krull_topology(padic_number_field q,c q) (hq q)) M1
                       (\t. act1(iv q (local_galois_to_global (qb,c q) (j q)
                       t))) 2 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                       (z q)) (group_continuous_compatible_cohomology_map
                       (galois_group(padic_number_field q,c q) (hq q))
                       (krull_topology(padic_number_field q,c q) (hq q))
                       (dual_module r M1) (hom_module_action
                       (galois_group(padic_number_field q,c q) (hq q)) M1 (\t.
                       act1(iv q (local_galois_to_global (qb,c q) (j q) t)))
                       (\g a. ring_mul r (ring_of_int r (cyclotomic_character
                       (c q) p g)) a)) 0 (local_galois_to_global (qb,c q) (j
                       q)) (\x. x) (group_continuous_compatible_cohomology_map
                       (Gv q) (topv q) (dual_module r M1) (\g.
                       hom_module_action (galois_group(subfield_generated qb
                       {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated qb
                       {},qb) I SI)) I) M1 act1 (\g. ring_mul r
                       (ring_of_int r (cyclotomic_character qb p g))) (iv q g))
                       0 (iv q) (\x. x) d)))))) z
                       (group_continuous_cohomology_map
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I)
                       (dual_module r M1) (hom_module_action
                       (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I SI)) I) M1 act1
                       (\g. ring_mul r (ring_of_int r (cyclotomic_character qb
                       p g)))) 0 (dual_module_map M1 u) d))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let shared = fst(chop_list 17 cs) in
    let grb1 = end_itlist CONJ (shared @ [el 17 cs; el 18 cs])
    and grb2 = end_itlist CONJ (shared @ [el 19 cs; el 20 cs]) in
    let pd1 = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA grb1
    and pd2 = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA grb2 in
    let p1 = CONJUNCTS pd1 and p2 = CONJUNCTS pd2 in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) [0;1;2;3;4;5;6;7;11;12;13;14;15]
        THEN
    LABEL_TAC "SI" (el 8 cs) THEN LABEL_TAC "place" (el 9 cs) THEN
    LABEL_TAC "ivdef" (GEN_REWRITE_RULE I [GSYM I_THM] (el 10 cs)) THEN
    LABEL_TAC "dataA" (el 16 cs) THEN
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) [17;18;19;20] THEN
    LABEL_TAC "gmh" (el 21 cs) THEN LABEL_TAC "places" (el 22 cs) THEN
    ASSUME_TAC (el 0 p1) THEN ASSUME_TAC (el 1 p1) THEN ASSUME_TAC (el 2 p1)
        THEN
    LABEL_TAC "pdq1" (el 3 p1) THEN ASSUME_TAC (el 2 p2) THEN
    LABEL_TAC "pdq2" (el 3 p2)) THEN
  SUBGOAL_THEN
   `group_module r (galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside (subfield_generated qb
       {},qb) I SI)) I) (M1:X group#(K->X->X)) act1 /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) act2 /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (dual_module r M1) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M1:X group#(K->X->X)) (act1:(A->A)->X->X)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g)))) /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (dual_module r M2) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->Y)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r (galois_group(subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated qb {},qb) I SI)) I) (dual_module r (M2:Y
       group#(K->Y->Y)),
      dual_module r (M1:X group#(K->X->X))) (hom_module_action
          (galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->
          Y) (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character
          (qb:A ring) p g))),hom_module_action (galois_group(subfield_generated
          (qb:A ring) {},subfield_generated qb
          (maximal_unramified_outside (subfield_generated qb {},qb) I
          SI)) I) (M1:X group#(K->X->X)) (act1:(A->A)->X->X) (\g. ring_mul (r:K
          ring) (ring_of_int r (cyclotomic_character (qb:A ring) p g))))
      (dual_module_map M1 (u:X->Y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "gmh" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN W
        ==> profinite_group ((Gv:num->(A->A)group) v) ((topv:num->(A->
            A)topology) v) /\
            group_homomorphism (Gv v,galois_group(subfield_generated (qb:A
                ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) ((iv:num->(A->A)->A->A) v) /\
            continuous_map (topv v,krull_topology(subfield_generated (qb:A
                ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) (iv v) /\
            discrete_group_module r (Gv v) (topv v) (M1:X group#(K->X->X))
              (\g. (act1:(A->A)->X->X) (iv v g)) /\
            discrete_group_module r (Gv v) (topv v) (M2:Y group#(K->Y->Y))
              (\g. (act2:(A->A)->Y->Y) (iv v g)) /\
            group_module_homomorphism r (Gv v) (M1,M2)
              ((\g. act1 (iv v g)),(\g. act2 (iv v g))) (u:X->Y)`
  (LABEL_TAC "pv") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "places" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) v)
                    ((topv:num->(A->A)topology) v)` ASSUME_TAC THENL
     [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I`;
          `krull_topology(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I`] THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I`;
          `krull_topology(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I`] THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "gmh" (MP_TAC o GEN_REWRITE_RULE I [group_module_homomorphism])
          THEN
      REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_homomorphism ((Gv:num->(A->A)group) v,
          galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I)
                     ((iv:num->(A->A)->A->A) v)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(fun (asl,w) -> SUBGOAL_THEN (el 2 (conjuncts w)) (LABEL_TAC "theta")) THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `a:((num->A->A)->X)->bool`;
                         `b:((num->A->A)->Y->K)->bool`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `prime q` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP (SPEC `q:num` (ASSUME
        `!q. q IN (W:num->bool) ==> q = 0 \/ prime q`))
        (ASSUME `q IN (W:num->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers(subfield_generated qb {}))
        {ring_of_num (qb:A ring) p} IN SI`
    ASSUME_TAC THENL
     [USE_THEN "SI" (fun th -> REWRITE_TAC[th]) THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    USE_THEN "place" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `q IN (W:num->bool)`) (ASSUME `~(q = 0)`)))) THEN
    USE_THEN "dataA" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `q IN (W:num->bool)`) (ASSUME `~(q = 0)`)))) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `q:num`;
      `(V:num->A->bool) q`; `(Mv:num->A->bool) q`;
      `(Gv:num->(A->A)group) q`; `(topv:num->(A->A)topology) q`;
      `(iv:num->(A->A)->A->A) q`; `(c:num->(((num->int->bool)#(num->int->bool)->
          bool)#num)ring) q`; `(hq:num->((num->int->bool)#(num->int->bool)->
          bool)->(((num->int->bool)#(num->int->bool)->bool)#num)) q`; `(j:num->
          A->(((num->int->bool)#(num->int->bool)->bool)#num)) q`;
      `r:K ring`; `rt:A`; `M1:X group#(K->X->X)`; `act1:(A->A)->X->X`;
      `M2:Y group#(K->Y->Y)`; `act2:(A->A)->Y->Y`; `u:X->Y`;
      `a:((num->A->A)->X)->bool`; `b:((num->A->A)->Y->K)->bool`]
     GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_PAIRING_NATURAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "ivdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]);
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:K ring`; `W:num->bool`;
      `\v. group_continuous_cohomology ((Gv:num->(A->A)group) v)
             ((topv:num->(A->A)topology) v) (M1:X group#(K->X->X))
             (\g. (act1:(A->A)->X->X) ((iv:num->(A->A)->A->A) v g)) 2`;
      `\v. group_continuous_cohomology ((Gv:num->(A->A)group) v)
             ((topv:num->(A->A)topology) v) (M2:Y group#(K->Y->Y))
             (\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)) 2`;
      `\v. group_continuous_cohomology_map ((Gv:num->(A->A)group) v)
             ((topv:num->(A->A)topology) v) (M2:Y group#(K->Y->Y))
             (\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)) 2
             (u:X->Y)`]
     MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
        SPEC `v:num`) THEN
      MP_TAC(ISPECL
       [`r:K ring`; `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`;
        `M1:X group#(K->X->X)`;
        `\g. (act1:(A->A)->X->X) ((iv:num->(A->A)->A->A) v g)`;
        `M2:Y group#(K->Y->Y)`;
        `\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)`;
        `u:X->Y`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    X_GEN_TAC `y:((num->A->A)->X)->bool` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:num` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_NATURAL THEN
    EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[] THEN USE_THEN "gmh" ACCEPT_TAC;
    USE_THEN "theta" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:num->((num->A->A)->X)->bool`;
                       `d:((num->A->A)->Y->K)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:K ring`; `galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside (subfield_generated qb
       {},qb) I SI)) I`; `krull_topology(subfield_generated (qb:A
       ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated qb {},qb) I SI)) I`; `dual_module r (M2:Y
       group#(K->Y->Y))`;
    `hom_module_action (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->Y)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g)))`; `dual_module r (M1:X group#(K->X->X))`;
        `hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I) (M1:X group#(K->X->X))
        (act1:(A->A)->X->X) (\g. ring_mul (r:K ring) (ring_of_int r
        (cyclotomic_character (qb:A ring) p g)))`;
    `dual_module_map (M1:X group#(K->X->X)) (u:X->Y)`; `0`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:((num->A->A)->Y->K)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(q:num) IN W`) o
    SPEC `q:num`) THEN
  USE_THEN "pdq2" (STRIP_ASSUME_TAC o C MP
    (CONJ (ASSUME `(q:num) IN W`) (ASSUME `~(q = 0)`)) o SPEC `q:num`) THEN
  MP_TAC(ISPECL
   [`r:K ring`; `galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside (subfield_generated qb
       {},qb) I SI)) I`; `krull_topology(subfield_generated (qb:A
       ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated qb {},qb) I SI)) I`; `(Gv:num->(A->A)group)
       q`;
    `(topv:num->(A->A)topology) q`; `(iv:num->(A->A)->A->A) q`;
    `dual_module r (M2:Y group#(K->Y->Y))`; `hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->Y)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g)))`;
    `dual_module r (M1:X group#(K->X->X))`; `hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M1:X group#(K->X->X)) (act1:(A->A)->X->X)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g)))`;
    `dual_module_map (M1:X group#(K->X->X)) (u:X->Y)`; `0`;
    `d:((num->A->A)->Y->K)->bool`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "theta" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(z:num->((num->A->A)->X)->bool) IN
                 group_carrier(FST(product_module W (\v.
                     group_continuous_cohomology ((Gv:num->(A->A)group) v)
                     ((topv:num->(A->A)topology) v) (M1:X group#(K->X->X)) (\g.
                     act1((iv:num->(A->A)->A->A) v g)) 2)))` THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; cartesian_product;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:K ring`; `galois_group(subfield_generated (qb:A ring) {},
         subfield_generated qb (maximal_unramified_outside (subfield_generated
         qb {},qb) I SI)) I`; `krull_topology(subfield_generated (qb:A
         ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I SI)) I`; `(Gv:num->(A->
         A)group) q`;
      `(topv:num->(A->A)topology) q`;
      `dual_module r (M2:Y group#(K->Y->Y))`; `hom_module_action
          (galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->
          Y) (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character
          (qb:A ring) p g)))`;
      `dual_module r (M2:Y group#(K->Y->Y))`;
      `\g. hom_module_action (galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I) (M2:Y group#(K->Y->
          Y)) (act2:(A->A)->Y->Y) (\g. ring_mul (r:K ring) (ring_of_int r
          (cyclotomic_character (qb:A ring) p g))) ((iv:num->(A->A)->A->A) q
          g)`;
      `(iv:num->(A->A)->A->A) q`; `\x:Y->K. x`; `0`]
     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
      ASM_MESON_TAC[discrete_group_module; group_module];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `d:((num->A->A)->Y->K)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_SURJECTIVE = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool)
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M1:X group#(K->X->X)) act1 (M2:Y group#(K->Y->Y))
        act2 u.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M1 act1 /\
        FINITE(group_carrier(FST M1)) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M2 act2 /\
        FINITE(group_carrier(FST M2)) /\
        group_module_homomorphism r (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (M1,M2) (act1,
            act2) u /\
        (!v. v IN W ==> profinite_group (Gv v) (topv v) /\
                         group_homomorphism (Gv v,
                             galois_group(subfield_generated qb {},
                             subfield_generated qb (maximal_unramified_outside
                             (subfield_generated qb {},qb) I SI)) I)
                             (iv v) /\
                         continuous_map (topv v,
                             krull_topology(subfield_generated qb {},
                             subfield_generated qb (maximal_unramified_outside
                             (subfield_generated qb {},qb) I SI)) I)
                             (iv v)) /\
        IMAGE u (group_carrier(FST M1)) = group_carrier(FST M2) /\
        group_carrier(Gv 0) HAS_SIZE 2 /\
        topv 0 = discrete_topology(group_carrier(Gv 0))
        ==> IMAGE (\z. RESTRICTION W (\v. group_continuous_cohomology_map (Gv
            v) (topv v) M2 (\g. act2(iv v g)) 2 u (z v)))
            (group_carrier(FST(product_module W (\v.
            group_continuous_cohomology (Gv v) (topv v) M1 (\g. act1(iv v g))
            2)))) =
            group_carrier(FST(product_module W (\v. group_continuous_cohomology
                (Gv v) (topv v) M2 (\g. act2(iv v g)) 2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let rest = CONJUNCTS th in
    let shared = fst(chop_list 17 rest) in
    let grb1 = end_itlist CONJ (shared @ [el 17 rest; el 18 rest])
    and grb2 = end_itlist CONJ (shared @ [el 19 rest; el 20 rest]) in
    let nat = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_NATURAL
                (end_itlist CONJ (fst(chop_list 23 rest))) in
    let ld1 = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA
                grb1
    and ld2 = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA
                grb2 in
    let pd1 = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA grb1
    and pd2 = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA grb2 in
    let p1 = CONJUNCTS pd1 and p2 = CONJUNCTS pd2 in
    MAP_EVERY (fun i -> ASSUME_TAC(el i rest))
      [0;1;2;3;4;5;6;7;11;12;13;14;15;17;18;19;20;23;24] THEN
    LABEL_TAC "SI" (el 8 rest) THEN LABEL_TAC "place" (el 9 rest) THEN
    LABEL_TAC "ivdef" (GEN_REWRITE_RULE I [GSYM I_THM] (el 10 rest)) THEN
    LABEL_TAC "dataA" (el 16 rest) THEN
    LABEL_TAC "gmh" (el 21 rest) THEN LABEL_TAC "places" (el 22 rest) THEN
    LABEL_TAC "top0" (GEN_REWRITE_RULE I [GSYM I_THM] (el 25 rest)) THEN
    LABEL_TAC "nat" nat THEN LABEL_TAC "ld1" ld1 THEN LABEL_TAC "ld2" ld2 THEN
    ASSUME_TAC (el 0 p1) THEN ASSUME_TAC (el 1 p1) THEN ASSUME_TAC (el 2 p1)
        THEN
    LABEL_TAC "pdq1" (el 3 p1) THEN ASSUME_TAC (el 2 p2) THEN
    LABEL_TAC "pdq2" (el 3 p2)) THEN
  SUBGOAL_THEN
   `group_module r (galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside (subfield_generated qb
       {},qb) I SI)) I) (M1:X group#(K->X->X)) act1 /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) act2 /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (dual_module r M1) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M1:X group#(K->X->X)) (act1:(A->A)->X->X)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g)))) /\
    group_module r (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (dual_module r M2) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->Y)
        (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character (qb:A
        ring) p g))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
      ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (M1:X group#(K->X->X)) /\ module r (M2:Y group#(K->Y->
      Y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th ->
      ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_module] th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r (galois_group(subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated qb {},qb) I SI)) I) (dual_module r (M2:Y
       group#(K->Y->Y)),
      dual_module r (M1:X group#(K->X->X))) (hom_module_action
          (galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y)) (act2:(A->A)->Y->
          Y) (\g. ring_mul (r:K ring) (ring_of_int r (cyclotomic_character
          (qb:A ring) p g))),hom_module_action (galois_group(subfield_generated
          (qb:A ring) {},subfield_generated qb
          (maximal_unramified_outside (subfield_generated qb {},qb) I
          SI)) I) (M1:X group#(K->X->X)) (act1:(A->A)->X->X) (\g. ring_mul (r:K
          ring) (ring_of_int r (cyclotomic_character (qb:A ring) p g))))
      (dual_module_map M1 (u:X->Y))`
  (LABEL_TAC "gmhd") THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "gmh" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN W
        ==> profinite_group ((Gv:num->(A->A)group) v) ((topv:num->(A->
            A)topology) v) /\
            group_homomorphism (Gv v,galois_group(subfield_generated (qb:A
                ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) ((iv:num->(A->A)->A->A) v) /\
            continuous_map (topv v,krull_topology(subfield_generated (qb:A
                ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) (iv v) /\
            discrete_group_module r (Gv v) (topv v) (M1:X group#(K->X->X))
              (\g. (act1:(A->A)->X->X) (iv v g)) /\
            discrete_group_module r (Gv v) (topv v) (M2:Y group#(K->Y->Y))
              (\g. (act2:(A->A)->Y->Y) (iv v g)) /\
            group_module_homomorphism r (Gv v) (M1,M2)
              ((\g. act1 (iv v g)),(\g. act2 (iv v g))) (u:X->Y)`
  (LABEL_TAC "pv") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "places" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) v)
                    ((topv:num->(A->A)topology) v)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [profinite_group] th)));
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I`;
          `krull_topology(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I`] THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I`;
          `krull_topology(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I`] THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "gmh" (MP_TAC o GEN_REWRITE_RULE I [group_module_homomorphism])
          THEN
      REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_homomorphism ((Gv:num->(A->A)group) v,
          galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I)
                     ((iv:num->(A->A)->A->A) v)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:K ring`; `W:num->bool`;
    `\v. group_continuous_cohomology ((Gv:num->(A->A)group) v)
           ((topv:num->(A->A)topology) v) (M1:X group#(K->X->X))
           (\g. (act1:(A->A)->X->X) ((iv:num->(A->A)->A->A) v g)) 2`;
    `\v. group_continuous_cohomology ((Gv:num->(A->A)group) v)
           ((topv:num->(A->A)topology) v) (M2:Y group#(K->Y->Y))
           (\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)) 2`;
    `\v. group_continuous_cohomology_map ((Gv:num->(A->A)group) v)
           ((topv:num->(A->A)topology) v) (M2:Y group#(K->Y->Y))
           (\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)) 2
           (u:X->Y)`]
   MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    MP_TAC(ISPECL
     [`r:K ring`; `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`;
      `M1:X group#(K->X->X)`;
      `\g. (act1:(A->A)->X->X) ((iv:num->(A->A)->A->A) v g)`;
      `M2:Y group#(K->Y->Y)`;
      `\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)`;
      `u:X->Y`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
    SPEC `v:num`) THEN
  MP_TAC(ISPECL
   [`r:K ring`; `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`;
    `M1:X group#(K->X->X)`;
    `\g. (act1:(A->A)->X->X) ((iv:num->(A->A)->A->A) v g)`;
    `M2:Y group#(K->Y->Y)`;
    `\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) v g)`;
    `u:X->Y`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `v = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `trivial_group(FST(group_continuous_cohomology ((Gv:num->(A->A)group) 0)
        (discrete_topology(group_carrier(Gv 0))) (M2:Y group#(K->Y->Y))
        (\g. (act2:(A->A)->Y->Y) ((iv:num->(A->A)->A->A) 0 g)) 2))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO_ODD THEN
      EXISTS_TAC `r:K ring` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
       [USE_THEN "top0" (fun th ->
          REWRITE_TAC[GSYM(GEN_REWRITE_RULE I [I_THM] th)]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:K ring`; `M2:Y group#(K->Y->Y)`] CARD_MODULE_DIMENSION)
          THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      MP_TAC(ISPEC `r:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` (SUBST1_TAC o CONJUNCT2)) THEN
      REWRITE_TAC[ODD_EXP] THEN DISJ1_TAC THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `p:num` PRIME_ODD) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "top0" (fun th ->
      REWRITE_TAC[GSYM(GEN_REWRITE_RULE I [I_THM] th)]) THEN
    REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      let f = rand(rator(lhs w)) and fz1 = rand(rand(lhs w)) in
      let id1 = list_mk_icomb "group_id" [fz1] in
      let hom = snd(find (fun (_,th) -> is_comb(concl th) &&
                  rand(concl th) = f &&
                  (try fst(dest_const(fst(strip_comb(concl th)))) =
                       "module_homomorphism" with Failure _ -> false)) asl) in
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER hom) THEN REWRITE_TAC[];
        ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET;
                        IN_IMAGE] THEN EXISTS_TAC id1 THEN
        REWRITE_TAC[GROUP_ID; MATCH_MP GROUP_HOMOMORPHISM_OF_ID
          (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN hom)]]);
    ALL_TAC] THEN
  USE_THEN "pdq1" (STRIP_ASSUME_TAC o C MP
    (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
  USE_THEN "pdq2" (STRIP_ASSUME_TAC o C MP
    (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
  USE_THEN "ld1" (LABEL_TAC "iso1" o C MP
    (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
  USE_THEN "ld2" (LABEL_TAC "iso2" o C MP
    (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`)) o SPEC `v:num`) THEN
  SUBGOAL_THEN
   `group_module_homomorphism r ((Gv:num->(A->A)group) v)
      (dual_module r (M2:Y group#(K->Y->Y)),dual_module r (M1:X group#(K->X->
          X)))
      ((\g. hom_module_action (galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I) (M2:Y group#(K->Y->
          Y)) (act2:(A->A)->Y->Y) (\g. ring_mul (r:K ring) (ring_of_int r
          (cyclotomic_character (qb:A ring) p g))) ((iv:num->(A->A)->A->A) v
          g)),(\g. hom_module_action (galois_group(subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I) (M1:X group#(K->X->
          X)) (act1:(A->A)->X->X) (\g. ring_mul (r:K ring) (ring_of_int r
          (cyclotomic_character (qb:A ring) p g))) (iv v g)))
      (dual_module_map M1 (u:X->Y))`
  ASSUME_TAC THENL
   [USE_THEN "gmhd" (MP_TAC o GEN_REWRITE_RULE I [group_module_homomorphism])
       THEN
    REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_homomorphism ((Gv:num->(A->A)group) v,
        galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I)
                   ((iv:num->(A->A)->A->A) v)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:K ring`; `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`;
    `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`;
    `\g. hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I) (M2:Y group#(K->Y->Y))
        (act2:(A->A)->Y->Y) (\g. ring_mul (r:K ring) (ring_of_int r
        (cyclotomic_character (qb:A ring) p g))) ((iv:num->(A->A)->A->A) v g)`;
    `dual_module (r:K ring) (M1:X group#(K->X->X))`;
    `\g. hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I) (M1:X group#(K->X->X))
        (act1:(A->A)->X->X) (\g. ring_mul (r:K ring) (ring_of_int r
        (cyclotomic_character (qb:A ring) p g))) ((iv:num->(A->A)->A->A) v g)`;
    `dual_module_map (M1:X group#(K->X->X)) (u:X->Y)`; `0`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  W(fun (asl,w) ->
    let lab s = concl(snd(find (fun (l,_) -> l = s) asl)) in
    let dest_iso t = let l = snd(strip_comb t) in
                     let zz = dest_pair(el 1 l) in (fst zz, rand(snd zz), el 2
                         l) in
    let (z1,y1,d1) = dest_iso(lab "iso1") and (z2,y2,d2) = dest_iso(lab "iso2")
        in
    let f = rand(rator(lhs w)) in
    let g = list_mk_icomb "group_continuous_cohomology_map"
              (snd(strip_comb y1) @
               [`dual_module_map (M1:X group#(K->X->X)) (u:X->Y)`]) in
    MP_TAC(ISPECL [`r:K ring`; z1; z2; y1; y2; d1; d2; f; g]
      MODULE_DUALITY_TRANSPOSE_SURJECTIVE)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
      EXISTS_TAC `r:K ring` THEN CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th)));
        MATCH_MP_TAC FINITE_DUAL_MODULE THEN ASM_REWRITE_TAC[]]];
    USE_THEN "iso1" ACCEPT_TAC;
    USE_THEN "iso2" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:((num->A->A)->Y->K)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:K ring`; `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`;
      `dual_module (r:K ring) (M2:Y group#(K->Y->Y))`;
      `\g. hom_module_action (galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I) (M2:Y group#(K->Y->
          Y)) (act2:(A->A)->Y->Y) (\g. ring_mul (r:K ring) (ring_of_int r
          (cyclotomic_character (qb:A ring) p g))) ((iv:num->(A->A)->A->A) v
          g)`;
      `dual_module (r:K ring) (M1:X group#(K->X->X))`;
      `\g. hom_module_action (galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I) (M1:X group#(K->X->
          X)) (act1:(A->A)->X->X) (\g. ring_mul (r:K ring) (ring_of_int r
          (cyclotomic_character (qb:A ring) p g))) ((iv:num->(A->A)->A->A) v
          g)`;
      `dual_module_map (M1:X group#(K->X->X)) (u:X->Y)`;
      `y:((num->A->A)->Y->K)->bool`]
     GROUP_CONTINUOUS_COHOMOLOGY_MAP_0_INJECTIVE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`ph1:Y->K`; `ph2:Y->K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:K ring`; `M1:X group#(K->X->X)`; `M2:Y group#(K->Y->Y)`;
                   `u:X->Y`; `ph1:Y->K`; `ph2:Y->K`]
      DUAL_MODULE_MAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:((num->A->A)->X)->bool`;
                         `y:((num->A->A)->Y->K)->bool`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:((num->A->A)->Y->K)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th ->
        is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism"
         with Failure _ -> false) &&
        can (find_term (fun t -> try fst(dest_const t) = "dual_module_map"
                                 with Failure _ -> false)) (rand(concl th))))
                                     THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "nat" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]]);;

let DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE_COHOMOLOGY = prove
 (`!r G (top:H topology) (N:B group#(K->B->B)) (actn:H->B->B)
    (M:C group#(K->C->C)) (actm:H->C->C) tr (chi:H->K).
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top N actn /\ FINITE(group_carrier(FST N)) /\
        discrete_group_module r G top M actm /\ FINITE(group_carrier(FST M)) /\
        group_module_homomorphism r G (N,M) (actn,actm) tr /\
        IMAGE tr (group_carrier(FST N)) = group_carrier(FST M) /\
        group_homomorphism(G,unit_group r) chi /\
        open_in top {g | g IN group_carrier G /\ chi g = ring_1 r}
        ==> discrete_group_module r G top
              (subgroup_generated (FST N) (group_kernel (FST N,FST M) tr),SND N)
              actn /\
            FINITE(group_carrier(FST
              (subgroup_generated (FST N) (group_kernel (FST N,FST M) tr),
               SND N))) /\
            group_module_homomorphism r G
              ((subgroup_generated (FST N) (group_kernel (FST N,FST M) tr),
                SND N),N) (actn,actn) (\x:B. x) /\
            (!Hg (topH:L topology) rho n w.
                profinite_group Hg topH /\ group_homomorphism(Hg,G) rho /\
                continuous_map(topH,top) rho /\
                w IN group_carrier(FST(group_continuous_cohomology Hg topH
                       (subgroup_generated (FST N)
                          (group_kernel (FST N,FST M) tr),SND N)
                       (\h. actn(rho h)) n))
                ==> group_continuous_cohomology_map Hg topH M (\h. actm(rho h))
                    n
                      tr
                      (group_continuous_cohomology_map Hg topH N
                         (\h. actn(rho h)) n (\x:B. x) w) =
                    group_id(FST(group_continuous_cohomology Hg topH M
                                   (\h. actm(rho h)) n))) /\
            group_image
             (FST(group_continuous_cohomology G top (dual_module r M)
                    (hom_module_action G M actm (\g. ring_mul r (chi g))) 0),
              FST(group_continuous_cohomology G top (dual_module r N)
                    (hom_module_action G N actn (\g. ring_mul r (chi g))) 0))
             (group_continuous_cohomology_map G top (dual_module r N)
                (hom_module_action G N actn (\g. ring_mul r (chi g))) 0
                (dual_module_map N tr)) =
            group_kernel
             (FST(group_continuous_cohomology G top (dual_module r N)
                    (hom_module_action G N actn (\g. ring_mul r (chi g))) 0),
              FST(group_continuous_cohomology G top
                    (dual_module r
                      (subgroup_generated (FST N)
                         (group_kernel (FST N,FST M) tr),SND N))
                    (hom_module_action G
                      (subgroup_generated (FST N)
                         (group_kernel (FST N,FST M) tr),SND N)
                      actn (\g. ring_mul r (chi g))) 0))
             (group_continuous_cohomology_map G top
                (dual_module r
                  (subgroup_generated (FST N)
                     (group_kernel (FST N,FST M) tr),SND N))
                (hom_module_action G
                  (subgroup_generated (FST N)
                     (group_kernel (FST N,FST M) tr),SND N)
                  actn (\g. ring_mul r (chi g))) 0
                (dual_module_map
                  (subgroup_generated (FST N)
                     (group_kernel (FST N,FST M) tr),SND N) (\x:B. x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `G:H group`; `top:H topology`;
                 `N:B group#(K->B->B)`; `actn:H->B->B`;
                 `M:C group#(K->C->C)`; `actm:H->C->C`; `tr:B->C`]
    DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  ABBREV_TAC `Kn = (subgroup_generated (FST(N:B group#(K->B->B)))
                     (group_kernel (FST N,FST(M:C group#(K->C->C))) (tr:B->C)),
                    SND N)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(FST(Kn:B group#(K->B->B))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Kn" THEN REWRITE_TAC[FST] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(N:B group#(K->B->B)))` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (Kn:B group#(K->B->B)) /\ module r (N:B group#(K->B->B)) /\
    module r (M:C group#(K->C->C)) /\
    group_module r (G:H group) Kn actn /\ group_module r G N actn /\
    group_module r G M actm /\ topological_group G top`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module; profinite_group];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`Hg:L group`; `topH:L topology`; `rho:L->H`;
                         `n:num`; `w:((num->L)->B)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `topological_group (Hg:L group) (topH:L topology)`
    ASSUME_TAC THENL [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier Hg ==> (rho:L->H) g IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(Hg:L group,G:H group) rho` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:K ring`; `Hg:L group`; `topH:L topology`;
                   `Kn:B group#(K->B->B)`; `\h. (actn:H->B->B) ((rho:L->H) h)`;
                   `N:B group#(K->B->B)`; `\h. (actn:H->B->B) ((rho:L->H) h)`;
                   `M:C group#(K->C->C)`; `\h. (actm:H->C->C) ((rho:L->H) h)`;
                   `\x:B. x`; `tr:B->C`]
      GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `group_module_homomorphism r (G:H group)
          (Kn:B group#(K->B->B),N:B group#(K->B->B)) (actn,actn) (\x:B. x)` THEN
        REWRITE_TAC[group_module_homomorphism] THEN ASM_SIMP_TAC[];
        UNDISCH_TAC `group_module_homomorphism r (G:H group)
          (N:B group#(K->B->B),M:C group#(K->C->C)) (actn,actm) (tr:B->C)` THEN
        REWRITE_TAC[group_module_homomorphism] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; group_image; group_kernel; IN_IMAGE; IN_ELIM_THM]
        THEN
    DISCH_THEN(MP_TAC o SPEC
     `group_continuous_cohomology_map (Hg:L group) (topH:L topology)
        (N:B group#(K->B->B)) (\h. (actn:H->B->B) ((rho:L->H) h)) n (\x:B. x)
        (w:((num->L)->B)->bool)`) THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
    EXISTS_TAC `w:((num->L)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `Kn:B group#(K->B->B)`; `N:B group#(K->B->B)`;
                 `M:C group#(K->C->C)`; `\x:B. x`; `tr:B->C`]
    DUAL_MODULE_SHORT_EXACT) THEN
  ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `G:H group`; `top:H topology`;
                 `dual_module r (M:C group#(K->C->C))`;
                 `hom_module_action (G:H group) (M:C group#(K->C->C)) actm
                    (\g. ring_mul r ((chi:H->K) g))`;
                 `dual_module r (N:B group#(K->B->B))`;
                 `hom_module_action (G:H group) (N:B group#(K->B->B)) actn
                    (\g. ring_mul r ((chi:H->K) g))`;
                 `dual_module r (Kn:B group#(K->B->B))`;
                 `hom_module_action (G:H group) (Kn:B group#(K->B->B)) actn
                    (\g. ring_mul r ((chi:H->K) g))`;
                 `dual_module_map (N:B group#(K->B->B)) (tr:B->C)`;
                 `dual_module_map (Kn:B group#(K->B->B)) (\x:B. x)`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_TWIST THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_TWIST THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_TWIST THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
  SIMP_TAC[MODULE_EXACTNESS_GEN; FST]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
    (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
    (c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
    (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
    (r:K ring) rt lgm invf (M:X group#(K->X->X)) act.
        prime p /\ ~(p = 2) /\
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
        (!P. P IN SI <=>
             ?q. q IN W /\ ~(q = 0) /\
                 P = ideal_generated
                       (ring_of_integers(subfield_generated qb {}))
                       {ring_of_num qb q}) /\
        (!q. q IN W /\ ~(q = 0)
             ==> valuation_lies_over qb (V q,Mv q) q /\
                 Gv q = decomposition_group
                          (subfield_generated qb {},qb) I
                          (Mv q INTER ring_carrier(ring_of_integers qb)) /\
                 topv q = subtopology
                           (krull_topology
                             (subfield_generated qb {},qb) I)
                           (group_carrier(Gv q))) /\
        (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb)
                                     I SI
                           then f x else x)) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        discrete_group_module r
          (galois_group(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I SI)) I) M act /\
        FINITE(group_carrier(FST M)) /\
        0 IN W /\
        ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
            I) /\
        group_mul (galois_group(subfield_generated qb {},qb) I) ccj
            ccj = group_id (galois_group(subfield_generated qb {},qb)
            I) /\
        ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I))
            /\
        Gv 0 = subgroup_generated (galois_group(subfield_generated qb {},qb) I) {ccj} /\
        topv 0 = discrete_topology(group_carrier(Gv 0))
        ==> module_exactness r (group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act 2,
            product_module W (\v. group_continuous_cohomology (Gv v) (topv v) M
            (\g. act(iv v g)) 2),dual_module r (group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (dual_module r M)
            (hom_module_action (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act (\g.
            ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0))
            ((\x. RESTRICTION W (\v. group_continuous_compatible_cohomology_map
            (Gv v) (topv v) M (\g. act(iv v g)) 2 (iv v) (\x. x) x)),(\z.
            RESTRICTION (group_carrier(FST(group_continuous_cohomology
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) (krull_topology(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) (dual_module r M)
            (hom_module_action (galois_group(subfield_generated qb {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act (\g.
            ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0)))
            (\d. ring_sum r {q | q IN W /\ ~(q = 0)} (\q. invf q
            (group_continuous_cup_product (galois_group(padic_number_field q,c
            q) (hq q)) (krull_topology(padic_number_field q,c q) (hq q))
            (ring_additive_group r,ring_mul r) (\g a. ring_mul r (ring_of_int r
            (cyclotomic_character (c q) p g)) a) (hom_module_action
            (galois_group(padic_number_field q,c q) (hq q)) M (\t. act(iv q
            (local_galois_to_global (qb,c q) (j q) t))) (\g a. ring_mul r
            (ring_of_int r (cyclotomic_character (c q) p g)) a)) (\(m:X) (f:X->
            K). f m) 2 0 (group_continuous_compatible_cohomology_map
            (galois_group(padic_number_field q,c q) (hq q))
            (krull_topology(padic_number_field q,c q) (hq q)) M (\t. act(iv q
            (local_galois_to_global (qb,c q) (j q) t))) 2
            (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
            (group_continuous_compatible_cohomology_map
            (galois_group(padic_number_field q,c q) (hq q))
            (krull_topology(padic_number_field q,c q) (hq q)) (dual_module r M)
            (hom_module_action (galois_group(padic_number_field q,c q) (hq q))
            M (\t. act(iv q (local_galois_to_global (qb,c q) (j q) t))) (\g a.
            ring_mul r (ring_of_int r (cyclotomic_character (c q) p g)) a)) 0
            (local_galois_to_global (qb,c q) (j q)) (\x. x)
            (group_continuous_compatible_cohomology_map (Gv q) (topv q)
            (dual_module r M) (\g. hom_module_action
            (galois_group(subfield_generated qb {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated qb {},
            qb) I SI)) I) M act (\g. ring_mul r (ring_of_int r
            (cyclotomic_character qb p g))) (iv q g)) 0 (iv q) (\x. x) d)))))))
            /\
            IMAGE (\z. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I)
                (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                M) (hom_module_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g)))) 0)))
                (\d. ring_sum r {q | q IN W /\ ~(q = 0)} (\q. invf q
                (group_continuous_cup_product (galois_group(padic_number_field
                q,c q) (hq q)) (krull_topology(padic_number_field q,c q) (hq
                q)) (ring_additive_group r,ring_mul r) (\g a. ring_mul r
                (ring_of_int r (cyclotomic_character (c q) p g)) a)
                (hom_module_action (galois_group(padic_number_field q,c q) (hq
                q)) M (\t. act(iv q (local_galois_to_global (qb,c q) (j q) t)))
                (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c q) p
                g)) a)) (\(m:X) (f:X->K). f m) 2 0
                (group_continuous_compatible_cohomology_map
                (galois_group(padic_number_field q,c q) (hq q))
                (krull_topology(padic_number_field q,c q) (hq q)) M (\t. act(iv
                q (local_galois_to_global (qb,c q) (j q) t))) 2
                (local_galois_to_global (qb,c q) (j q)) (\x. x) (z q))
                (group_continuous_compatible_cohomology_map
                (galois_group(padic_number_field q,c q) (hq q))
                (krull_topology(padic_number_field q,c q) (hq q)) (dual_module
                r M) (hom_module_action (galois_group(padic_number_field q,c q)
                (hq q)) M (\t. act(iv q (local_galois_to_global (qb,c q) (j q)
                t))) (\g a. ring_mul r (ring_of_int r (cyclotomic_character (c
                q) p g)) a)) 0 (local_galois_to_global (qb,c q) (j q)) (\x. x)
                (group_continuous_compatible_cohomology_map (Gv q) (topv q)
                (dual_module r M) (\g. hom_module_action
                (galois_group(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g))) (iv q
                g)) 0 (iv q) (\x. x) d)))))) (group_carrier(FST(product_module
                W (\v. group_continuous_cohomology (Gv v) (topv v) M (\g.
                act(iv v g)) 2)))) = group_carrier(FST(dual_module r
                (group_continuous_cohomology (galois_group(subfield_generated
                qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},
                qb) I SI)) I) (krull_topology(subfield_generated qb {},
                subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) (dual_module r
                M) (hom_module_action (galois_group(subfield_generated qb
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I SI)) I) M act (\g.
                ring_mul r (ring_of_int r (cyclotomic_character qb p g))))
                0)))`,
  let vl_unI th = try GEN_REWRITE_RULE I [I_THM] th with Failure _ -> th in
  let vl_I th = GEN_REWRITE_RULE I [GSYM I_THM] th in
  let vl_lab s asl = vl_unI(snd(find (fun (l,_) -> l = s) asl)) in
  let vl_is c tm = try fst(dest_const(fst(strip_comb tm))) = c
                   with Failure _ -> false in
  let vl_find p asl = snd(find (fun (_,th) -> p (concl th)) asl) in
  let vl_carrier x = list_mk_icomb "group_carrier" [list_mk_icomb "FST" [x]] in
  let COHMOD_TAC =
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[] in
  let PVMOD_TAC =
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN X_GEN_TAC `v:num` THEN DISCH_TAC
        THEN
    REWRITE_TAC[] THEN
    USE_THEN "places" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I`;
        `krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated
        qb {},qb) I SI)) I`] THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [profinite_group] th))) in
  let COHMAP_HOM_TAC = W(fun (asl,w) ->
    let wa = snd(strip_comb w) in
    let f = el 2 wa and src = fst(dest_pair(el 1 wa)) in
    let fa = snd(strip_comb f) and sa = snd(strip_comb src) in
    MP_TAC(ISPECL [el 0 wa; el 0 fa; el 1 fa; el 2 sa; el 3 sa; el 2 fa; el 3
        fa;
                   el 5 fa; el 4 fa] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let grb = end_itlist CONJ (fst(chop_list 19 cs)) in
    let gmM = CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] (el 17 cs))
        in
    let modM = CONJUNCT1(GEN_REWRITE_RULE I [group_module] gmM) in
    LABEL_TAC "grb" (vl_I grb) THEN
    MAP_EVERY (fun i -> ASSUME_TAC (el i cs))
      [0;1;2;3;4;5;6;7;11;12;13;14;15;17;18;19;20;21;22] THEN
    LABEL_TAC "SI" (vl_I (el 8 cs)) THEN LABEL_TAC "place" (vl_I (el 9 cs))
        THEN
    LABEL_TAC "ivdef" (vl_I (el 10 cs)) THEN LABEL_TAC "dataA" (vl_I (el 16
        cs)) THEN
    LABEL_TAC "gv0" (vl_I (el 23 cs)) THEN LABEL_TAC "top0" (vl_I (el 24 cs))
        THEN
    ASSUME_TAC gmM THEN ASSUME_TAC modM) THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated qb {}))
      {ring_of_num (qb:A ring) p} IN SI`
  ASSUME_TAC THENL
   [USE_THEN "SI" (fun th -> REWRITE_TAC[vl_unI th]) THEN EXISTS_TAC `p:num`
       THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let pc = CONJUNCTS(MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA
                         (vl_lab "grb" asl)) in
    ASSUME_TAC (el 0 pc) THEN ASSUME_TAC (el 1 pc) THEN ASSUME_TAC (el 2 pc))
        THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `r:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `r:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_MODULE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC)]
       THEN
  W(fun (asl,w) ->
    let fv = itlist (union o frees o concl o snd) asl (frees w) in
    let var s = find (fun v -> fst(dest_var v) = s) fv in
    let vs = map var
        ["p";"qb";"W";"SI";"V";"Mv";"ccj";"Gv";"topv";"iv";"c";"hq";
                      "j";"e";"r";"M";"rt";"lgm";"invf"] in
    let r5a = ISPECL vs
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_LOCAL_EXACTNESS in
    let ant = lhand(concl r5a) in
    let r4tm = lhand ant in
    let avail = map (vl_unI o snd) asl in
    let place = vl_lab "place" asl and dataA = vl_lab "dataA" asl in
    let pr c = try find (fun th -> aconv (concl th) c) avail
               with Failure _ -> TAC_PROOF(([],c), SMT_TAC[place; dataA]) in
    let r4h = end_itlist CONJ (map pr (conjuncts r4tm)) in
    let gn = end_itlist CONJ (fst(chop_list 17 (CONJUNCTS(vl_lab "grb" asl))))
        in
    let r5ind = MP r5a (CONJ r4h gn) in
    let fc = CONJUNCTS(MATCH_MP
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_SETTING r4h) in
    LABEL_TAC "r5ind" (vl_I r5ind) THEN
    ASSUME_TAC (el 0 fc) THEN ASSUME_TAC (el 1 fc) THEN ASSUME_TAC (el 2 fc)
        THEN
    LABEL_TAC "places" (el 3 fc)) THEN
  W(fun (asl,w) ->
    let sg = concl(vl_find (fun c -> vl_is "subgroup_of" c) asl) in
    let h = lhand sg and gs = rand sg in
    let ts = lhand(concl(vl_find (fun c -> vl_is "open_in" c && rand c = h)
        asl)) in
    MP_TAC(ISPECL [`r:K ring`; gs; `M:X group#(K->X->X)`; `act:(A->A)->X->X`; h]
      GROUP_COINDUCED_TRACE_SURJECTIVE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
      EXISTS_TAC ts THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [gs; h; `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
      GROUP_COINDUCED_TRIVIAL_ACTION) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun eq ->
        REWRITE_TAC[eq])] THEN
    DISCH_THEN(X_CHOOSE_THEN `tr:((A->A)->X)->X`
      (CONJUNCTS_THEN2 (LABEL_TAC "gmhtr") (LABEL_TAC "tronto")))) THEN
  W(fun (asl,w) ->
    let gmh = vl_lab "gmhtr" asl in
    let args = snd(strip_comb(concl gmh)) in
    let (ind,m) = dest_pair(el 2 args) and tr = el 4 args in
    let imtm = mk_eq(list_mk_icomb "IMAGE" [tr; vl_carrier ind], vl_carrier m)
        in
    SUBGOAL_THEN imtm (LABEL_TAC "trim") THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
          (CONJUNCT1(GEN_REWRITE_RULE I [group_module_homomorphism] gmh))) THEN
        REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN
        USE_THEN "tronto" (fun th -> MESON_TAC[th])];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let gmh = vl_lab "gmhtr" asl in
    let args = snd(strip_comb(concl gmh)) in
    let r = el 0 args and gs = el 1 args in
    let (ind,m) = dest_pair(el 2 args) and (coact,act) = dest_pair(el 3 args)
    and tr = el 4 args in
    let ts = rand(concl(vl_find (fun c -> vl_is "profinite_group" c && lhand c
        = gs) asl)) in
    let chi = `\g. ring_of_int (r:K ring) (cyclotomic_character (qb:A ring) p
        g)` in
    let lem = CONV_RULE (DEPTH_CONV BETA_CONV)
      (ISPECL [r; gs; ts; ind; coact; m; act; tr; chi]
         DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE_COHOMOLOGY) in
    SUBGOAL_THEN (lhand(concl lem)) (fun ath ->
      let c = CONJUNCTS(MP lem ath) in
      ASSUME_TAC (el 0 c) THEN ASSUME_TAC (el 1 c) THEN
      LABEL_TAC "gmhK" (el 2 c) THEN LABEL_TAC "seq2" (vl_I (el 3 c)) THEN
      LABEL_TAC "seq3" (vl_I (el 4 c))) THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  W(fun (asl,w) ->
    let sh = fst(chop_list 17 (CONJUNCTS(vl_lab "grb" asl))) in
    let gmhtr = vl_lab "gmhtr" asl and gmhK = vl_lab "gmhK" asl in
    let ta = snd(strip_comb(concl gmhtr)) in
    let gs = el 1 ta in
    let (ind,m) = dest_pair(el 2 ta) in
    let (kk,_) = dest_pair(el 2 (snd(strip_comb(concl gmhK)))) in
    let disc x = vl_find (fun c -> vl_is "discrete_group_module" c &&
      el 1 (snd(strip_comb c)) = gs && el 3 (snd(strip_comb c)) = x) asl in
    let fin x = vl_find (fun c -> vl_is "FINITE" c && rand c = vl_carrier x)
        asl in
    let places = vl_lab "places" asl in
    let size = vl_find (fun c -> vl_is "HAS_SIZE" c) asl in
    let lc l = end_itlist CONJ l in
    let natT = MATCH_MP
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_NATURAL
      (lc (sh @ [disc ind; fin ind; disc m; fin m; gmhtr; places])) in
    let natI = MATCH_MP
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_NATURAL
      (lc (sh @ [disc kk; fin kk; disc ind; fin ind; gmhK; places])) in
    let surj = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_SURJECTIVE
      (lc (sh @ [disc ind; fin ind; disc m; fin m; gmhtr; places;
                               vl_lab "trim" asl; size; vl_lab "top0" asl])) in
    let grbM = vl_lab "grb" asl in
    let grbK = lc (sh @ [disc kk; fin kk]) and grbI = lc (sh @ [disc ind; fin
        ind]) in
    let ontoM = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_ONTO
                  grbM in
    let ontoK = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_ONTO
                  grbK in
    let resz = MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_FUNCTIONALS_RES
        grbM in
    let pdK = CONJUNCTS(MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA
        grbK)
    and pdI = CONJUNCTS(MATCH_MP GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_DATA
        grbI) in
    let gmK = CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] (disc kk))
    and gmI = CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] (disc ind))
        in
    LABEL_TAC "natT" (vl_I natT) THEN LABEL_TAC "natI" (vl_I natI) THEN
    LABEL_TAC "surj" (vl_I surj) THEN LABEL_TAC "ontoM" (vl_I ontoM) THEN
    LABEL_TAC "ontoK" (vl_I ontoK) THEN LABEL_TAC "resz" (vl_I resz) THEN
    ASSUME_TAC (el 2 pdK) THEN ASSUME_TAC (el 2 pdI) THEN
    ASSUME_TAC gmK THEN ASSUME_TAC gmI THEN
    ASSUME_TAC (CONJUNCT1(GEN_REWRITE_RULE I [group_module] gmK)) THEN
    ASSUME_TAC (CONJUNCT1(GEN_REWRITE_RULE I [group_module] gmI))) THEN
  W(fun (asl,w) ->
    let gmhtr = vl_lab "gmhtr" asl and gmhK = vl_lab "gmhK" asl in
    let gmd th = W(fun (asl',w') ->
      let a = snd(strip_comb(concl th)) in
      let (x,y) = dest_pair(el 2 a) and (ax,ay) = dest_pair(el 3 a) in
      let gx = vl_find (fun c -> vl_is "group_module" c && el 2 (snd(strip_comb
          c)) = x &&
                                  el 1 (snd(strip_comb c)) = el 1 a) asl'
      and gy = vl_find (fun c -> vl_is "group_module" c && el 2 (snd(strip_comb
          c)) = y &&
                                  el 1 (snd(strip_comb c)) = el 1 a) asl' in
      let d = ISPECL [el 0 a; el 1 a; x; y; ax; ay;
                      `\g. ring_mul (r:K ring) (ring_of_int r
                          (cyclotomic_character (qb:A ring) p g))`;
                      el 4 a] GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP in
      ASSUME_TAC (MP d (CONJ gx (CONJ gy th)))) in
    gmd gmhtr THEN gmd gmhK) THEN
  W(fun (asl,w) ->
    let ea = snd(strip_comb(lhand w)) in
    let r = el 0 ea in
    let (hm,pr) = dest_pair(el 1 ea) in
    let (pm,_) = dest_pair pr in
    let (resm,_) = dest_pair(el 2 ea) in
    SUBGOAL_THEN (list_mk_icomb "module_homomorphism" [r; mk_pair(hm,pm); resm])
      (LABEL_TAC "resMhom") THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "places" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
        SPEC `v:num`) THEN
      MP_TAC(ISPECL [`r:K ring`; `galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I`;
          `krull_topology(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside (subfield_generated
          qb {},qb) I SI)) I`; `(Gv:num->(A->A)group) v`;
                     `(topv:num->(A->A)topology) v`; `M:X group#(K->X->X)`;
                     `act:(A->A)->X->X`; `M:X group#(K->X->X)`;
                     `\g. (act:(A->A)->X->X) ((iv:num->(A->A)->A->A) v g)`;
                     `(iv:num->(A->A)->A->A) v`; `\x:X. x`; `2`]
        GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
        MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I`;
            `krull_topology(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I`] THEN
            REWRITE_TAC[ETA_AX] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [profinite_group] th)));
        SIMP_TAC[]];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let ea = snd(strip_comb(lhand w)) in
    let r = el 0 ea in
    let (hm,pr) = dest_pair(el 1 ea) in
    let (pm,dqm) = dest_pair pr in
    let qm = rand dqm in
    let (resm,fm) = dest_pair(el 2 ea) in
    let ex = CONJUNCT1(vl_lab "r5ind" asl) in
    let ia = snd(strip_comb(concl ex)) in
    let (hi,pr2) = dest_pair(el 1 ia) in
    let (pi,dqi) = dest_pair pr2 in
    let qi = rand dqi in
    let (resi,fi) = dest_pair(el 2 ia) in
    let ka = snd(strip_comb(concl(CONJUNCT1(vl_lab "ontoK" asl)))) in
    let (pk,dqk) = dest_pair(el 1 ka) in
    let qk = rand dqk and fk = el 2 ka in
    let nt = CONJUNCTS(vl_lab "natT" asl) and ni = CONJUNCTS(vl_lab "natI" asl)
        in
    let pvf th = el 2 (snd(strip_comb(concl th))) in
    let trp = pvf (el 0 nt) and ip = pvf (el 0 ni) in
    let coh2 th = rator(rand(lhs(rand(snd(strip_forall(concl th)))))) in
    let coh0 th = rator(rand(rhs(rand(snd(strip_forall(concl th)))))) in
    let trh = coh2 (el 1 nt) and trd = coh0 (el 3 nt) and idd = coh0 (el 3 ni)
        in
    MP_TAC(ISPECL [r; hi; pi; qi; hm; pm; qm; pk; qk; resi; fi; resm; fm; fk;
                   trh; trp; ip; trd; idd] MODULE_EXACTNESS_DIAGRAM_CHASE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      COHMOD_TAC; PVMOD_TAC; COHMOD_TAC; COHMOD_TAC; PVMOD_TAC; COHMOD_TAC;
      PVMOD_TAC; COHMOD_TAC;
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN CONJ_TAC THENL
       [COHMOD_TAC;
        MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
        EXISTS_TAC `r:K ring` THEN CONJ_TAC THENL
         [FIRST_ASSUM(fun th ->
            ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module]
                th)));
          MATCH_MP_TAC FINITE_DUAL_MODULE THEN ASM_REWRITE_TAC[]]];
      USE_THEN "r5ind" (fun th -> ACCEPT_TAC(CONJUNCT1(REWRITE_RULE
        [MODULE_EXACTNESS_GEN] (CONJUNCT1(vl_unI th)))));
      USE_THEN "r5ind" (fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE
        [MODULE_EXACTNESS_GEN] (CONJUNCT1(vl_unI th))))));
      USE_THEN "resMhom" ACCEPT_TAC;
      USE_THEN "ontoM" (ACCEPT_TAC o CONJUNCT1 o vl_unI);
      USE_THEN "ontoK" (ACCEPT_TAC o CONJUNCT1 o vl_unI);
      COHMAP_HOM_TAC;
      USE_THEN "natT" (ACCEPT_TAC o CONJUNCT1 o vl_unI);
      USE_THEN "natI" (ACCEPT_TAC o CONJUNCT1 o vl_unI);
      COHMAP_HOM_TAC;
      COHMAP_HOM_TAC;
      USE_THEN "r5ind" (fun th -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE
        [MODULE_EXACTNESS_GEN] (CONJUNCT1(vl_unI th))))));
      USE_THEN "ontoK" (ACCEPT_TAC o CONJUNCT2 o vl_unI);
      USE_THEN "surj" (ACCEPT_TAC o vl_unI);
      USE_THEN "natT" (fun th -> MP_TAC(el 1 (CONJUNCTS(vl_unI th)))) THEN
      SMT_TAC[];
      USE_THEN "natT" (fun th -> ACCEPT_TAC(el 3 (CONJUNCTS(vl_unI th))));
      USE_THEN "natI" (fun th -> ACCEPT_TAC(el 3 (CONJUNCTS(vl_unI th))));
      GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
      ONCE_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:num` THEN
      REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "places" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
        SPEC `v:num`) THEN
      USE_THEN "seq2" (MATCH_MP_TAC o vl_unI) THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> vl_is "IN" (concl th) &&
        (try fst(dest_var(lhand(concl th))) = "w" with Failure _ -> false)))
            THEN
      REWRITE_TAC[product_module; PRODUCT_GROUP; FST; cartesian_product;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      W(fun (asl,w) -> let ev = fst(dest_forall w) in
        X_GEN_TAC ev THEN STRIP_TAC THEN
        USE_THEN "seq3" (MP_TAC o SPEC ev o GEN_REWRITE_RULE I [EXTENSION] o
          vl_unI) THEN
        GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV o RAND_CONV)
          [group_image; group_kernel] THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        SMT_TAC[])];
    DISCH_THEN(LABEL_TAC "chase")] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "resMhom" ACCEPT_TAC;
    USE_THEN "ontoM" (ACCEPT_TAC o CONJUNCT1 o vl_unI);
    GEN_REWRITE_TAC I [EXTENSION] THEN GEN_TAC THEN
    GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [group_image; group_kernel] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [USE_THEN "resMhom" (fun th ->
          MATCH_MP_TAC(BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)))
              THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "resz" (MATCH_MP_TAC o BETA_RULE o vl_unI) THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th -> USE_THEN "chase" (fun ch ->
        MP_TAC(MP (BETA_RULE(SPEC (lhand(concl(CONJUNCT1 th))) ch)) th))) THEN
      SMT_TAC[]];
    USE_THEN "ontoM" (ACCEPT_TAC o CONJUNCT2 o vl_unI)]);;
