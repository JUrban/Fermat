(* ========================================================================= *)
(* Velu's quotient by a cyclic subgroup commutes with reduction.             *)
(*                                                                           *)
(* For a curve E with a good model at a valuation ring v of an               *)
(* algebraically closed field, residue ring identified with an               *)
(* algebraically closed field k by an isomorphism e, and a point q whose     *)
(* order n is not in the maximal ideal: Velu's curve ec_velu E <q> has       *)
(* coefficients in v and unit discriminant, its reduction is Velu's curve    *)
(* of the reduced curve by the reduced group, and Velu's map ec_velu_map     *)
(* commutes with the reductions (EC_VELU_CYCLIC_VREDUCE).                    *)
(*                                                                           *)
(* The proof: Velu's quotient by a finite subgroup whose order is not in     *)
(* the maximal ideal commutes with reduction (VELU_VREDUCE of                *)
(* FLT/velu_reduction.ml); at the multiples of q this is the                 *)
(* statement over the residue ring, since reduction is a homomorphism and    *)
(* the reduction of q has the order of q. Velu's curve and Velu's map        *)
(* commute with an isomorphism of fields (VELU_CURVE_MONOMORPHISM,           *)
(* VELU_MAP_MONOMORPHISM of Elliptic/veluquot.ml), which carries them to     *)
(* k. Also: a good model can be changed by a lift of a change of variables   *)
(* over k (EC_GOOD_MODEL_LIFT_COV), so that its reduction is a given         *)
(* curve.                                                                    *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* lines; the interface is restored at the end.                              *)
(* ========================================================================= *)

let mg_x0moduli_velured_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_red.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/ecvredorder.ml";;
type_invention_error := false;;
needs "FLT/velu_reduction.ml";;

let mg_x0moduli_velured_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Velu's quotient by a cyclic group commutes with reduction: the curve,     *)
(* its discriminant, and the map.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_CYCLIC_VREDUCE = prove
 (`!(k:A ring) (l:B ring) v m e a1 a2 a3 a4 a6 q n.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated l v) (ec_disc (l,a1,a2,a3,a4,a6)) /\
        q IN ec_points (l,a1,a2,a3,a4,a6) /\
        group_element_order (ec_group (l,a1,a2,a3,a4,a6)) q = n /\
        ~(ring_of_num l n IN m)
        ==> ?c1 c2 c3 c4 c6.
              (c1 IN v /\ c2 IN v /\ c3 IN v /\ c4 IN v /\ c6 IN v) /\
              ec_velu (l,a1,a2,a3,a4,a6)
               (group_carrier
                 (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) {q})) =
              (l,c1,c2,c3,c4,c6) /\
              ring_unit (subring_generated l v)
               (ec_disc (l,c1,c2,c3,c4,c6)) /\
              group_element_order
               (ec_group
                 (k,e (ring_coset (subring_generated l v) m a1),
                    e (ring_coset (subring_generated l v) m a2),
                    e (ring_coset (subring_generated l v) m a3),
                    e (ring_coset (subring_generated l v) m a4),
                    e (ring_coset (subring_generated l v) m a6)))
               (ec_map e (ec_vreduce l v m q)) = n /\
              ec_velu
               (k,e (ring_coset (subring_generated l v) m a1),
                  e (ring_coset (subring_generated l v) m a2),
                  e (ring_coset (subring_generated l v) m a3),
                  e (ring_coset (subring_generated l v) m a4),
                  e (ring_coset (subring_generated l v) m a6))
               (group_carrier
                 (subgroup_generated
                   (ec_group
                     (k,e (ring_coset (subring_generated l v) m a1),
                        e (ring_coset (subring_generated l v) m a2),
                        e (ring_coset (subring_generated l v) m a3),
                        e (ring_coset (subring_generated l v) m a4),
                        e (ring_coset (subring_generated l v) m a6)))
                   {ec_map e (ec_vreduce l v m q)})) =
              (k,e (ring_coset (subring_generated l v) m c1),
                 e (ring_coset (subring_generated l v) m c2),
                 e (ring_coset (subring_generated l v) m c3),
                 e (ring_coset (subring_generated l v) m c4),
                 e (ring_coset (subring_generated l v) m c6)) /\
              !P. P IN ec_points (l,a1,a2,a3,a4,a6)
                  ==> ec_map e
                       (ec_vreduce l v m
                         (ec_velu_map (l,a1,a2,a3,a4,a6)
                           (group_carrier
                             (subgroup_generated
                               (ec_group (l,a1,a2,a3,a4,a6)) {q})) P)) =
                      ec_velu_map
                       (k,e (ring_coset (subring_generated l v) m a1),
                          e (ring_coset (subring_generated l v) m a2),
                          e (ring_coset (subring_generated l v) m a3),
                          e (ring_coset (subring_generated l v) m a4),
                          e (ring_coset (subring_generated l v) m a6))
                       (group_carrier
                         (subgroup_generated
                           (ec_group
                             (k,e (ring_coset (subring_generated l v) m a1),
                                e (ring_coset (subring_generated l v) m a2),
                                e (ring_coset (subring_generated l v) m a3),
                                e (ring_coset (subring_generated l v) m a4),
                                e (ring_coset (subring_generated l v) m a6)))
                           {ec_map e (ec_vreduce l v m q)}))
                       (ec_map e (ec_vreduce l v m P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (quotient_ring (subring_generated l v) m,k)
     (e:(B->bool)->A) /\
    ring_monomorphism (quotient_ring (subring_generated l v) m,k) e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                 RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `(q:(B#B)option) IN group_carrier (ec_group (l,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num (l:B ring) n IN m)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `n:num`; `q:(B#B)option`] EC_VREDUCE_VALUATION_ORDER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`] EC_VREDUCE_VALUATION_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (l:B ring,a1,a2,a3,a4,a6)
        ==> ec_vreduce l v m P IN
            ec_points (quotient_ring (subring_generated l v) m,
                       ring_coset (subring_generated l v) m a1,
                       ring_coset (subring_generated l v) m a2,
                       ring_coset (subring_generated l v) m a3,
                       ring_coset (subring_generated l v) m a4,
                       ring_coset (subring_generated l v) m a6)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (ec_group (l:B ring,a1,a2,a3,a4,a6)) {q})
    subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
    FINITE
     (group_carrier
       (subgroup_generated (ec_group (l:B ring,a1,a2,a3,a4,a6)) {q})) /\
    CARD
     (group_carrier
       (subgroup_generated (ec_group (l:B ring,a1,a2,a3,a4,a6)) {q})) = n`
  MP_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER];
      DISCH_TAC THEN ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER]];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = group_carrier
         (subgroup_generated (ec_group (l:B ring,a1,a2,a3,a4,a6)) {q})` THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[ec_velu; PAIR_EQ] (ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `g:(B#B)option->bool`] VELU_VREDUCE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c4 = ec_velu_a4 (l:B ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `c6 = ec_velu_a6 (l:B ring,a1,a2,a3,a4,a6) g` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "red")))))) THEN
  SUBGOAL_THEN
   `IMAGE (ec_vreduce l v m) (g:(B#B)option->bool) =
    group_carrier
     (subgroup_generated
       (ec_group
         (quotient_ring (subring_generated (l:B ring) v) m,
          ring_coset (subring_generated l v) m a1,
          ring_coset (subring_generated l v) m a2,
          ring_coset (subring_generated l v) m a3,
          ring_coset (subring_generated l v) m a4,
          ring_coset (subring_generated l v) m a6))
       {ec_vreduce l v m q})`
  SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ec_group (l:B ring,a1,a2,a3,a4,a6)`;
      `ec_group
        (quotient_ring (subring_generated (l:B ring) v) m,
         ring_coset (subring_generated l v) m a1,
         ring_coset (subring_generated l v) m a2,
         ring_coset (subring_generated l v) m a3,
         ring_coset (subring_generated l v) m a4,
         ring_coset (subring_generated l v) m a6)`;
      `ec_vreduce (l:B ring) v m`; `{q:(B#B)option}`]
     SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m a1`;
    `ring_coset (subring_generated (l:B ring) v) m a2`;
    `ring_coset (subring_generated (l:B ring) v) m a3`;
    `ring_coset (subring_generated (l:B ring) v) m a4`;
    `ring_coset (subring_generated (l:B ring) v) m a6`]
   EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m a1`;
    `ring_coset (subring_generated (l:B ring) v) m a2`;
    `ring_coset (subring_generated (l:B ring) v) m a3`;
    `ring_coset (subring_generated (l:B ring) v) m a4`;
    `ring_coset (subring_generated (l:B ring) v) m a6`;
    `ec_vreduce l v m (q:(B#B)option)`] EC_MAP_GROUP_ELEMENT_ORDER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group
      (quotient_ring (subring_generated (l:B ring) v) m,
       ring_coset (subring_generated l v) m a1,
       ring_coset (subring_generated l v) m a2,
       ring_coset (subring_generated l v) m a3,
       ring_coset (subring_generated l v) m a4,
       ring_coset (subring_generated l v) m a6)`;
    `ec_group
      (k:A ring,
       (e:(B->bool)->A) (ring_coset (subring_generated l v) m a1),
       e (ring_coset (subring_generated l v) m a2),
       e (ring_coset (subring_generated l v) m a3),
       e (ring_coset (subring_generated l v) m a4),
       e (ring_coset (subring_generated l v) m a6))`;
    `ec_map (e:(B->bool)->A)`; `{ec_vreduce l v m (q:(B#B)option)}`]
   SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SING_SUBSET; EC_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[ec_velu; PAIR_EQ] (ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m a1`;
    `ring_coset (subring_generated (l:B ring) v) m a2`;
    `ring_coset (subring_generated (l:B ring) v) m a3`;
    `ring_coset (subring_generated (l:B ring) v) m a4`;
    `ring_coset (subring_generated (l:B ring) v) m a6`;
    `group_carrier
      (subgroup_generated
        (ec_group
          (quotient_ring (subring_generated (l:B ring) v) m,
           ring_coset (subring_generated l v) m a1,
           ring_coset (subring_generated l v) m a2,
           ring_coset (subring_generated l v) m a3,
           ring_coset (subring_generated l v) m a4,
           ring_coset (subring_generated l v) m a6))
        {ec_vreduce l v m q})`] VELU_CURVE_MONOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a1:B`; `a2:B`; `a3:B`; `c4:B`; `c6:B`] THEN
  ASM_REWRITE_TAC[ec_velu] THEN
  X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
  USE_THEN "red" (MP_TAC o SPEC `P:(B#B)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m a1`;
    `ring_coset (subring_generated (l:B ring) v) m a2`;
    `ring_coset (subring_generated (l:B ring) v) m a3`;
    `ring_coset (subring_generated (l:B ring) v) m a4`;
    `ring_coset (subring_generated (l:B ring) v) m a6`;
    `group_carrier
      (subgroup_generated
        (ec_group
          (quotient_ring (subring_generated (l:B ring) v) m,
           ring_coset (subring_generated l v) m a1,
           ring_coset (subring_generated l v) m a2,
           ring_coset (subring_generated l v) m a3,
           ring_coset (subring_generated l v) m a4,
           ring_coset (subring_generated l v) m a6))
        {ec_vreduce l v m q})`;
    `ec_vreduce l v m (P:(B#B)option)`] VELU_MAP_MONOMORPHISM) THEN
  ASM_SIMP_TAC[EC_GROUP; SUBGROUP_SUBGROUP_GENERATED;
               FINITE_CYCLIC_SUBGROUP_ORDER]);;

(* ------------------------------------------------------------------------- *)
(* A good model at a valuation ring whose residue ring is k through e, and a *)
(* change of variables gm                                                    *)
(* over k of its reduction: the lift of gm through the constants h changes   *)
(* the model into a good model whose reduction is the changed curve, and     *)
(* the reductions of points correspond by gm.                                *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODEL_LIFT_COV = prove
 (`!(k:A ring) (l:B ring) h v m e b1 b2 b3 b4 b6 gm a1 a2 a3 a4 a6.
        field k /\ ring_homomorphism (k,l) h /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        gm IN ec_covs k /\
        ec_cov (k,e (ring_coset (subring_generated l v) m b1),
                  e (ring_coset (subring_generated l v) m b2),
                  e (ring_coset (subring_generated l v) m b3),
                  e (ring_coset (subring_generated l v) m b4),
                  e (ring_coset (subring_generated l v) m b6)) gm =
        (k,a1,a2,a3,a4,a6)
        ==> ?w c1 c2 c3 c4 c6.
              w IN ec_covs l /\
              ec_cov (l,b1,b2,b3,b4,b6) w = (l,c1,c2,c3,c4,c6) /\
              (c1 IN v /\ c2 IN v /\ c3 IN v /\ c4 IN v /\ c6 IN v) /\
              ring_unit (subring_generated l v)
               (ec_disc (l,c1,c2,c3,c4,c6)) /\
              (e (ring_coset (subring_generated l v) m c1) = a1 /\
               e (ring_coset (subring_generated l v) m c2) = a2 /\
               e (ring_coset (subring_generated l v) m c3) = a3 /\
               e (ring_coset (subring_generated l v) m c4) = a4 /\
               e (ring_coset (subring_generated l v) m c6) = a6) /\
              !P. P IN ec_points (l,b1,b2,b3,b4,b6)
                  ==> ec_map e (ec_vreduce l v m (ec_cov_point l w P)) =
                      ec_cov_point k gm (ec_map e (ec_vreduce l v m P))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC
   [`u0:A`; `r0:A`; `s0:A`; `t0:A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (quotient_ring (subring_generated l v) m,k)
     (e:(B->bool)->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) u0 IN v /\ h r0 IN v /\ h s0 IN v /\ h t0 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) u0 = ring_0 l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u0:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated l v) ((h:A->B) u0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_INV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:(B->bool)->A)
     (ring_coset (subring_generated l v) m ((h:A->B) u0)) = u0 /\
    e (ring_coset (subring_generated l v) m (h r0)) = r0 /\
    e (ring_coset (subring_generated l v) m (h s0)) = s0 /\
    e (ring_coset (subring_generated l v) m (h t0)) = t0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u:B = h(u0:A)` THEN ABBREV_TAC `r:B = h(r0:A)` THEN
  ABBREV_TAC `s:B = h(s0:A)` THEN ABBREV_TAC `t:B = h(t0:A)` THEN
  SUBGOAL_THEN
   `ring_inv l (u:B) IN v /\ !i. ring_inv l (ring_pow l (u:B) i) IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit (subring_generated l v) (u:B)` THEN
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED];
      X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`subring_generated (l:B ring) v`; `u:B`; `i:num`]
        RING_UNIT_POW) THEN
      ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED;
                   RING_UNIT_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c1 c2 c3 c4 c6.
        ec_cov (l:B ring,b1,b2,b3,b4,b6) (u,r,s,t) = (l,c1,c2,c3,c4,c6) /\
        c1 IN v /\ c2 IN v /\ c3 IN v /\ c4 IN v /\ c6 IN v`
  MP_TAC THENL
   [REWRITE_TAC[ec_cov] THEN
    W(fun (asl,w) -> MAP_EVERY EXISTS_TAC
       (tl(striplist dest_pair (lhand(lhand(snd(strip_exists w))))))) THEN
    REWRITE_TAC[ring_div] THEN REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC IN_SUBRING_ADD ORELSE
            MATCH_MP_TAC IN_SUBRING_SUB ORELSE
            MATCH_MP_TAC IN_SUBRING_MUL ORELSE
            MATCH_MP_TAC IN_SUBRING_POW ORELSE
            MATCH_MP_TAC IN_SUBRING_NUM) THEN
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated l v) (ec_disc (l:B ring,c1,c2,c3,c4,c6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                   `u:B`; `r:B`; `s:B`; `t:B`] EC_COV_INVARIANTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_div l (ec_disc (l:B ring,b1,b2,b3,b4,b6)) (ring_pow l u 12) =
      ring_div (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
       (ring_pow (subring_generated l v) u 12)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div; CONJUNCT2 SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_INV_SUBRING_GENERATED_GEN THEN
      MP_TAC(ISPECL [`subring_generated (l:B ring) v`; `u:B`; `12`]
        RING_UNIT_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
      MATCH_MP_TAC RING_UNIT_DIV THEN ASM_SIMP_TAC[RING_UNIT_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
    `b6:B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`; `u:B`; `r:B`; `s:B`;
    `t:B`] EC_COV_POINT_VREDUCE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_EC_COVS]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vr"))) THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (l:B ring,b1,b2,b3,b4,b6)
        ==> ec_vreduce l v m P IN
            group_carrier
             (ec_group (quotient_ring (subring_generated l v) m,
                        ring_coset (subring_generated l v) m b1,
                        ring_coset (subring_generated l v) m b2,
                        ring_coset (subring_generated l v) m b3,
                        ring_coset (subring_generated l v) m b4,
                        ring_coset (subring_generated l v) m b6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
      `b6:B`] EC_VREDUCE_VALUATION_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(u:B,r:B,s:B,t:B)`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
  ASM_SIMP_TAC[IN_EC_COVS] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
      `e:(B->bool)->A`;
      `ring_coset (subring_generated (l:B ring) v) m b1`;
      `ring_coset (subring_generated (l:B ring) v) m b2`;
      `ring_coset (subring_generated (l:B ring) v) m b3`;
      `ring_coset (subring_generated (l:B ring) v) m b4`;
      `ring_coset (subring_generated (l:B ring) v) m b6`;
      `ring_coset (subring_generated (l:B ring) v) m u`;
      `ring_coset (subring_generated (l:B ring) v) m r`;
      `ring_coset (subring_generated (l:B ring) v) m s`;
      `ring_coset (subring_generated (l:B ring) v) m t`;
      `ring_coset (subring_generated (l:B ring) v) m c1`;
      `ring_coset (subring_generated (l:B ring) v) m c2`;
      `ring_coset (subring_generated (l:B ring) v) m c3`;
      `ring_coset (subring_generated (l:B ring) v) m c4`;
      `ring_coset (subring_generated (l:B ring) v) m c6`] WVF_COV_HOM) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    USE_THEN "vr" (MP_TAC o SPEC `P:(B#B)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
      `e:(B->bool)->A`;
      `ring_coset (subring_generated (l:B ring) v) m b1`;
      `ring_coset (subring_generated (l:B ring) v) m b2`;
      `ring_coset (subring_generated (l:B ring) v) m b3`;
      `ring_coset (subring_generated (l:B ring) v) m b4`;
      `ring_coset (subring_generated (l:B ring) v) m b6`;
      `ring_coset (subring_generated (l:B ring) v) m u`;
      `ring_coset (subring_generated (l:B ring) v) m r`;
      `ring_coset (subring_generated (l:B ring) v) m s`;
      `ring_coset (subring_generated (l:B ring) v) m t`;
      `ec_vreduce l v m (P:(B#B)option)`] EC_MAP_COV_POINT) THEN
    ASM_SIMP_TAC[]]);;

the_interface := mg_x0moduli_velured_saved_interface;;
type_invention_error := mg_x0moduli_velured_saved_tie;;
