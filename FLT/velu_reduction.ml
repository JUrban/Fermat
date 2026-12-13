(* ========================================================================= *)
(* Velu's quotient curve and its map under reduction at a valuation ring.    *)
(*                                                                           *)
(* Let v be a valuation ring of a field K with maximal ideal m, E a          *)
(* Weierstrass curve with coefficients in v and unit discriminant, and G a   *)
(* finite subgroup of E(K) whose order is not in m. Then the points of G     *)
(* have coordinates in v and reduction is one to one on G; the quotient      *)
(* E/G = ec_velu E G has coefficients in v and unit discriminant; its        *)
(* reduction is the quotient of the reduced curve by the reduced group; and  *)
(* the map phi_G = ec_velu_map E G commutes with reduction on all points     *)
(* (VELU_VREDUCE). So the invariant of E/G lies in v and reduces to the      *)
(* invariant of the quotient of the reduced curve (VELU_JINV_VREDUCE).       *)
(*                                                                           *)
(* Also: the discriminant and c4 over a subring, and a change of variables   *)
(* with coefficients in v commutes with reduction of points                  *)
(* (EC_COV_VREDUCE).                                                         *)
(* ========================================================================= *)

let velu_reduction_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/veluquot.ml";;
type_invention_error := false;;
needs "FLT/ecvredtors.ml";;
type_invention_error := false;;
needs "FLT/ecmodeleq.ml";;

let velu_reduction_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The discriminant and c4 over a subring, and their carrier.                *)
(* ------------------------------------------------------------------------- *)

let FKV_DC_SUB = prove
   (`!(k:A ring) s b1 b2 b3 b4 b6.
       ec_disc(subring_generated k s,b1,b2,b3,b4,b6) =
         ec_disc(k,b1,b2,b3,b4,b6) /\
       ec_c4(subring_generated k s,b1,b2,b3,b4,b6) = ec_c4(k,b1,b2,b3,b4,b6)`,
    REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8;
      CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
      RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED]);;

let FKV_DC_CARR = prove
   (`!(r:A ring) b1 b2 b3 b4 b6.
       b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
       b4 IN ring_carrier r /\ b6 IN ring_carrier r
       ==> ec_disc(r,b1,b2,b3,b4,b6) IN ring_carrier r /\
         ec_c4(r,b1,b2,b3,b4,b6) IN ring_carrier r`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* A change of variables with u, 1/u, r, s, t in v commutes with reduction   *)
(* of points (in the form of its inverse map on points).                     *)
(* ------------------------------------------------------------------------- *)

let EC_COV_VREDUCE =
  let UCV_HOM = prove
   (`!R S (h:A->B) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
       ring_homomorphism(R,S) h /\
       a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
       a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
       r IN ring_carrier R /\ s IN ring_carrier R /\ t IN ring_carrier R /\
       ring_unit R u /\
       ec_cov(R,a1,a2,a3,a4,a6) (u,r,s,t) = (R,b1,b2,b3,b4,b6)
       ==> ec_cov(S,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
           (S,h b1,h b2,h b3,h b4,h b6)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      let t = concl th in is_eq t && is_var(rand t) &&
      mem (fst(dest_var(rand t))) ["b1";"b2";"b3";"b4";"b6"]))) THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    FIRST_ASSUM(fun th -> let _ = MATCH_MP RING_HOMOMORPHISM_ADD th in
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th; RING_UNIT_POW] THEN
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      REWRITE_TAC[]))
  and UCV_DISC = prove
   (`!(k:A ring) v m b1 b2 b3 b4 b6.
       valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
       b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
       ~(ec_disc(quotient_ring (subring_generated k v) m,ring_coset
                (subring_generated k v) m b1,ring_coset (subring_generated k v)
                 m b2,ring_coset (subring_generated k v) m b3,ring_coset
                (subring_generated k v) m b4,ring_coset (subring_generated k v)
                 m b6) = ring_0(quotient_ring (subring_generated k v) m))
       ==> ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\ ring_inv k
         (ec_disc(k,b1,b2,b3,b4,b6)) IN v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASSUME_TAC(UNDISCH(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      RING_HOMOMORPHISM_RING_COSET)) THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `b1:A`; `b2:A`; `b3:A`;
                   `b4:A`; `b6:A`] FKV_DC_CARR) THEN
    ASM_REWRITE_TAC[FKV_DC_SUB] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                   `quotient_ring (subring_generated k (v:A->bool)) m`;
                   `ring_coset (subring_generated k (v:A->bool)) m`; `b1:A`;
                   `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[FKV_DC_SUB] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `~(ec_disc(k:A ring,b1,b2,b3,b4,b6) IN m)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (subring_generated k (v:A->bool))
                  (ec_disc(k,b1,b2,b3,b4,b6))`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
      UNDISCH_TAC `~(ec_disc(k:A ring,b1,b2,b3,b4,b6) IN m)` THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN MESON_TAC[])
  and UCV_SUB = prove
   (`!(k:A ring) v a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
       field k /\ v subring_of k /\
       u IN v /\ ring_inv k u IN v /\ ~(u = ring_0 k) /\
       ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
       ==> ec_cov(subring_generated k v,a1,a2,a3,a4,a6) (u,r,s,t) =
         (subring_generated k v,b1,b2,b3,b4,b6)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (subring_generated k (v:A->bool)) u`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
      ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. ring_unit (subring_generated k (v:A->bool))
                  (ring_pow k u n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL
                          [`subring_generated k (v:A->bool)`; `u:A`; `n:num`]
        RING_UNIT_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED]; ALL_TAC] THEN
    UNDISCH_TAC `ec_cov(k:A ring,a1,a2,a3,a4,a6) (u,r,s,t) =
                 (k,b1,b2,b3,b4,b6)` THEN
    REWRITE_TAC[ec_cov; ring_div; PAIR_EQ; CONJUNCT2 SUBRING_GENERATED;
      RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
      RING_OF_NUM_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[RING_INV_SUBRING_GENERATED_GEN]) in
  let UCV_RR = RING_RULE
   `ring_mul (k:A ring) u w = ring_1 k
    ==> x = ring_mul k (ring_pow k w 2)
             (ring_sub k (ring_add k (ring_mul k (ring_pow k u 2) x) r) r) /\
        y = ring_mul k (ring_pow k w 3)
             (ring_sub k (ring_sub k (ring_add k (ring_add k
               (ring_mul k (ring_pow k u 3) y)
               (ring_mul k s (ring_mul k (ring_pow k u 2) x))) t)
               (ring_mul k s (ring_mul k (ring_pow k u 2) x))) t)` in
  let UCV_PT = let SUBCL_TAC =
      REPEAT((MATCH_MP_TAC IN_SUBRING_MUL ORELSE MATCH_MP_TAC
              IN_SUBRING_ADD ORELSE
              MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC
                IN_SUBRING_POW) THEN
             ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) in
    prove
   (`!(k:A ring) v m u r s t P.
       valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
       u IN v /\ ring_inv k u IN v /\ ~(u = ring_0 k) /\
       r IN v /\ s IN v /\ t IN v /\
       (!x y. P = SOME(x,y) ==> x IN ring_carrier k /\ y IN ring_carrier k)
       ==> ec_vreduce k v m (ec_uncov_point k (u,r,s,t) P) =
           ec_uncov_point (quotient_ring (subring_generated k v) m)
             (ring_coset (subring_generated k v) m u,ring_coset
              (subring_generated k v) m r,ring_coset (subring_generated k v) m
              s,ring_coset (subring_generated k v) m t) (ec_vreduce k v m P)`,
    REPEAT GEN_TAC THEN SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[ec_uncov_point; ec_vreduce; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k u (ring_inv k u) = ring_1 (k:A ring)`
      ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ring_mul k (ring_pow k u 2) x) r IN v /\
      ring_add k (ring_add k (ring_mul k (ring_pow k u 3) y)
        (ring_mul k s (ring_mul k (ring_pow k u 2) x))) t IN v <=>
      (x:A) IN v /\ (y:A) IN v`
    SUBST1_TAC THENL
     [EQ_TAC THENL
       [STRIP_TAC THEN
        MP_TAC(INST [`ring_inv k (u:A)`,`w:A`] UCV_RR) THEN
        ASM_SIMP_TAC[RING_INV] THEN
        DISCH_THEN(fun th ->
          SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
           [ONCE_REWRITE_TAC[CONJUNCT1 th] THEN
            SUBCL_TAC;
            ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CONJUNCT2 th] THEN
            SUBCL_TAC]);
        STRIP_TAC THEN CONJ_TAC THEN SUBCL_TAC];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ec_uncov_point] THEN
    REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    SUBGOAL_THEN
     `(x:A) IN ring_carrier(subring_generated k v) /\ (y:A) IN
      ring_carrier(subring_generated k v) /\
      (u:A) IN ring_carrier(subring_generated k v) /\ (r:A) IN
        ring_carrier(subring_generated k v) /\
      (s:A) IN ring_carrier(subring_generated k v) /\ (t:A) IN
        ring_carrier(subring_generated k v)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k = ring_add(subring_generated k v) /\ ring_mul k =
      ring_mul(subring_generated k v) /\
      (!z n. ring_pow k z n = ring_pow (subring_generated k v) (z:A) n)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]; ALL_TAC] THEN
    ASSUME_TAC(UNDISCH(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      RING_HOMOMORPHISM_RING_COSET)) THEN
    FIRST_ASSUM(fun th -> let _ = MATCH_MP RING_HOMOMORPHISM_ADD th in
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th))) THEN
    REWRITE_TAC[]) in
  prove
   (`!(k:A ring) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
       valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
       a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
       b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
       ~(ec_disc(quotient_ring (subring_generated k v) m,ring_coset
                (subring_generated k v) m a1,ring_coset (subring_generated k v)
                 m a2,ring_coset (subring_generated k v) m a3,ring_coset
                (subring_generated k v) m a4,ring_coset (subring_generated k v)
                 m a6) = ring_0(quotient_ring (subring_generated k v) m)) /\
       ~(ec_disc(quotient_ring (subring_generated k v) m,ring_coset
                (subring_generated k v) m b1,ring_coset (subring_generated k v)
                 m b2,ring_coset (subring_generated k v) m b3,ring_coset
                (subring_generated k v) m b4,ring_coset (subring_generated k v)
                 m b6) = ring_0(quotient_ring (subring_generated k v) m)) /\
       u IN ring_carrier k /\ r IN ring_carrier k /\
       s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
       ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
       ==> u IN v /\ ring_inv k u IN v /\ r IN v /\ s IN v /\ t IN v /\
           ec_cov(subring_generated k v,a1,a2,a3,a4,a6) (u,r,s,t) =
             (subring_generated k v,b1,b2,b3,b4,b6) /\
           ec_cov(quotient_ring (subring_generated k v) m,ring_coset
                  (subring_generated k v) m a1,ring_coset
                  (subring_generated k v) m a2,ring_coset
                  (subring_generated k v) m a3,ring_coset
                  (subring_generated k v) m a4,ring_coset
                  (subring_generated k v) m a6)
             (ring_coset (subring_generated k v) m u,ring_coset
              (subring_generated k v) m r,ring_coset (subring_generated k v) m
              s,ring_coset (subring_generated k v) m t) =
             (quotient_ring (subring_generated k v) m,ring_coset
              (subring_generated k v) m b1,ring_coset (subring_generated k v) m
              b2,ring_coset (subring_generated k v) m b3,ring_coset
              (subring_generated k v) m b4,ring_coset
              (subring_generated k v) m b6) /\
           !P. P IN ec_points(k,b1,b2,b3,b4,b6)
               ==> ec_vreduce k v m (ec_uncov_point k (u,r,s,t) P) =
                   ec_uncov_point (quotient_ring (subring_generated k v) m)
                     (ring_coset (subring_generated k v) m u,ring_coset
                      (subring_generated k v) m r,ring_coset
                      (subring_generated k v) m s,ring_coset
                      (subring_generated k v) m t)
                     (ec_vreduce k v m P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] UCV_DISC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] UCV_DISC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`;
      `b4:A`; `b6:A`;
      `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INTEGRAL_OF_UNIT_DISC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_cov(subring_generated (k:A ring) v,a1,a2,a3,a4,
                         a6) (u,r,s,t) =
                  (subring_generated k v,b1,b2,b3,b4,b6)` ASSUME_TAC THENL
     [MATCH_MP_TAC UCV_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASSUME_TAC(UNDISCH(ISPECL [`subring_generated k (v:A->bool)`;
        `m:A->bool`] RING_HOMOMORPHISM_RING_COSET)) THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                     `quotient_ring (subring_generated k (v:A->bool)) m`;
                     `ring_coset (subring_generated k (v:A->bool)) m`;
        `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`;
        `b4:A`; `b6:A`;
        `u:A`; `r:A`; `s:A`; `t:A`] UCV_HOM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT]; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
      MATCH_MP_TAC UCV_PT THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `SOME(x:A,y:A) IN ec_points(k,b1,b2,b3,b4,b6)` THEN
      SIMP_TAC[IN; ec_points; ec_curve]]);;

(* ------------------------------------------------------------------------- *)
(* The points of a finite subgroup are torsion points of its order. So for   *)
(* a curve with good reduction at v and a finite subgroup G whose order is   *)
(* not in m: only O reduces to O, the points of G have coordinates in v,     *)
(* reduction is one to one on G, and the reductions form a finite subgroup   *)
(* of the reduced curve.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_SUBGROUP_TORSION = prove
 (`!f a1 a2 a3 a4 a6:A g q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ q IN g
        ==> q IN ec_tors(f,a1,a2,a3,a4,a6) (CARD g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6)) g`;
    `q:(A#A)option`] GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
               EC_GROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[EC_GROUP; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `q:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN; EC_POINTS_IMP_CURVE]);;

let VELU_VREDUCE_SUBGROUP = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m)
      ==> (!q. q IN g ==> (ec_vreduce k v m q = NONE <=> q = NONE)) /\
          (!x y. SOME(x,y) IN g ==> x IN v /\ y IN v) /\
          (!p q. p IN g /\ q IN g /\
                 ec_vreduce k v m p = ec_vreduce k v m q
                 ==> p = q) /\
          IMAGE (ec_vreduce k v m) g subgroup_of
          ec_group(quotient_ring (subring_generated k v) m,
                   ring_coset (subring_generated k v) m a1,
                   ring_coset (subring_generated k v) m a2,
                   ring_coset (subring_generated k v) m a3,
                   ring_coset (subring_generated k v) m a4,
                   ring_coset (subring_generated k v) m a6) /\
          FINITE(IMAGE (ec_vreduce k v m) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:(A#A)option. q IN g ==> q IN ec_tors(k,a1,a2,a3,a4,a6) (CARD g)`
  (LABEL_TAC "tors") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_SUBGROUP_TORSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option. q IN g ==> q IN ec_points(k,a1,a2,a3,a4,a6)`
  (LABEL_TAC "pts") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g ==> (ec_vreduce k v m q = NONE <=> q = NONE)`
  (LABEL_TAC "ker") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC EC_VREDUCE_KERNEL_TORSION_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`; `a3:A`;
        `a4:A`; `a6:A`; `CARD(g:(A#A)option->bool)`] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ec_vreduce]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ker" ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`]
        EC_VREDUCE_SOME_EQ_NONE) THEN
      ASM_SIMP_TAC[option_DISTINCT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RVH_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x:A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SOME(x:A,y:A) IN ec_points(k,a1,a2,a3,a4,a6)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[IN; EC_POINTS_IMP_CURVE]];
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `q:(A#A)option`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC EC_VREDUCE_VALUATION_TORSION_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`; `a3:A`;
      `a4:A`; `a6:A`; `CARD(g:(A#A)option->bool)`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_VREDUCE_VALUATION_HOM THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Velu's sums reduce termwise: the terms g^x, g^y over a subring; a         *)
(* homomorphism out of a subring and a finite sum of elements of the         *)
(* subring; the sums t and w of G lie in v and reduce to the sums of the     *)
(* reduced group.                                                            *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_TERMS_SUBRING = prove
 (`!(k:A ring) s a1 a2 a3 a4 a6 p.
        ec_vgx(subring_generated k s,a1,a2,a3,a4,a6) p =
        ec_vgx(k,a1,a2,a3,a4,a6) p /\
        ec_vgy(subring_generated k s,a1,a2,a3,a4,a6) p =
        ec_vgy(k,a1,a2,a3,a4,a6) p`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_vgx; ec_vgy; CONJUNCT2 SUBRING_GENERATED;
              RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED]);;

let RING_HOMOMORPHISM_SUM_SUBRING = prove
 (`!(r:A ring) (r':B ring) h f (g:K->A) s.
        h subring_of r /\ ring_homomorphism(subring_generated r h,r') f /\
        FINITE s /\ (!i. i IN s ==> g i IN h)
        ==> f(ring_sum r s g) = ring_sum r' s (f o g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum r s (g:K->A) = ring_sum (subring_generated r h) s g`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

let VELU_SUMS_VREDUCE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m)
      ==> ec_velu_t (k,a1,a2,a3,a4,a6) g IN v /\
          ec_velu_w (k,a1,a2,a3,a4,a6) g IN v /\
          ec_velu_t (quotient_ring (subring_generated k v) m,
                     ring_coset (subring_generated k v) m a1,
                     ring_coset (subring_generated k v) m a2,
                     ring_coset (subring_generated k v) m a3,
                     ring_coset (subring_generated k v) m a4,
                     ring_coset (subring_generated k v) m a6)
                    (IMAGE (ec_vreduce k v m) g) =
          ring_coset (subring_generated k v) m
            (ec_velu_t (k,a1,a2,a3,a4,a6) g) /\
          ec_velu_w (quotient_ring (subring_generated k v) m,
                     ring_coset (subring_generated k v) m a1,
                     ring_coset (subring_generated k v) m a2,
                     ring_coset (subring_generated k v) m a3,
                     ring_coset (subring_generated k v) m a4,
                     ring_coset (subring_generated k v) m a6)
                    (IMAGE (ec_vreduce k v m) g) =
          ring_coset (subring_generated k v) m
            (ec_velu_w (k,a1,a2,a3,a4,a6) g)`,
  let sum_tac =
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`k:A ring`; `quotient_ring (subring_generated k v) (m:A->bool)`;
      `v:A->bool`; `ring_coset (subring_generated k v) (m:A->bool)`;
      rand(rand(rand w)); `g DELETE (NONE:(A#A)option)`]
     RING_HOMOMORPHISM_SUM_SUBRING)) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_DELETE]; DISCH_THEN SUBST1_TAC]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_VREDUCE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2
   (LABEL_TAC "int") (CONJUNCTS_THEN2 (LABEL_TAC "inj") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g DELETE NONE
        ==> ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q) IN v /\
            ring_sub k
             (ring_mul k (FST(ec_coords q))
                         (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)))
             (ring_mul k (SND(ec_coords q))
                         (ec_vgy(k,a1,a2,a3,a4,a6) (ec_coords q))) IN v /\
            ec_vgx(quotient_ring (subring_generated k v) m,
                   ring_coset (subring_generated k v) m a1,
                   ring_coset (subring_generated k v) m a2,
                   ring_coset (subring_generated k v) m a3,
                   ring_coset (subring_generated k v) m a4,
                   ring_coset (subring_generated k v) m a6)
                  (ec_coords(ec_vreduce k v m q)) =
            ring_coset (subring_generated k v) m
              (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)) /\
            ring_sub (quotient_ring (subring_generated k v) m)
             (ring_mul (quotient_ring (subring_generated k v) m)
               (FST(ec_coords(ec_vreduce k v m q)))
               (ec_vgx(quotient_ring (subring_generated k v) m,
                       ring_coset (subring_generated k v) m a1,
                       ring_coset (subring_generated k v) m a2,
                       ring_coset (subring_generated k v) m a3,
                       ring_coset (subring_generated k v) m a4,
                       ring_coset (subring_generated k v) m a6)
                      (ec_coords(ec_vreduce k v m q))))
             (ring_mul (quotient_ring (subring_generated k v) m)
               (SND(ec_coords(ec_vreduce k v m q)))
               (ec_vgy(quotient_ring (subring_generated k v) m,
                       ring_coset (subring_generated k v) m a1,
                       ring_coset (subring_generated k v) m a2,
                       ring_coset (subring_generated k v) m a3,
                       ring_coset (subring_generated k v) m a4,
                       ring_coset (subring_generated k v) m a6)
                      (ec_coords(ec_vreduce k v m q)))) =
            ring_coset (subring_generated k v) m
             (ring_sub k
               (ring_mul k (FST(ec_coords q))
                           (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)))
               (ring_mul k (SND(ec_coords q))
                           (ec_vgy(k,a1,a2,a3,a4,a6) (ec_coords q))))`
  (LABEL_TAC "pt") THENL
   [REWRITE_TAC[IN_DELETE; FORALL_OPTION_THM; FORALL_PAIR_THM;
                option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    USE_THEN "int" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    SUBGOAL_THEN `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` MP_TAC THENL
     [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[EC_GROUP; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN];
      REWRITE_TAC[ec_curve] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`subring_generated k (v:A->bool)`;
      `quotient_ring (subring_generated k v) (m:A->bool)`;
      `ring_coset (subring_generated k v) (m:A->bool)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `SOME(x:A,y:A)`]
     EC_VELU_TERMS_MAP) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords; ec_map; ec_curve;
                    ec_vreduce; EC_VELU_TERMS_SUBRING;
                    CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_vreduce (k:A ring) v m) g DELETE NONE =
    IMAGE (ec_vreduce k v m) (g DELETE NONE)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE] THEN
    USE_THEN "ker" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ring_sum (quotient_ring (subring_generated k v) m)
                 (IMAGE (ec_vreduce (k:A ring) v m) (g DELETE NONE)) w =
        ring_sum (quotient_ring (subring_generated k v) m)
                 (g DELETE NONE) (w o ec_vreduce k v m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN
    REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  REWRITE_TAC[ec_velu_t; ec_velu_w] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[];
    sum_tac;
    sum_tac]);;

(* ------------------------------------------------------------------------- *)
(* The quotient curve: its coefficients lie in v, its reduction is the       *)
(* quotient of the reduced curve by the reduced group, and its discriminant  *)
(* is a unit of v, since the reduced quotient is nonsingular.                *)
(* ------------------------------------------------------------------------- *)

let VELU_CURVE_VREDUCE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m)
      ==> ec_velu_a4 (k,a1,a2,a3,a4,a6) g IN v /\
          ec_velu_a6 (k,a1,a2,a3,a4,a6) g IN v /\
          ring_unit (subring_generated k v)
                    (ec_disc(ec_velu (k,a1,a2,a3,a4,a6) g)) /\
          ec_velu (quotient_ring (subring_generated k v) m,
                   ring_coset (subring_generated k v) m a1,
                   ring_coset (subring_generated k v) m a2,
                   ring_coset (subring_generated k v) m a3,
                   ring_coset (subring_generated k v) m a4,
                   ring_coset (subring_generated k v) m a6)
                  (IMAGE (ec_vreduce k v m) g) =
          (quotient_ring (subring_generated k v) m,
           ring_coset (subring_generated k v) m a1,
           ring_coset (subring_generated k v) m a2,
           ring_coset (subring_generated k v) m a3,
           ring_coset (subring_generated k v) m
             (ec_velu_a4 (k,a1,a2,a3,a4,a6) g),
           ring_coset (subring_generated k v) m
             (ec_velu_a6 (k,a1,a2,a3,a4,a6) g))`,
  let sv = `subring_generated k (v:A->bool)`
  and rv = `quotient_ring (subring_generated k v) (m:A->bool)`
  and rd = `ring_coset (subring_generated k v) (m:A->bool)`
  and lemma = prove
   (`!r r' (h:A->B) a1 a2 a4 a6 t w.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        t IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r' (h a4) (ring_mul r' (ring_of_num r' 5) (h t)) =
            h(ring_sub r a4 (ring_mul r (ring_of_num r 5) t)) /\
            ring_sub r' (h a6)
             (ring_add r'
               (ring_mul r'
                 (ring_add r' (ring_pow r' (h a1) 2)
                              (ring_mul r' (ring_of_num r' 4) (h a2)))
                 (h t))
               (ring_mul r' (ring_of_num r' 7) (h w))) =
            h(ring_sub r a6
               (ring_add r
                 (ring_mul r
                   (ring_add r (ring_pow r a1 2)
                               (ring_mul r (ring_of_num r 4) a2))
                   t)
                 (ring_mul r (ring_of_num r 7) w)))`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []))
  and sub_tac =
    REPEAT((MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC IN_SUBRING_ADD
            ORELSE MATCH_MP_TAC IN_SUBRING_MUL ORELSE
            MATCH_MP_TAC IN_SUBRING_POW ORELSE MATCH_MP_TAC IN_SUBRING_NUM)
           THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_SUMS_VREDUCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_VREDUCE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ec_velu_a4 (k,a1,a2,a3,a4,a6) g IN v /\
    ec_velu_a6 (k:A ring,a1,a2,a3,a4,a6) g IN v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN CONJ_TAC THEN sub_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu (quotient_ring (subring_generated k v) m,
             ring_coset (subring_generated k v) m a1,
             ring_coset (subring_generated k v) m a2,
             ring_coset (subring_generated k v) m a3,
             ring_coset (subring_generated k v) m a4,
             ring_coset (subring_generated k v) m a6)
            (IMAGE (ec_vreduce k v m) g) =
    (quotient_ring (subring_generated k v) m,
     ring_coset (subring_generated k v) m a1,
     ring_coset (subring_generated k v) m a2,
     ring_coset (subring_generated k v) m a3,
     ring_coset (subring_generated k v) m
       (ec_velu_a4 (k:A ring,a1,a2,a3,a4,a6) g),
     ring_coset (subring_generated k v) m
       (ec_velu_a6 (k,a1,a2,a3,a4,a6) g))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_velu; PAIR_EQ; ec_velu_a4; ec_velu_a6] THEN
    MP_TAC(ISPECL
     [sv; rv; rd; `a1:A`; `a2:A`; `a4:A`; `a6:A`;
      `ec_velu_t (k:A ring,a1,a2,a3,a4,a6) g`;
      `ec_velu_w (k:A ring,a1,a2,a3,a4,a6) g`] lemma) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [sv; `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4 (k:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6 (k:A ring,a1,a2,a3,a4,a6) g`] FKV_DC_CARR) THEN
  ASM_REWRITE_TAC[FKV_DC_SUB] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [rv; mk_comb(rd,`a1:A`); mk_comb(rd,`a2:A`); mk_comb(rd,`a3:A`);
    mk_comb(rd,`a4:A`); mk_comb(rd,`a6:A`);
    `IMAGE (ec_vreduce (k:A ring) v m) g`] VELU_NONSINGULAR_FIELD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [sv; rv; rd; `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4 (k:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6 (k:A ring,a1,a2,a3,a4,a6) g`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[FKV_DC_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TWS_VAL_UNIT_EQ; ec_velu]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the map: a point of the curve reduces to O exactly when its x   *)
(* is outside v, and otherwise to the point with the reduced coordinates;    *)
(* cancellation in a subring.                                                *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_CASES = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 p.
      valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ec_curve(k,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
      ==> if ec_vreduce k v m p = NONE then ~(FST(ec_coords p) IN v)
          else ?x y. p = SOME(x,y) /\ x IN v /\ y IN v /\
                     ec_vreduce k v m p =
                     SOME(ring_coset (subring_generated k v) m x,
                          ring_coset (subring_generated k v) m y)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] RVH_VREDUCE_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THEN
  ASM_REWRITE_TAC[option_DISTINCT; ec_coords; option_INJ; PAIR_EQ] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RVH_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `m:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `x:A`] THEN
  ASM_REWRITE_TAC[]);;

let IN_SUBRING_ADD_CANCEL = prove
 (`!r h (x:A) y.
        h subring_of r /\ x IN ring_carrier r /\ y IN h /\
        (ring_add r x y IN h \/ ring_add r y x IN h)
        ==> x IN h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN `x:A = ring_sub r (ring_add r x y) y` SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `x:A = ring_sub r (ring_add r y x) y` SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]]]);;

let IN_SUBRING_SUB_CANCEL = prove
 (`!r h (x:A) y.
        h subring_of r /\ x IN ring_carrier r /\ y IN h /\
        ring_sub r x y IN h
        ==> x IN h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `x:A = ring_add r (ring_sub r x y) y` SUBST1_TAC THENL
   [RING_TAC; MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction is a homomorphism, so P + Q reduces to O exactly when P and -Q  *)
(* have the same reduction.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_ADD_EQ_NONE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 p q.
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      p IN ec_points(k,a1,a2,a3,a4,a6) /\ q IN ec_points(k,a1,a2,a3,a4,a6)
      ==> (ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) = NONE <=>
           ec_vreduce k v m p =
           ec_vreduce k v m (ec_neg(k,a1,a2,a3,a4,a6) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (a1:A) IN
    ring_carrier(quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m a2 IN
    ring_carrier(quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m a3 IN
    ring_carrier(quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m a4 IN
    ring_carrier(quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m a6 IN
    ring_carrier(quotient_ring (subring_generated k v) m)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(k,a1,a2,a3,a4,a6) (q:(A#A)option)` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:(A#A)option) IN ec_points(k,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN; EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_coset (subring_generated k v) m (a1:A)`;
    `ring_coset (subring_generated k v) m (a2:A)`;
    `ring_coset (subring_generated k v) m (a3:A)`;
    `ring_coset (subring_generated k v) m (a4:A)`;
    `ring_coset (subring_generated k v) m (a6:A)`] EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `q:(A#A)option`]
    GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] EC_VREDUCE_VALUATION_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "hneg") (LABEL_TAC "hadd")))) THEN
  SUBGOAL_THEN
   `!x:(A#A)option.
        x IN ec_points(k,a1,a2,a3,a4,a6)
        ==> ec_curve(quotient_ring (subring_generated k v) m,
                     ring_coset (subring_generated k v) m a1,
                     ring_coset (subring_generated k v) m a2,
                     ring_coset (subring_generated k v) m a3,
                     ring_coset (subring_generated k v) m a4,
                     ring_coset (subring_generated k v) m a6)
                    (ec_vreduce k v m x)`
  (LABEL_TAC "crv") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "sub" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[IN; EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  USE_THEN "hadd" (MP_TAC o SPECL [`p:(A#A)option`; `q:(A#A)option`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hneg" (MP_TAC o SPEC `ec_neg(k:A ring,a1,a2,a3,a4,a6) q`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_NEG_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EC_ADD_NEG_EQ_NONE THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The translates P + Q of a point P outside G by the points Q of G: P + Q   *)
(* reduces to O for at most one Q, and for some Q exactly when the           *)
(* reduction of P lies in the reduced group.                                 *)
(* ------------------------------------------------------------------------- *)

let VELU_VREDUCE_TRANSLATES = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool) p.
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m) /\
      p IN ec_points(k,a1,a2,a3,a4,a6) /\ ~(p IN g)
      ==> ~(p = NONE) /\
          (!q. q IN g
               ==> ec_curve(k,a1,a2,a3,a4,a6)
                           (ec_add(k,a1,a2,a3,a4,a6) p q) /\
                   ~(ec_add(k,a1,a2,a3,a4,a6) p q = NONE)) /\
          (ec_vreduce k v m p IN IMAGE (ec_vreduce k v m) g <=>
           ?q. q IN g /\
               ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) = NONE) /\
          (!q q'. q IN g /\ q' IN g /\
                  ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) = NONE /\
                  ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q') = NONE
                  ==> q = q') /\
          (!q. q IN g
               ==> if ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) = NONE
                   then ~(FST(ec_coords(ec_add(k,a1,a2,a3,a4,a6) p q)) IN v)
                   else ?x y. ec_add(k,a1,a2,a3,a4,a6) p q = SOME(x,y) /\
                              x IN v /\ y IN v /\
                              ec_vreduce k v m
                                (ec_add(k,a1,a2,a3,a4,a6) p q) =
                              SOME(ring_coset (subring_generated k v) m x,
                                   ring_coset (subring_generated k v) m y)) /\
          (!q. q IN g
               ==> ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) =
                   ec_add(quotient_ring (subring_generated k v) m,
                          ring_coset (subring_generated k v) m a1,
                          ring_coset (subring_generated k v) m a2,
                          ring_coset (subring_generated k v) m a3,
                          ring_coset (subring_generated k v) m a4,
                          ring_coset (subring_generated k v) m a6)
                         (ec_vreduce k v m p) (ec_vreduce k v m q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (CONJUNCTS_THEN2
   (LABEL_TAC "gc") (CONJUNCTS_THEN2 (LABEL_TAC "gn") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!q:(A#A)option. q IN g ==> q IN ec_points(k,a1,a2,a3,a4,a6)`
  (LABEL_TAC "gp") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(k,a1,a2,a3,a4,a6) (p:(A#A)option)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(A#A)option) IN ec_points(k,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN; EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g
        ==> ec_neg(k,a1,a2,a3,a4,a6) (ec_neg(k,a1,a2,a3,a4,a6) q) = q`
  (LABEL_TAC "nn") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_NEG_NEG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g
        ==> ec_curve(k,a1,a2,a3,a4,a6) (ec_add(k,a1,a2,a3,a4,a6) p q) /\
            ~(ec_add(k,a1,a2,a3,a4,a6) p q = NONE) /\ ~(p = NONE)`
  (LABEL_TAC "ta") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
      VMA_ADD_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g
        ==> (ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) = NONE <=>
             ec_vreduce k v m p =
             ec_vreduce k v m (ec_neg(k,a1,a2,a3,a4,a6) q))`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_VREDUCE_ADD_EQ_NONE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~((p:(A#A)option) IN g)` THEN
    ASM_CASES_TAC `p:(A#A)option = NONE` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["tr"; "gn"; "nn"] THEN
    SMT_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
      VELU_VREDUCE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["tr"; "gn"; "nn"] THEN
    SMT_TAC[];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_VREDUCE_CASES THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC RVH_VREDUCE_ADD THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The map when the reduction of P lies in the reduced group: exactly one    *)
(* translate P + Q has its x outside v, so the x-coordinate of phi_G(P), a   *)
(* sum with exactly one term outside the subring v, is outside v.            *)
(* ------------------------------------------------------------------------- *)

let IN_SUBRING_SUM_EXCEPT = prove
 (`!r h (f:K->A) s a.
        h subring_of r /\ FINITE s /\ a IN s /\
        f a IN ring_carrier r /\ ~(f a IN h) /\
        (!x. x IN s /\ ~(x = a) ==> f x IN h)
        ==> ~(ring_sum r s f IN h)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~((f:K->A) a IN h)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_ADD_CANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `ring_sum r (s DELETE a) (f:K->A)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[IN_DELETE];
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:K->A`; `s:K->bool`; `a:K`]
      RING_SUM_DELETE_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

let VELU_MAP_VREDUCE_NONE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool) p q1.
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m) /\
      p IN ec_points(k,a1,a2,a3,a4,a6) /\ ~(p IN g) /\ q1 IN g /\
      ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q1) = NONE
      ==> ~(ec_velu_px(k,a1,a2,a3,a4,a6) g p IN v)`,
  let sm =
   `ring_sum k (g DELETE NONE)
      (\q. ring_sub k
            (FST(ec_coords(ec_add(k:A ring,a1,a2,a3,a4,a6) p q)))
            (FST(ec_coords q)))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_VREDUCE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "int" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`;
                 `p:(A#A)option`] VELU_VREDUCE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ta")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "uniq")
     (CONJUNCTS_THEN2 (LABEL_TAC "cs") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN g` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                   `g:(A#A)option->bool`] IN_SUBGROUP_ID) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(k,a1,a2,a3,a4,a6) (p:(A#A)option)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(A#A)option) IN ec_points(k,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN; EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(FST(ec_coords(ec_add(k:A ring,a1,a2,a3,a4,a6) p q1)) IN v)`
  (LABEL_TAC "c1") THENL
   [USE_THEN "cs" (MP_TAC o SPEC `q1:(A#A)option`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g /\ ~(q = q1)
        ==> FST(ec_coords(ec_add(k:A ring,a1,a2,a3,a4,a6) p q)) IN v`
  (LABEL_TAC "cq") THENL
   [X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
    USE_THEN "cs" (MP_TAC o SPEC `q:(A#A)option`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    COND_CASES_TAC THENL
     [USE_THEN "uniq" (MP_TAC o SPECL [`q:(A#A)option`; `q1:(A#A)option`]) THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[ec_coords]];
    REMOVE_THEN "uniq" (K ALL_TAC) THEN REMOVE_THEN "cs" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!q:(A#A)option. q IN g /\ ~(q = NONE) ==> FST(ec_coords q) IN v`
  (LABEL_TAC "xq") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                ec_coords] THEN
    USE_THEN "int" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` (LABEL_TAC "vs") THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g
        ==> FST(ec_coords(ec_add(k:A ring,a1,a2,a3,a4,a6) p q)) IN
            ring_carrier k`
  (LABEL_TAC "cc") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_add(k:A ring,a1,a2,a3,a4,a6) p q`]
      EC_COORDS_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_px] THEN DISCH_TAC THEN
  ASM_CASES_TAC `q1:(A#A)option = NONE` THENL
   [REMOVE_THEN "c1" MP_TAC THEN ASM_REWRITE_TAC[ec_add] THEN
    MATCH_MP_TAC IN_SUBRING_ADD_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; sm] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `p:(A#A)option`] EC_COORDS_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_DELETE] THEN
      X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]];
    SUBGOAL_THEN (mk_neg(mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,sm),
                                 `v:A->bool`)))
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUM_EXCEPT THEN
      EXISTS_TAC `q1:(A#A)option` THEN
      ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN USE_THEN "c1" MP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_SUB_CANCEL THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `FST(ec_coords(q1:(A#A)option))`] THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
        MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_ADD_CANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `FST(ec_coords(p:(A#A)option))`] THEN
      ASM_REWRITE_TAC[RING_SUM] THEN
      USE_THEN "cq" (MP_TAC o REWRITE_RULE[ec_add] o
        SPEC `NONE:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The map when no translate P + Q reduces to O: all translates have         *)
(* coordinates in v, and each coordinate of phi_G(P) (pr = FST or SND)       *)
(* lies in v and reduces to the coordinate of the map of the reduced data.   *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_VREDUCE_COORD = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool) p
    (pr:A#A->A) (pr':(A->bool)#(A->bool)->(A->bool)).
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m) /\
      p IN ec_points(k,a1,a2,a3,a4,a6) /\ ~(p IN g) /\
      (!q. q IN g
           ==> ~(ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) = NONE)) /\
      (!x y. x IN v /\ y IN v ==> pr(x,y) IN v) /\
      (!x y. x IN v /\ y IN v
             ==> pr'(ring_coset (subring_generated k v) m x,
                     ring_coset (subring_generated k v) m y) =
                 ring_coset (subring_generated k v) m (pr(x,y)))
      ==> ring_add k (pr(ec_coords p))
           (ring_sum k (g DELETE NONE)
             (\q. ring_sub k
                   (pr(ec_coords(ec_add(k,a1,a2,a3,a4,a6) p q)))
                   (pr(ec_coords q)))) IN v /\
          ring_add (quotient_ring (subring_generated k v) m)
           (pr'(ec_coords(ec_vreduce k v m p)))
           (ring_sum (quotient_ring (subring_generated k v) m)
             (IMAGE (ec_vreduce k v m) g DELETE NONE)
             (\q. ring_sub (quotient_ring (subring_generated k v) m)
                   (pr'(ec_coords
                     (ec_add(quotient_ring (subring_generated k v) m,
                             ring_coset (subring_generated k v) m a1,
                             ring_coset (subring_generated k v) m a2,
                             ring_coset (subring_generated k v) m a3,
                             ring_coset (subring_generated k v) m a4,
                             ring_coset (subring_generated k v) m a6)
                            (ec_vreduce k v m p) q)))
                   (pr'(ec_coords q)))) =
          ring_coset (subring_generated k v) m
           (ring_add k (pr(ec_coords p))
             (ring_sum k (g DELETE NONE)
               (\q. ring_sub k
                     (pr(ec_coords(ec_add(k,a1,a2,a3,a4,a6) p q)))
                     (pr(ec_coords q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_VREDUCE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2
   (LABEL_TAC "int") (CONJUNCTS_THEN2 (LABEL_TAC "inj") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`;
                 `p:(A#A)option`] VELU_VREDUCE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ta")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "cs") (LABEL_TAC "ad")))))) THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN g` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                   `g:(A#A)option->bool`] IN_SUBGROUP_ID) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`;
    `quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_coset (subring_generated k v) (m:A->bool)`]
   RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`;
    `quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_coset (subring_generated k v) (m:A->bool)`]
   RING_HOMOMORPHISM_ADD) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "hadd") THEN DISCH_THEN(LABEL_TAC "hsub") THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g
        ==> ?x y. ec_add(k,a1,a2,a3,a4,a6) p q = SOME(x,y) /\
                  x IN v /\ y IN v /\
                  ec_vreduce k v m (ec_add(k,a1,a2,a3,a4,a6) p q) =
                  SOME(ring_coset (subring_generated k v) m x,
                       ring_coset (subring_generated k v) m y)`
  (LABEL_TAC "tq") THENL
   [REMOVE_THEN "ad" (K ALL_TAC) THEN
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "cs" (MP_TAC o SPEC `q:(A#A)option`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "cs" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g /\ ~(q = NONE)
        ==> ?x y. q = SOME(x,y) /\ x IN v /\ y IN v /\
                  ec_vreduce k v m q =
                  SOME(ring_coset (subring_generated k v) m x,
                       ring_coset (subring_generated k v) m y)`
  (LABEL_TAC "qq") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
    USE_THEN "int" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    SIMP_TAC[ec_vreduce];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g DELETE NONE
        ==> ring_sub k (pr(ec_coords(ec_add(k,a1,a2,a3,a4,a6) p q)))
                       ((pr:A#A->A)(ec_coords q)) IN v /\
            ring_sub (quotient_ring (subring_generated k v) m)
             ((pr':(A->bool)#(A->bool)->(A->bool))
               (ec_coords
                 (ec_add(quotient_ring (subring_generated k v) m,
                         ring_coset (subring_generated k v) m a1,
                         ring_coset (subring_generated k v) m a2,
                         ring_coset (subring_generated k v) m a3,
                         ring_coset (subring_generated k v) m a4,
                         ring_coset (subring_generated k v) m a6)
                        (ec_vreduce k v m p) (ec_vreduce k v m q))))
             (pr'(ec_coords(ec_vreduce k v m q))) =
            ring_coset (subring_generated k v) m
             (ring_sub k (pr(ec_coords(ec_add(k,a1,a2,a3,a4,a6) p q)))
                         (pr(ec_coords q)))`
  (LABEL_TAC "pp") THENL
   [X_GEN_TAC `q:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    USE_THEN "ad" (MP_TAC o SPEC `q:(A#A)option`) THEN
    (ANTS_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    USE_THEN "tq" (MP_TAC o SPEC `q:(A#A)option`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "qq" (MP_TAC o SPEC `q:(A#A)option`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[ec_coords] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pr:A#A->A)(ec_coords p) IN v /\
    (pr':(A->bool)#(A->bool)->(A->bool))
      (ec_coords(ec_vreduce k v m p)) =
    ring_coset (subring_generated k v) m (pr(ec_coords p))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "tq" (MP_TAC o REWRITE_RULE[ec_add] o
      SPEC `NONE:(A#A)option`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_coords] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_vreduce (k:A ring) v m) g DELETE NONE =
    IMAGE (ec_vreduce k v m) (g DELETE NONE)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE] THEN
    USE_THEN "ker" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ring_sum (quotient_ring (subring_generated k v) m)
                 (IMAGE (ec_vreduce (k:A ring) v m) (g DELETE NONE)) w =
        ring_sum (quotient_ring (subring_generated k v) m)
                 (g DELETE NONE) (w o ec_vreduce k v m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN
    REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  W(fun (asl,w) -> let t = rand(rand w) in
      USE_THEN "hadd" (MP_TAC o SPECL [lhand t; rand t])) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
     ASM_SIMP_TAC[];
     DISCH_THEN SUBST1_TAC]) THEN
  AP_TERM_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (subring_generated k v) (m:A->bool)`;
    `v:A->bool`; `ring_coset (subring_generated k v) (m:A->bool)`;
    rand(rand(rand w)); `g DELETE (NONE:(A#A)option)`]
   RING_HOMOMORPHISM_SUM_SUBRING)) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_DELETE]; DISCH_THEN SUBST1_TAC]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map of the quotient commutes with reduction on all points.            *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_VREDUCE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool) p.
      field k /\ valuation_subring k v /\
      maximal_ideal (subring_generated k v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num k (CARD g) IN m) /\
      p IN ec_points(k,a1,a2,a3,a4,a6)
      ==> ec_vreduce k v m (ec_velu_map (k,a1,a2,a3,a4,a6) g p) =
          ec_velu_map
           (quotient_ring (subring_generated k v) m,
            ring_coset (subring_generated k v) m a1,
            ring_coset (subring_generated k v) m a2,
            ring_coset (subring_generated k v) m a3,
            ring_coset (subring_generated k v) m a4,
            ring_coset (subring_generated k v) m a6)
           (IMAGE (ec_vreduce k v m) g) (ec_vreduce k v m p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:(A#A)option) IN g` THENL
   [SUBGOAL_THEN
     `ec_vreduce (k:A ring) v m p IN IMAGE (ec_vreduce k v m) g`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:(A#A)option` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ec_velu_map; ec_vreduce]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`;
                 `p:(A#A)option`] VELU_VREDUCE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (K ALL_TAC)))) THEN
  ASM_CASES_TAC
   `ec_vreduce (k:A ring) v m p IN IMAGE (ec_vreduce k v m) g`
  THENL
   [REMOVE_THEN "mem" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:(A#A)option` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`;
                   `p:(A#A)option`; `q1:(A#A)option`]
      VELU_MAP_VREDUCE_NONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ec_velu_map; ec_vreduce];
    ALL_TAC] THEN
  REMOVE_THEN "mem" MP_TAC THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`;
                 `p:(A#A)option`; `FST:A#A->A`;
                 `FST:(A->bool)#(A->bool)->(A->bool)`]
    VELU_MAP_VREDUCE_COORD) THEN
  ASM_REWRITE_TAC[FST; GSYM ec_velu_px] THEN
  (ANTS_TAC THENL [SIMP_TAC[]; STRIP_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`;
                 `p:(A#A)option`; `SND:A#A->A`;
                 `SND:(A->bool)#(A->bool)->(A->bool)`]
    VELU_MAP_VREDUCE_COORD) THEN
  ASM_REWRITE_TAC[SND; GSYM ec_velu_py] THEN
  (ANTS_TAC THENL [SIMP_TAC[]; STRIP_TAC]) THEN
  ASM_REWRITE_TAC[ec_velu_map; ec_vreduce]);;

(* ------------------------------------------------------------------------- *)
(* The j-invariant of a curve with coefficients in v and unit discriminant   *)
(* lies in v and reduces to the j-invariant of the reduced curve.            *)
(* ------------------------------------------------------------------------- *)

let EC_JINV_VREDUCE = prove
 (`!(k:A ring) v m b1 b2 b3 b4 b6.
      valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
      b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
      ring_unit (subring_generated k v) (ec_disc(k,b1,b2,b3,b4,b6))
      ==> ec_jinv(k,b1,b2,b3,b4,b6) IN v /\
          ring_coset (subring_generated k v) m (ec_jinv(k,b1,b2,b3,b4,b6)) =
          ec_jinv(quotient_ring (subring_generated k v) m,
                  ring_coset (subring_generated k v) m b1,
                  ring_coset (subring_generated k v) m b2,
                  ring_coset (subring_generated k v) m b3,
                  ring_coset (subring_generated k v) m b4,
                  ring_coset (subring_generated k v) m b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_jinv(subring_generated k (v:A->bool),b1,b2,b3,b4,b6) =
    ec_jinv(k,b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_jinv; ring_div; FKV_DC_SUB; CONJUNCT2 SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[RING_INV_SUBRING_GENERATED_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `quotient_ring (subring_generated k (v:A->bool)) m`;
                 `ring_coset (subring_generated k (v:A->bool)) m`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] EC_JINV_MAP) THEN
  ASM_REWRITE_TAC[FKV_DC_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_jinv(subring_generated k (v:A->bool),b1,b2,b3,b4,b6) IN
    ring_carrier(subring_generated k v)`
  MP_TAC THENL
   [REWRITE_TAC[ec_jinv] THEN MATCH_MP_TAC RING_DIV THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `b1:A`; `b2:A`;
                   `b3:A`; `b4:A`; `b6:A`] FKV_DC_CARR) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[RING_POW]]);
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Velu's quotient and reduction: for a finite subgroup G of order prime to  *)
(* the residue characteristic of a curve E with good reduction, the          *)
(* coefficients of E/G lie in v, its discriminant is a unit, reduction is    *)
(* one to one on G, the reduction of E/G is the quotient of the reduced      *)
(* curve by the reduced subgroup, and reduction commutes with the two        *)
(* quotient maps.                                                            *)
(* ------------------------------------------------------------------------- *)

let VELU_VREDUCE = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field K /\ valuation_subring K v /\
      maximal_ideal (subring_generated K v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(K,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num K (CARD g) IN m)
      ==> ec_velu_a4 (K,a1,a2,a3,a4,a6) g IN v /\
          ec_velu_a6 (K,a1,a2,a3,a4,a6) g IN v /\
          ring_unit (subring_generated K v)
                    (ec_disc(ec_velu (K,a1,a2,a3,a4,a6) g)) /\
          (!p q. p IN g /\ q IN g /\ ec_vreduce K v m p = ec_vreduce K v m q
                 ==> p = q) /\
          ec_velu (quotient_ring (subring_generated K v) m,
                   ring_coset (subring_generated K v) m a1,
                   ring_coset (subring_generated K v) m a2,
                   ring_coset (subring_generated K v) m a3,
                   ring_coset (subring_generated K v) m a4,
                   ring_coset (subring_generated K v) m a6)
                  (IMAGE (ec_vreduce K v m) g) =
          (quotient_ring (subring_generated K v) m,
           ring_coset (subring_generated K v) m a1,
           ring_coset (subring_generated K v) m a2,
           ring_coset (subring_generated K v) m a3,
           ring_coset (subring_generated K v) m
             (ec_velu_a4 (K,a1,a2,a3,a4,a6) g),
           ring_coset (subring_generated K v) m
             (ec_velu_a6 (K,a1,a2,a3,a4,a6) g)) /\
          (!p. p IN ec_points(K,a1,a2,a3,a4,a6)
               ==> ec_vreduce K v m (ec_velu_map (K,a1,a2,a3,a4,a6) g p) =
                   ec_velu_map
                    (quotient_ring (subring_generated K v) m,
                     ring_coset (subring_generated K v) m a1,
                     ring_coset (subring_generated K v) m a2,
                     ring_coset (subring_generated K v) m a3,
                     ring_coset (subring_generated K v) m a4,
                     ring_coset (subring_generated K v) m a6)
                    (IMAGE (ec_vreduce K v m) g) (ec_vreduce K v m p))`,
  X_GEN_TAC `k:A ring` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_CURVE_VREDUCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
      VELU_VREDUCE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))));
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC VELU_MAP_VREDUCE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The j-invariant of E/G lies in v and reduces to the j-invariant of the    *)
(* quotient of the reduced curve by the reduced subgroup.                    *)
(* ------------------------------------------------------------------------- *)

let VELU_JINV_VREDUCE = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field K /\ valuation_subring K v /\
      maximal_ideal (subring_generated K v) m /\
      a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
      ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
      g subgroup_of ec_group(K,a1,a2,a3,a4,a6) /\ FINITE g /\
      ~(ring_of_num K (CARD g) IN m)
      ==> ec_jinv(ec_velu (K,a1,a2,a3,a4,a6) g) IN v /\
          ring_coset (subring_generated K v) m
            (ec_jinv(ec_velu (K,a1,a2,a3,a4,a6) g)) =
          ec_jinv(ec_velu (quotient_ring (subring_generated K v) m,
                           ring_coset (subring_generated K v) m a1,
                           ring_coset (subring_generated K v) m a2,
                           ring_coset (subring_generated K v) m a3,
                           ring_coset (subring_generated K v) m a4,
                           ring_coset (subring_generated K v) m a6)
                          (IMAGE (ec_vreduce K v m) g))`,
  X_GEN_TAC `k:A ring` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `g:(A#A)option->bool`]
    VELU_CURVE_VREDUCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[ec_velu]) SUBST1_TAC))) THEN
  REWRITE_TAC[ec_velu] THEN
  MATCH_MP_TAC EC_JINV_VREDUCE THEN ASM_REWRITE_TAC[]);;

the_interface := velu_reduction_saved_interface;;
type_invention_error := velu_reduction_saved_tie;;
