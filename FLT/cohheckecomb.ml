(* ========================================================================= *)
(* A Hecke combination at level (N * q) * q that T_q kills: for a prime q    *)
(* not dividing N and phi in H^1 at level N (H = all units), T_q at level (N *)
(* * q) * q sends q * i_1(i_1 phi) - i_q(i_1(T_q phi)) + i_q(i_q phi) to     *)
(* zero, where i_d are the degeneracy maps N -> N * q -> (N * q) * q.        *)
(*                                                                           *)
(* The proof combines the interchange of T_q with i_1 at level N * q, the    *)
(* commutation of T_q with i_1 when q divides the level, and U_q on i_q (a   *)
(* q-multiple of i_1), then cancels in the abelian group H^1.                *)
(* ========================================================================= *)

needs "FLT/cohlower.ml";;
needs "FLT/cohparaeis.ml";;
needs "FLT/cohcarrier_levels.ml";;
needs "FLT/cohcarrier_commute.ml";;
needs "FLT/cohcarrier_index.ml";;

(* ========================================================================= *)
(* COHCARRIER_HECKE_T_COMB_EQ_ZERO:                                          *)
(*                                                                           *)
(* The coefficients are an r-module (V,e) and the natural multiple q is the  *)
(* h1 scalar ring_of_num r q; the levels are N, N * q and (N * q) * q, each  *)
(* with H = all units.                                                       *)
(* ========================================================================= *)

let COHCARRIER_HECKE_T_COMB_EQ_ZERO = prove
 (`!(r:R ring) (N:num) (q:num) (V:B group) (e:R->B->B) (f:int^2^2->B).
   ~(N = 0) /\ prime q /\ ~(q divides N) /\
   cohcarrier_level_le N (N * q)
     (group_carrier(unit_group(integer_mod_ring N)))
     (group_carrier(unit_group(integer_mod_ring (N * q)))) 1 /\
   cohcarrier_level_le N (N * q)
     (group_carrier(unit_group(integer_mod_ring N)))
     (group_carrier(unit_group(integer_mod_ring (N * q)))) q /\
   cohcarrier_level_le (N * q) ((N * q) * q)
     (group_carrier(unit_group(integer_mod_ring (N * q))))
     (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) 1 /\
   cohcarrier_level_le (N * q) ((N * q) * q)
     (group_carrier(unit_group(integer_mod_ring (N * q))))
     (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) q /\
   module r (V,e) /\
   f IN group_carrier(FST(cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
   ==> cohcarrier_hecke_t ((N * q) * q)
         (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) q (V,e)
         (group_mul (FST(cohcarrier_h1 ((N * q) * q)
            (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) (V,e)))
           (group_div (FST(cohcarrier_h1 ((N * q) * q)
              (group_carrier(unit_group(integer_mod_ring ((N * q) * q))))
              (V,e)))
             (SND(cohcarrier_h1 ((N * q) * q)
                (group_carrier(unit_group(integer_mod_ring ((N * q) * q))))
                (V,e))
               (ring_of_num r q)
               (cohcarrier_i_deg ((N * q) * q)
                  (group_carrier(unit_group(integer_mod_ring ((N * q) * q))))
                  1
                  (cohcarrier_i_deg (N * q)
                     (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                     f)))
             (cohcarrier_i_deg ((N * q) * q)
                (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) q
                (cohcarrier_i_deg (N * q)
                   (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                   (cohcarrier_hecke_t N
                      (group_carrier(unit_group(integer_mod_ring N))) q (V,e)
                      f))))
           (cohcarrier_i_deg ((N * q) * q)
              (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) q
              (cohcarrier_i_deg (N * q)
                 (group_carrier(unit_group(integer_mod_ring (N * q)))) q f))) =
       group_id (FST(cohcarrier_h1 ((N * q) * q)
          (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) (V,e)))`,
  let mc33_hom = prove
   (`!r (A:B group#(R->B->B)) (A':C group#(R->C->C)) (f:B->C).
       module_homomorphism r (A,A') f
       ==> (!x. x IN group_carrier(FST A) ==> f x IN group_carrier(FST A')) /\
           (!x y. x IN group_carrier(FST A) /\ y IN group_carrier(FST A)
                  ==> f(group_mul (FST A) x y) =
                      group_mul (FST A') (f x) (f y) /\
                      f(group_div (FST A) x y) =
                      group_div (FST A') (f x) (f y)) /\
           (!c x. c IN ring_carrier r /\ x IN group_carrier(FST A)
                  ==> f(SND A c x) = SND A' c (f x))`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_SMUL th]) THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    DISCH_THEN(fun th ->
      SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
               MATCH_MP GROUP_HOMOMORPHISM_DIV th] THEN
      MP_TAC th) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]) in
  let mc33_mod = prove
   (`!r M (V:B group) (e:R->B->B).
       module r (V,e)
       ==> module r
            (FST(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M))) (V,e)),
             SND(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M))) (V,e)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[PAIR] THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]) in
  let mc33_ab = prove
   (`!G a b:A. abelian_group G /\ a IN group_carrier G /\
               b IN group_carrier G
               ==> group_mul G (group_div G (group_div G a b) a) b =
                   group_id G`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_div G (group_div G a b) a = group_inv G (b:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ; GROUP_DIV; GROUP_INV] THEN
      REWRITE_TAC[group_div];
      ASM_SIMP_TAC[GROUP_MUL_LINV]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~((N:num) * q = 0) /\ q divides N * q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; MULT_EQ_0] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `V:B group`; `e:R->B->B`;
                 `f:int^2^2->B`] COHCARRIER_HECKE_T_I_DEG_INTERCHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `N * q:num`; `q:num`; `V:B group`;
                 `e:R->B->B`] COHCARRIER_HECKE_T_I_DEG_1_COMM_OF_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `N * q:num`; `q:num`;
                 `group_carrier(unit_group(integer_mod_ring (N * q)))`;
                 `group_carrier(unit_group(integer_mod_ring ((N * q) * q)))`;
                 `V:B group`; `e:R->B->B`]
         COHCARRIER_HECKE_T_I_DEG_Q_EQ_SMUL) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `N:num`;
                 `group_carrier(unit_group(integer_mod_ring N))`;
                 `q:num`; `V:B group`; `e:R->B->B`]
         COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:R ring`; `(N * q) * q:num`;
                 `group_carrier(unit_group(integer_mod_ring ((N * q) * q)))`;
                 `q:num`; `V:B group`; `e:R->B->B`]
         COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
  MAP_EVERY (fun (m,m',d) ->
    MP_TAC(ISPECL [`r:R ring`; m; m';
      mk_comb(`group_carrier:(int)group->int->bool`,
              mk_comb(`unit_group:(int)ring->(int)group`,
                      mk_comb(`integer_mod_ring`, m)));
      mk_comb(`group_carrier:(int)group->int->bool`,
              mk_comb(`unit_group:(int)ring->(int)group`,
                      mk_comb(`integer_mod_ring`, m')));
      d; `V:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM))
   [`N:num`,`N * q:num`,`1`; `N:num`,`N * q:num`,`q:num`;
    `N * q:num`,`(N * q) * q:num`,`1`; `N * q:num`,`(N * q) * q:num`,`q:num`]
      THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP mc33_hom)) THEN
  MP_TAC(ISPECL [`r:R ring`; `(N * q) * q:num`; `V:B group`; `e:R->B->B`]
         mc33_mod) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONJ
    (MATCH_MP MODULE_IMP_ABELIAN_GROUP th)
    (CONJ (MATCH_MP MODULE_SMUL_DIV th) (MATCH_MP MODULE_SMUL th)))) THEN
  W(fun (asl,w) ->
    let arg = rand(lhs w) in
    let d = rand(rator arg) and z = rand arg in
    let sx = rand(rator d) and y = rand d in
    let x = rand sx in
    let a1f = rand x and a1t0f = rand y and aqf = rand z in
    let t0f = rand a1t0f in
    let cars = map (fun m -> vsubst [m,`m:num`]
      `group_carrier(FST(cohcarrier_h1 m
         (group_carrier(unit_group(integer_mod_ring m))) (V:B
           group,e:R->B->B)))`)
      [`N:num`; `N * q:num`; `(N * q) * q:num`] in
    let addm t = FIRST (map (fun cr ->
      SUBGOAL_THEN (mk_icomb(mk_icomb(`(IN):A->(A->bool)->bool`,t),cr))
        ASSUME_TAC THENL
       [(MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[RING_OF_NUM] ORELSE
         ASM_SIMP_TAC[RING_OF_NUM]) THEN NO_TAC; ALL_TAC]) cars) in
    MAP_EVERY addm [t0f; a1f; a1t0f; aqf; x; y; z; sx; d]) THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN
  MATCH_MP_TAC mc33_ab THEN ASM_SIMP_TAC[RING_OF_NUM]);;
