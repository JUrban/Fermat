(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE OLD EIGENSPACE BY A COUNT.  *)
(*                                                                           *)
(* Let q be a prime that does not divide M, rk a field of characteristic 0   *)
(* and c the system of eigenvalues of a normalized newform f0 of a level M0  *)
(* dividing M, carried into rk. On the parabolic classes of Gamma_0(M q^2)   *)
(* over rk with T_l = c l for the primes l outside sp, the kernel of U_q is  *)
(* the image under up = q i_1 - i_q o T_q + i_(q^2) of the classes of        *)
(* Gamma_0(M) with the same system (ML_XI_KER).                              *)
(*                                                                           *)
(* How the proof goes. up maps the part of the level M into the part of the  *)
(* level M q^2 (parabolic classes go to parabolic classes, up commutes with  *)
(* T_l for l <> q) and into the kernel of U_q; it is injective there because *)
(* down o up = (q - 1)((q + 1)^2 - T_q T_q) and T_q is a scalar a on the     *)
(* part with a^2 <> (q + 1)^2. The generalized kernel of U_q in the part of  *)
(* the level M q^2 and the part of the level M have bases of the same finite *)
(* size 2 #{d | d divides M DIV M0}: so the image of up is the generalized   *)
(* kernel, and the kernel lies between the two.                              *)
(* ========================================================================= *)

let ml_aut_xi_ker_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_dmult_ln.ml";;

let ml_aut_xi_ker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. TWO WAYS TO CUT A SUBMODULE OUT OF A SUBMODULE: by eigenvalue          *)
(* conditions for a family of endomorphisms, and by "some power of an        *)
(* endomorphism kills the element".                                          *)
(* ========================================================================= *)

let MLXK_EIGEN_SUBMODULE = prove
 (`!(r:R ring) (G:X group) (e:R->X->X) s (t:I->X->X) (c:I->R) (P:I->bool).
     module r (G,e) /\ submodule r (G,e) s /\
     (!i. P i ==> module_homomorphism r ((G,e),(G,e)) (t i) /\
                  c i IN ring_carrier r)
     ==> submodule r (G,e) {z | z IN s /\ !i. P i ==> t i z = e (c i) z}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; module_homomorphism;
              group_homomorphism; SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP MODULE_SMUL_ID th) THEN
    MP_TAC(MATCH_MP MODULE_SMUL_INV th) THEN
    MP_TAC(MATCH_MP MODULE_SMUL_MUL th) THEN
    MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

let MLXK_ITER_HOMOMORPHISM = prove
 (`!(r:R ring) (G:X group) (e:R->X->X) f n.
     module_homomorphism r ((G,e),(G,e)) f
     ==> module_homomorphism r ((G,e),(G,e)) (ITER n f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [SUBGOAL_THEN `ITER 0 (f:X->X) = \x. x` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER]; REWRITE_TAC[MODULE_HOMOMORPHISM_ID]];
    SUBGOAL_THEN `ITER (SUC n) (f:X->X) = f o ITER n f` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:X group,e:R->X->X)` THEN ASM_REWRITE_TAC[]]);;

let MLXK_ITER_KERNEL_SUBMODULE = prove
 (`!(r:R ring) (G:X group) (e:R->X->X) s f.
     module r (G,e) /\ submodule r (G,e) s /\
     module_homomorphism r ((G,e),(G,e)) f
     ==> submodule r (G,e) {z | z IN s /\ ?n. ITER n f z = group_id G}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. module_homomorphism (r:R ring)
         ((G:X group,e:R->X->X),(G,e)) (ITER n (f:X->X))`
  MP_TAC THENL [ASM_MESON_TAC[MLXK_ITER_HOMOMORPHISM]; ALL_TAC] THEN
  UNDISCH_TAC `submodule (r:R ring) (G:X group,e:R->X->X) (s:X->bool)` THEN
  REWRITE_TAC[submodule; subgroup_of; module_homomorphism;
              group_homomorphism; SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN DISCH_THEN(LABEL_TAC "it") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    EXISTS_TAC `0` THEN REWRITE_TAC[ITER];
    X_GEN_TAC `x:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`))) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `n + m:num` THEN
    SUBGOAL_THEN
     `ITER (n + m) f (x:X) = group_id G /\ ITER (n + m) f (y:X) = group_id G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBST1_TAC(SPECL [`n:num`; `m:num`] ADD_SYM); ALL_TAC] THEN
      REWRITE_TAC[GSYM ITER_ADD] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]];
    MAP_EVERY X_GEN_TAC [`a:R`; `x:X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 2. THE PART OF A LEVEL: the parabolic classes of Gamma_0(L) over rk with  *)
(* T_l = c l for the primes l outside sp. It is a submodule, and so is the   *)
(* generalized kernel of a Hecke operator in it.                             *)
(* ========================================================================= *)

let ml_xi_part = new_definition
 `ml_xi_part (rk:K ring) L (sp:num->bool) (c:num->K) =
        {z | z IN period_parabolic_homs
                   (cohcarrier_gamma_h L
                     (group_carrier(unit_group(integer_mod_ring L))))
                   (ring_module rk) /\
             !l. prime l /\ ~(l IN sp)
                 ==> cohcarrier_hecke_t L
                       (group_carrier(unit_group(integer_mod_ring L))) l
                       (ring_module rk) z =
                     SND(cohcarrier_h1 L
                           (group_carrier(unit_group(integer_mod_ring L)))
                           (ring_module rk))
                        (c l) z}`;;

let MLXK_PART_SUBMODULE = prove
 (`!(rk:K ring) L sp c.
     (!l. prime l /\ ~(l IN sp) ==> c l IN ring_carrier rk)
     ==> submodule rk
           (cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
              (ring_module rk))
           (ml_xi_part rk L sp c) /\
         (!q. ~(q = 0)
              ==> submodule rk
                    (cohcarrier_h1 L
                       (group_carrier(unit_group(integer_mod_ring L)))
                       (ring_module rk))
                    {z | z IN ml_xi_part rk L sp c /\
                         ?n. ITER n
                              (cohcarrier_hecke_t L
                                (group_carrier(unit_group
                                  (integer_mod_ring L))) q
                                (ring_module rk)) z =
                             group_id(FST(cohcarrier_h1 L
                               (group_carrier(unit_group
                                 (integer_mod_ring L)))
                               (ring_module rk)))})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
                 `rk:K ring`] MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ~(l = 0)
        ==> module_homomorphism rk
             (cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
                (ring_module rk),
              cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
                (ring_module rk))
             (cohcarrier_hecke_t L
               (group_carrier(unit_group(integer_mod_ring L))) l
               (ring_module (rk:K ring)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rk:K ring`; `L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
      `l:num`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`]
     COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rk:K ring`;
      `FST(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
             (ring_module (rk:K ring)))`;
      `SND(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
             (ring_module (rk:K ring)))`;
      `period_parabolic_homs
         (cohcarrier_gamma_h L
           (group_carrier(unit_group(integer_mod_ring L))))
         (ring_module (rk:K ring))`;
      `\l:num. cohcarrier_hecke_t L
                (group_carrier(unit_group(integer_mod_ring L))) l
                (ring_module (rk:K ring))`;
      `c:num->K`; `\l:num. prime l /\ ~(l IN sp)`]
     MLXK_EIGEN_SUBMODULE) THEN
    REWRITE_TAC[PAIR; ml_xi_part] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[PRIME_0];
    DISCH_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rk:K ring`;
      `FST(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
             (ring_module (rk:K ring)))`;
      `SND(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
             (ring_module (rk:K ring)))`;
      `ml_xi_part (rk:K ring) L sp c`;
      `cohcarrier_hecke_t L
         (group_carrier(unit_group(integer_mod_ring L))) q
         (ring_module (rk:K ring))`]
     MLXK_ITER_KERNEL_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 3. THE RAISING COMBINATION ON THE PARTS. up is linear, maps the part of   *)
(* the level M into the part of the level M q^2, and U_q kills its image.    *)
(* ========================================================================= *)

let MLXK_UP_KILLED = REWRITE_RULE[GSYM mlrsq_up]
  MLRCOMB_HECKE_T_COMB_EQ_ZERO;;

let MLXK_UP_HECKE = REWRITE_RULE[GSYM mlrsq_up]
  MLRCOMB_COMB_HECKE_T_COMM;;

let MLXK_UP_PARABOLIC = REWRITE_RULE[GSYM mlrsq_up]
  MLRCOMB_COMB_MEM_PARABOLIC_HOMS;;

let MLXK_DOWN_UP = REWRITE_RULE[GSYM mlrsq_up; GSYM mlrsq_down]
  MLRCOMB_COMB_ADJ_COMB;;

let MLXK_UP_PART = prove
 (`!(rk:K ring) M q sp c.
     ~(M = 0) /\ prime q /\ ~(q divides M) /\ q IN sp /\
     (!l. prime l /\ ~(l IN sp) ==> c l IN ring_carrier rk)
     ==> module_homomorphism rk
           (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
              (ring_module rk),
            cohcarrier_h1 (M * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
              (ring_module rk))
           (mlrsq_up rk M q (ring_module rk)) /\
         (!y. y IN ml_xi_part rk M sp c
              ==> mlrsq_up rk M q (ring_module rk) y IN
                  ml_xi_part rk (M * q EXP 2) sp c /\
                  cohcarrier_hecke_t (M * q EXP 2)
                    (group_carrier(unit_group
                      (integer_mod_ring (M * q EXP 2)))) q
                    (ring_module rk)
                    (mlrsq_up rk M q (ring_module rk) y) =
                  group_id(FST(cohcarrier_h1 (M * q EXP 2)
                    (group_carrier(unit_group
                      (integer_mod_ring (M * q EXP 2))))
                    (ring_module rk))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLRSQ_LEVEL_LE_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
    `M:num`; `q:num`] MLRSQ_UP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `rk:K ring`] MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  REWRITE_TAC[ml_xi_part; IN_ELIM_THM] THEN
  X_GEN_TAC `y:int^2^2->K` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2->K) IN group_carrier(FST(cohcarrier_h1 M
       (group_carrier(unit_group(integer_mod_ring M))) (ring_module rk)))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
      `M:num`; `q:num`; `y:int^2^2->K`] MLXK_UP_PARABOLIC) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
      `M:num`; `q:num`; `l:num`; `y:int^2^2->K`] MLXK_UP_HECKE) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
      `M:num`; `q:num`; `y:int^2^2->K`] MLXK_UP_KILLED) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]]);;

(* ========================================================================= *)
(* 4. INJECTIVITY ON THE PART. The data of a system: a field rk of           *)
(* characteristic 0, a normalized newform f0 of a level M0 dividing L, and   *)
(* its eigenvalues outside sp carried into rk as c. On the part of the       *)
(* level M the operator T_q, q prime to M, is a scalar a with                *)
(* a^2 <> (q + 1)^2, and down o up = (q - 1)((q + 1)^2 - T_q T_q).           *)
(* ========================================================================= *)

let ml_xi_system = new_definition
 `ml_xi_system (rk:K ring) L (sp:num->bool) (c:num->K) M0
               (f0:complex->complex) (e:complex->K) <=>
        ~(L = 0) /\ FINITE sp /\
        (!q. prime q /\ q divides L ==> q IN sp) /\
        field rk /\ ring_char rk = 0 /\
        M0 divides L /\ newform M0 2 f0 /\
        qcoefficient (&1) f0 1 = Cx(&1) /\
        gamma0_normalized_eigenform M0 2 f0 /\
        ring_monomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},
          rk) e /\
        (!l. prime l /\ ~(l IN sp) ==> e (qcoefficient (&1) f0 l) = c l)`;;

let MLXK_SCALAR_INJECTIVE = prove
 (`!(r:R ring) G (e:R->X->X) s x.
     field r /\ module r (G,e) /\ s IN ring_carrier r /\ ~(s = ring_0 r) /\
     x IN group_carrier G /\ e s x = group_id G
     ==> x = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_MUL_SMUL th) THEN
    ASSUME_TAC(MATCH_MP MODULE_SMUL_ID th) THEN
    ASSUME_TAC(MATCH_MP MODULE_1_SMUL th)) THEN
  SUBGOAL_THEN `(x:X) = e (ring_mul r (ring_inv r s) (s:R)) x`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV]; ASM_SIMP_TAC[RING_INV]]);;

let MLXK_UP_INJECTIVE = mlxi_prove
 (`!(rk:K ring) M q sp c M0 f0 e.
     ml_xi_system rk M sp c M0 f0 e /\ prime q /\ ~(q divides M)
     ==> !y. y IN ml_xi_part rk M sp c /\
             mlrsq_up rk M q (ring_module rk) y =
             group_id(FST(cohcarrier_h1 (M * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
               (ring_module rk)))
             ==> y = group_id(FST(cohcarrier_h1 M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module rk)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_xi_system] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `sp:num->bool`; `rk:K ring`; `c:num->K`; `M0:num`;
    `f0:complex->complex`; `e:complex->K`; `q:num`] ML_DGOOD_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tq" o CONJUNCT2)))) THEN
  X_GEN_TAC `y:int^2^2->K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE RAND_CONV [ml_xi_part]) THEN
  USE_THEN "tq" (MP_TAC o SPEC `y:int^2^2->K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `rk:K ring`] MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2->K) IN group_carrier(FST(cohcarrier_h1 M
       (group_carrier(unit_group(integer_mod_ring M))) (ring_module rk)))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
    `M:num`] MLRSQ_H1_MODULE) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q = 1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLRSQ_LEVEL_LE_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) q
      (ring_module rk)
      (SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module rk)) a (y:int^2^2->K)) =
    SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module rk)) a
     (SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module rk)) a y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rk:K ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `q:num`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`]
     COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    CARRIER_SUBGROUP_OF] THEN
    GEN_REWRITE_TAC LAND_CONV [MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:K`; `y:int^2^2->K`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mlrsq_down rk M q (ring_module rk)
     (group_id(FST(cohcarrier_h1 (M * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
        (ring_module rk)))) =
    group_id(FST(cohcarrier_h1 M
        (group_carrier(unit_group(integer_mod_ring M)))
        (ring_module (rk:K ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
      `M:num`; `q:num`] MLRSQ_DOWN_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    GEN_REWRITE_TAC LAND_CONV [MODULE_HOMOMORPHISM_GEN] THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `ring_additive_group (rk:K ring)`; `ring_mul (rk:K ring)`;
    `M:num`; `q:num`; `y:int^2^2->K`] MLXK_DOWN_UP) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`rk:K ring`;
    `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
           (ring_module (rk:K ring)))`;
    `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
           (ring_module (rk:K ring)))`;
    `ring_mul rk (ring_sub rk (ring_of_num rk q) (ring_1 rk))
       (ring_sub rk
         (ring_pow rk (ring_add rk (ring_of_num rk q) (ring_1 rk)) 2)
         (ring_mul rk a (a:K)))`;
    `y:int^2^2->K`] MLXK_SCALAR_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub rk (ring_of_num rk q) (ring_1 rk) IN ring_carrier rk /\
    ring_pow rk (ring_add rk (ring_of_num rk q) (ring_1 rk)) 2 IN
    ring_carrier rk /\
    ring_mul rk a (a:K) IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_OF_NUM; RING_1;
                 RING_MUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_SUB_EQ_0; RING_OF_NUM; RING_1] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[CONG_MOD_0];
      UNDISCH_TAC
       `~(ring_pow rk (a:K) 2 =
          ring_pow rk (ring_of_num rk (q + 1)) 2)` THEN
      REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
      MP_TAC(ISPECL [`rk:K ring`; `a:K`] RING_POW_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[]];
    MP_TAC(ISPECL
     [`rk:K ring`;
      `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (ring_module (rk:K ring)))`;
      `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (ring_module (rk:K ring)))`] MODULE_MUL_SMUL) THEN
    MP_TAC(ISPECL
     [`rk:K ring`;
      `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (ring_module (rk:K ring)))`;
      `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (ring_module (rk:K ring)))`] MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUB]]);;

(* ========================================================================= *)
(* 5. THE COUNT. An injective linear map between two spaces over a field     *)
(* with bases of the same finite size is onto; for submodules p, w of two    *)
(* modules and a linear map that maps p into w and is injective on p: if p   *)
(* and w have bases of the same finite size then w is the image of p.        *)
(* ========================================================================= *)

let MLXK_IMAGE_BY_COUNT = prove
 (`!(r:R ring) (G:X group) (e:R->X->X) (G':Y group) (e':R->Y->Y) f b b'.
     field r /\ module r (G,e) /\ module r (G',e') /\
     module_monomorphism r ((G,e),(G',e')) f /\
     module_basis r (G,e) b /\ module_basis r (G',e') b' /\
     FINITE b /\ FINITE b' /\ CARD b = CARD b'
     ==> IMAGE f (group_carrier G) = group_carrier G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:X->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_independent r (G':Y group,e':R->Y->Y) (IMAGE (f:X->Y) b)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_MONOMORPHISM_BASIS_IMAGE_INDEPENDENT THEN
    EXISTS_TAC `(G:X group,e:R->X->X)` THEN
    ASM_REWRITE_TAC[module_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (f:X->Y) b) = CARD (b':Y->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_monomorphism (G:X group,G':Y group) f` THEN
    REWRITE_TAC[group_monomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_basis r (G':Y group,e':R->Y->Y) (IMAGE (f:X->Y) b)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_CARD_EQ_DIMENSION THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
      EXISTS_TAC `b':Y->bool` THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[module_basis] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:X group`; `e:R->X->X`; `G':Y group`; `e':R->Y->Y`;
    `f:X->Y`; `b:X->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC `module_basis r (G:X group,e:R->X->X) b` THEN
  SIMP_TAC[module_basis]);;

let MLXK_KERNEL_BY_COUNT = prove
 (`!(r:R ring) (G:X group) (e:R->X->X) (G':Y group) (e':R->Y->Y)
    f p w b b' n.
     field r /\ module r (G,e) /\ module r (G',e') /\
     submodule r (G,e) p /\ submodule r (G',e') w /\
     module_homomorphism r ((G,e),(G',e')) f /\
     (!y. y IN p ==> f y IN w) /\
     (!y. y IN p /\ f y = group_id G' ==> y = group_id G) /\
     module_basis r (subgroup_generated G p,e) b /\
     module_basis r (subgroup_generated G' w,e') b' /\
     b HAS_SIZE n /\ b' HAS_SIZE n
     ==> IMAGE f p = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `subgroup_generated G (p:X->bool)`; `e:R->X->X`;
    `subgroup_generated G' (w:Y->bool)`; `e':R->Y->Y`; `f:X->Y`;
    `b:X->bool`; `b':Y->bool`] MLXK_IMAGE_BY_COUNT) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G (p:X->bool)) = p /\
    group_carrier(subgroup_generated G' (w:Y->bool)) = w`
  (fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THENL
   [ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_SUBMODULE];
    ASM_SMT_TAC[MODULE_SUBMODULE];
    REWRITE_TAC[module_monomorphism] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`;
        `(subgroup_generated G (p:X->bool),e):X group#(R->X->X)`;
        `(G':Y group,e':R->Y->Y)`; `w:Y->bool`; `f:X->Y`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`r:R ring`; `(G:X group,e:R->X->X)`; `(G':Y group,e':R->Y->Y)`;
          `p:X->bool`; `f:X->Y`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        ASM_REWRITE_TAC[FST; SND];
        ASM SET_TAC[]];
      REWRITE_TAC[module_homomorphism; GROUP_MONOMORPHISM_ALT] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      ASM_MESON_TAC[]]]);;

(* The part with one more condition, and the two sets of divisors.           *)

let MLXK_PART_AND = prove
 (`!(rk:K ring) L sp c (P:(int^2^2->K)->bool).
     {z | z IN period_parabolic_homs
                (cohcarrier_gamma_h L
                  (group_carrier(unit_group(integer_mod_ring L))))
                (ring_module rk) /\
          (!l. prime l /\ ~(l IN sp)
               ==> cohcarrier_hecke_t L
                     (group_carrier(unit_group(integer_mod_ring L))) l
                     (ring_module rk) z =
                   SND(cohcarrier_h1 L
                         (group_carrier(unit_group(integer_mod_ring L)))
                         (ring_module rk))
                      (c l) z) /\
          P z} =
     {z | z IN ml_xi_part rk L sp c /\ P z}`,
  REWRITE_TAC[EXTENSION; ml_xi_part; IN_ELIM_THM; CONJ_ASSOC]);;

let MLXK_DIVISOR_SETS = prove
 (`!M M0 q.
     ~(M = 0) /\ M0 divides M /\ prime q /\ ~(q divides M)
     ==> {d | d divides (M * q EXP 2) DIV M0 /\ ~(q divides d)} =
         {d | d divides M DIV M0}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; EXP_2] THEN X_GEN_TAC `d:num` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!d t q. coprime(q,d) /\ d divides t * q * q ==> d divides t`) THEN
    EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    DISCH_TAC THEN ASM_SIMP_TAC[DIVIDES_RMUL] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(q divides M0 * t)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!q d t m. q divides d /\ d divides t ==> q divides m * t`) THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 6. THE OLD EIGENSPACE. The image of the part of the level M under up is   *)
(* the generalized kernel of U_q in the part of the level M q^2; so a class  *)
(* of that part which U_q kills is up y for a class y of the part of M.      *)
(* ========================================================================= *)

let ML_XI_KER = mlxi_prove
 (`!(rk:K ring) M q sp c M0 f0 e.
     ml_xi_system rk M sp c M0 f0 e /\ prime q /\ ~(q divides M) /\ q IN sp
     ==> IMAGE (mlrsq_up rk M q (ring_module rk)) (ml_xi_part rk M sp c) =
         {z | z IN ml_xi_part rk (M * q EXP 2) sp c /\
              ?n. ITER n
                   (cohcarrier_hecke_t (M * q EXP 2)
                     (group_carrier(unit_group
                       (integer_mod_ring (M * q EXP 2)))) q
                     (ring_module rk)) z =
                  group_id(FST(cohcarrier_h1 (M * q EXP 2)
                    (group_carrier(unit_group
                      (integer_mod_ring (M * q EXP 2))))
                    (ring_module rk)))} /\
         (!x. x IN ml_xi_part rk (M * q EXP 2) sp c /\
              cohcarrier_hecke_t (M * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
                q (ring_module rk) x =
              group_id(FST(cohcarrier_h1 (M * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
                (ring_module rk)))
              ==> ?y. y IN ml_xi_part rk M sp c /\
                      mlrsq_up rk M q (ring_module rk) y = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ml_xi_system]) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `sp:num->bool`; `rk:K ring`; `c:num->K`; `M0:num`;
    `f0:complex->complex`; `e:complex->K`] MLDM_C_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cl")] THEN
  MP_TAC(ISPECL
   [`M:num`; `sp:num->bool`; `rk:K ring`; `c:num->K`; `M0:num`;
    `f0:complex->complex`; `e:complex->K`; `{}:num->bool`; `{}:num->bool`;
    `c:num->K`; `c:num->K`] ML_DMULT_LN) THEN
  REWRITE_TAC[NOT_IN_EMPTY; GSYM ml_xi_part] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bm:(int^2^2->K)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bm") (LABEL_TAC "sm"))) THEN
  MP_TAC(ISPECL
   [`M * q EXP 2`; `sp:num->bool`; `rk:K ring`; `c:num->K`; `M0:num`;
    `f0:complex->complex`; `e:complex->K`; `{q:num}`; `{}:num->bool`;
    `c:num->K`; `c:num->K`] ML_DMULT_LN) THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_SING; FORALL_UNWIND_THM2; MLXK_PART_AND] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      ASM_SIMP_TAC[DIVIDES_RMUL];
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[ARITH_RULE `q EXP 3 = q * q EXP 2`] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL2_EQ; EXP_EQ_0; ARITH_EQ]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLXK_DIVISOR_SETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `bl:(int^2^2->K)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bl") (LABEL_TAC "sl"))) THEN
  MP_TAC(ISPECL [`rk:K ring`; `M:num`; `sp:num->bool`; `c:num->K`]
    MLXK_PART_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`rk:K ring`; `M * q EXP 2`; `sp:num->bool`; `c:num->K`]
    MLXK_PART_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:K ring`; `M:num`; `q:num`; `sp:num->bool`; `c:num->K`]
    MLXK_UP_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `M:num`; `q:num`; `sp:num->bool`; `c:num->K`; `M0:num`;
    `f0:complex->complex`; `e:complex->K`] MLXK_UP_INJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `rk:K ring`] MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`M * q EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))`;
    `rk:K ring`] MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rk:K ring`;
      `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (ring_module (rk:K ring)))`;
      `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (ring_module (rk:K ring)))`;
      `FST(cohcarrier_h1 (M * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
             (ring_module (rk:K ring)))`;
      `SND(cohcarrier_h1 (M * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
             (ring_module (rk:K ring)))`;
      `mlrsq_up rk M q (ring_module (rk:K ring))`;
      `ml_xi_part (rk:K ring) M sp c`;
      `{z | z IN ml_xi_part (rk:K ring) (M * q EXP 2) sp c /\
            ?n. ITER n
                 (cohcarrier_hecke_t (M * q EXP 2)
                   (group_carrier(unit_group
                     (integer_mod_ring (M * q EXP 2)))) q
                   (ring_module rk)) z =
                group_id(FST(cohcarrier_h1 (M * q EXP 2)
                  (group_carrier(unit_group
                    (integer_mod_ring (M * q EXP 2))))
                  (ring_module rk)))}`;
      `bm:(int^2^2->K)->bool`; `bl:(int^2^2->K)->bool`;
      `2 * CARD {d | d divides M DIV M0}`] MLXK_KERNEL_BY_COUNT) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:int^2^2->K` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[num_CONV `1`; ITER] THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `x:int^2^2->K` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:int^2^2->K) IN
      IMAGE (mlrsq_up rk M q (ring_module rk)) (ml_xi_part rk M sp c)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `1` THEN
      REWRITE_TAC[num_CONV `1`; ITER] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]]]);;

the_interface := ml_aut_xi_ker_saved_interface;;
type_invention_error := ml_aut_xi_ker_saved_tie;;
