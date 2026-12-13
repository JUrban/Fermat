(* ========================================================================= *)
(* The q-old comparison at Taylor-Wiles levels for the twisted cohomology    *)
(* slice modules. For one prime q (q not in S, q not dividing N, q = 1 in    *)
(* the residue field k) and a root a of X^2 - T_q X + q<q> in k with 2 a <>  *)
(* T_q, the restriction of scalars of the level N slice module               *)
(* cohcarrier_ml_at (units cohcarrier_tw_units p N Tp, theta thetabar,       *)
(* trivial on the diamonds) is isomorphic to the level N * q slice module    *)
(* with U_q sent to a, compatibly with the operators T_l (l prime, not in    *)
(* S, not dividing N * q) and the diamonds (COHCARRIER_ML_AT_TW_QOLD_STEP);  *)
(* by induction over a finite set Q of such primes the same holds at the     *)
(* level cohcarrier_tw_level N Q (COHCARRIER_ML_AT_TW_QOLD_EQUIV), the       *)
(* conclusion of the q-old                                                   *)
(* comparison hypothesis of the level-lowering route.                        *)
(*                                                                           *)
(* The proofs use local helper lemmas: the removal and the addition of       *)
(* generators of the slice modules, the twin actions, the Atkin-Lehner       *)
(* engine instance at q, the reindexing of the generators and the            *)
(* restriction of the slice modules to a smaller level.                      *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/cohlevel.ml";;
needs "FLT/cohlevelmaps.ml";;
needs "FLT/cohlower.ml";;
needs "FLT/cohatkinlehner_card.ml";;
needs "Multivariate/transcendentals.ml";;
needs "FLT/twdiamond.ml";;
needs "FLT/heckedatamlequiv.ml";;
needs "FLT/heckedatamlprod.ml";;
needs "FLT/cohh1fg.ml";;
needs "FLT/heckediacomm.ml";;
needs "FLT/twringcomplete.ml";;
needs "FLT/restrictscalars.ml";;
needs "FLT/heckeopcomm.ml";;
needs "FLT/cohpairing.ml";;

(* ========================================================================= *)
(* COHCARRIER_ML_AT_TW_QOLD_STEP: one prime q, level N to level N * q.       *)
(* ========================================================================= *)

let COHCARRIER_ML_AT_TW_QOLD_STEP =
  let twq_tw_units_pre_h = (prove
   (`!(p:num) (N:num) (q:num) (Tp:num->bool).
       ~(N = 0) /\ (!v. v IN Tp ==> v divides N)
       ==> cohcarrier_tw_units p (N * q) Tp =
           cohcarrier_pre_h N q (cohcarrier_tw_units p N Tp)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_tw_units; cohcarrier_pre_h; EXTENSION; IN_ELIM_THM]
      THEN
    X_GEN_TAC `u:int` THEN
    ASM_CASES_TAC `(u:int) IN group_carrier(unit_group(integer_mod_ring (N *
      q)))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:int) rem &N IN group_carrier(unit_group(integer_mod_ring
      N))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`N * q:num`; `N:num`] COHCARRIER_UNIT_GROUP_REDUCTION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `!v c. v IN Tp
            ==> ((((u:int) rem &N) pow c == &1) (mod &v) <=>
                 (u pow c == &1) (mod &v))`
     (fun th -> SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!x y n:int. (x == y) (mod n) ==> ((x == &1) (mod n) <=> (y == &1) (mod
       n))`) THEN
    MATCH_MP_TAC INT_CONG_POW THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!x y n m:int. (x == y) (mod n) /\ m divides n ==> (x == y) (mod m)`) THEN
    EXISTS_TAC `&N:int` THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL; GSYM num_divides] THEN
    ASM_SIMP_TAC[])) in
  let twq_op_family_comm = (prove
   (`!(r:R ring) (M:num) (H:int->bool) (S:num->bool) (V:B group) (e:R->B->B)
      (g:num+int) (g':num+int) (f:int^2^2->B).
       ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
       module r (V,e) /\
       g IN cohcarrier_gens M S /\ g' IN cohcarrier_gens M S /\
       f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
       ==> cohcarrier_op_family M H (V,e) g
             (cohcarrier_op_family M H (V,e) g' f) =
           cohcarrier_op_family M H (V,e) g'
             (cohcarrier_op_family M H (V,e) g f)`,
    (* FLT/heckeopcomm.ml *)
    ACCEPT_TAC COHCARRIER_OP_FAMILY_COMM)) in
  let twq_i_deg_diamond = (prove
   (`!(r:R ring) M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
      (u:int) (f:int^2^2->B).
          ~(M = 0) /\ ~(q = 0) /\
          H subgroup_of unit_group(integer_mod_ring M) /\
          H' subgroup_of unit_group(integer_mod_ring(M * q)) /\
          cohcarrier_level_le M (M * q) H H' 1 /\ module r (V,e) /\
          u IN group_carrier(unit_group(integer_mod_ring(M * q))) /\
          f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
          ==> cohcarrier_i_deg (M * q) H' 1
                (cohcarrier_diamond M H (u rem &M) f) =
              cohcarrier_diamond (M * q) H' u
                (cohcarrier_i_deg (M * q) H' 1 f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M * q:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE)
        THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:int^2^2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 (M * q)` THEN
      REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM; GSYM INT_OF_NUM_MUL] THEN
      MESON_TAC[INTEGER_RULE `!a b c:int. a * b divides c ==> a divides c`];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_int (integer_mod_ring M) ((s:int^2^2)$2$2) = u rem &M`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_of_int (integer_mod_ring (M * q)) ((s:int^2^2)$2$2) = u` THEN
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `M * q:num`; `H:int->bool`;
      `H':int->bool`; `1:num`; `V:B group`; `e:R->B->B`]
      COHCARRIER_I_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M * q:num`; `H':int->bool`; `V:B group`;
      `e:R->B->B`; `u:int`; `s:int^2^2`;
      `cohcarrier_i_deg (M * q) (H':int->bool) 1 (f:int^2^2->B)`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `u rem &M:int`; `s:int^2^2`; `f:int^2^2->B`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC COHCARRIER_I_DEG_DIAMOND_RAW_COMM THEN
    ASM_REWRITE_TAC[ARITH_EQ; INT_DIVIDES_1] THEN
    REWRITE_TAC[cohcarrier_conj_lower; INT_MUL_RID; INT_DIV_1] THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND])) in
  let twq_j_deg_diamond = (prove
   (`!(r:R ring) M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
      (u:int) (f:int^2^2->B).
          ~(M = 0) /\ ~(q = 0) /\
          H subgroup_of unit_group(integer_mod_ring M) /\
          H' subgroup_of unit_group(integer_mod_ring(M * q)) /\
          cohcarrier_level_le M (M * q) H H' 1 /\ module r (V,e) /\
          u IN group_carrier(unit_group(integer_mod_ring(M * q))) /\
          f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
          ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
                (cohcarrier_diamond (M * q) H' u f) =
              cohcarrier_diamond M H (u rem &M)
                (cohcarrier_j_deg M H (M * q) H' 1 (V,e) f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M * q:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE)
        THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:int^2^2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 (M * q)` THEN
      REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM; GSYM INT_OF_NUM_MUL] THEN
      MESON_TAC[INTEGER_RULE `!a b c:int. a * b divides c ==> a divides c`];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_int (integer_mod_ring M) ((s:int^2^2)$2$2) = u rem &M`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_of_int (integer_mod_ring (M * q)) ((s:int^2^2)$2$2) = u` THEN
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `M * q:num`;
      `H':int->bool`; `1:num`; `V:B group`; `e:R->B->B`]
      COHCARRIER_J_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_EQ_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M * q:num`; `H':int->bool`; `V:B group`;
      `e:R->B->B`; `u:int`; `s:int^2^2`; `f:int^2^2->B`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `u rem &M:int`; `s:int^2^2`;
      `cohcarrier_j_deg M (H:int->bool) (M * q) (H':int->bool) 1
         (V:B group,e:R->B->B) (f:int^2^2->B)`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_J_DEG_DIAMOND_RAW_COMM THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_EQ_0] THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[])) in
  let twq_to_ml_div_ideal = (prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:H->bool) op (k:K ring)
      (alg:A->K) thetabar (m:A->bool) x y.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          x IN group_carrier V /\ y IN group_carrier V /\
          cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar x =
          cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar y
          ==> cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar
                (group_div V x y) IN
              module_ideal_product r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                (\a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier (poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a))))
               m (group_carrier
                   (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                       thetabar)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`]
      COHCARRIER_HECKEDATA_ML_BASICS) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`]
      MODULE_COHCARRIER_HECKEDATA_ML) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [module_homomorphism]) THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      MP_TAC(SPECL [`x:B`; `y:B`] (MATCH_MP GROUP_HOMOMORPHISM_DIV th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `cohcarrier_heckedata_to_ml (r:A ring) (V,(e:A->B->B))
      (gens:H->bool) op (k:K ring) (alg:A->K) thetabar (y:B) IN group_carrier
      (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL] THEN
    REWRITE_TAC[MODULE_IDEAL_PRODUCT_GEN] THEN MATCH_MP_TAC MODULE_SPAN_0 THEN
    MP_TAC(ISPECL [`r:A ring`;
      `ring_localization (poly_ring (r:A ring) (gens:H->bool))
        (ring_carrier (poly_ring r gens) DIFF
         cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar)`;
      `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (ring_carrier (poly_ring r gens) DIFF
         cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar) o
       poly_const r`;
      `FST(cohcarrier_heckedata_ml (r:A ring) (V,(e:A->B->B)) (gens:H->bool)
            op (k:K ring) (alg:A->K) thetabar)`;
      `SND(cohcarrier_heckedata_ml (r:A ring) (V,(e:A->B->B)) (gens:H->bool)
            op (k:K ring) (alg:A->K) thetabar)`]
     MODULE_RESTRICT_SCALARS) THEN
    REWRITE_TAC[o_THM; PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_FRACTIONATE]))
      in
  let twq_remove_gen = (prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:H->bool) op op' (k:K ring)
      (alg:A->K) thetabar thetabar' h0 z0 (m:A->bool).
          noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
          adically_complete r m /\ module r (V,e) /\
          finitely_generated_module r (V,e) /\
          (!g. g IN h0 INSERT gens
               ==> module_homomorphism r ((V,e),(V,e)) (op' g)) /\
          (!g g' x. g IN h0 INSERT gens /\ g' IN h0 INSERT gens /\
                    x IN group_carrier V
                    ==> op' g (op' g' x) = op' g' (op' g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          IMAGE alg (ring_carrier r) = ring_carrier k /\
          (!g. g IN h0 INSERT gens ==> thetabar' g IN ring_carrier k) /\
          ~(h0 IN gens) /\ (!g. g IN gens ==> op g = op' g) /\
          (!g. g IN gens ==> thetabar g = thetabar' g) /\
          z0 IN ring_carrier(poly_ring r gens) /\
          thetabar' h0 = poly_extend (r,k) alg thetabar z0 /\
          (!v. v IN group_carrier V
               ==> cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar
                     (op' h0 v) =
                   cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar
                     (cohcarrier_heckedata_op_alg_hom r (V,e) gens op z0 v))
          ==> ?f. module_isomorphism r
                   ((FST(cohcarrier_heckedata_ml r (V,e) (h0 INSERT gens) op' k
                          alg thetabar'),
                     (\a. SND(cohcarrier_heckedata_ml r (V,e) (h0 INSERT gens)
                               op' k alg thetabar')
                          (ring_fractionate (poly_ring r (h0 INSERT gens))
                            (ring_carrier (poly_ring r (h0 INSERT gens)) DIFF
                             cohcarrier_heckedata_mtheta r (h0 INSERT gens) k
                               alg thetabar')
                            (poly_const r a)))),
                    FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                    (\a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                              thetabar)
                         (ring_fractionate (poly_ring r gens)
                           (ring_carrier (poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thetabar)
                           (poly_const r a)))) f /\
                  (!g x. g IN gens /\
                         x IN group_carrier(FST(cohcarrier_heckedata_ml r (V,e)
                                (h0 INSERT gens) op' k alg thetabar'))
                         ==> f (SND(cohcarrier_heckedata_ml r (V,e)
                                  (h0 INSERT gens) op' k alg thetabar')
                                 (ring_fractionate (poly_ring r (h0 INSERT
                                     gens))
                                   (ring_carrier (poly_ring r (h0 INSERT gens))
                                    DIFF cohcarrier_heckedata_mtheta r
                                           (h0 INSERT gens) k alg thetabar')
                                   (poly_var r g)) x) =
                             SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                  thetabar)
                               (ring_fractionate (poly_ring r gens)
                                 (ring_carrier (poly_ring r gens) DIFF
                                  cohcarrier_heckedata_mtheta r gens k alg
                                    thetabar)
                                 (poly_var r g)) (f x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!g. g IN gens ==> module_homomorphism (r:A ring)
                           ((V:B group,(e:A->B->B)),(V,e)) ((op:H->B->B) g)) /\
      (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                ==> op g (op g' x) = op g' (op g x)) /\
      (!g. g IN gens ==> (thetabar:H->K) g IN ring_carrier (k:K ring))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_INSERT] THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
        ASM_REWRITE_TAC[IN_INSERT] THEN NO_TAC);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`; `(h0:H) INSERT gens`; `op':H->B->B`; `k:K ring`;
      `alg:A->K`; `thetabar:H->K`; `thetabar':H->K`; `I:H->H`; `h0:H`;
      `z0:(H->num)->A`; `SUC 0`; `m:A->bool`]
      COHCARRIER_HECKEDATA_EXISTS_LINEAR_EQUIV_ML_OF_TO_ML_OP_SUB_POW) THEN
    REWRITE_TAC[IMAGE_I; I_THM; ITER] THEN BETA_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL [MESON_TAC[]; ASM_SMT_TAC[]; ASM_SMT_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN MATCH_MP_TAC twq_to_ml_div_ideal THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `module_homomorphism (r:A ring)
        ((V:B group,(e:A->B->B)),(V,e)) ((op':H->B->B) h0)` MP_TAC THENL
       [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
        `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`]
        COHCARRIER_HECKEDATA_ML_BASICS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(SMT[module_def]
       `module (poly_ring (r:A ring) (gens:H->bool))
          (V:B group,(f:((H->num)->A)->B->B)) /\
        z IN ring_carrier(poly_ring r gens) /\ v IN group_carrier V
        ==> f z v IN group_carrier V`) THEN
      ASM_REWRITE_TAC[]])) in
  let twq_remove_twin = (prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:H->bool) op op' (k:K ring)
      (alg:A->K) thetabar thetabar' h0 g1 (m:A->bool).
          noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
          adically_complete r m /\ module r (V,e) /\
          finitely_generated_module r (V,e) /\
          (!g. g IN h0 INSERT gens
               ==> module_homomorphism r ((V,e),(V,e)) (op' g)) /\
          (!g g' x. g IN h0 INSERT gens /\ g' IN h0 INSERT gens /\
                    x IN group_carrier V
                    ==> op' g (op' g' x) = op' g' (op' g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          IMAGE alg (ring_carrier r) = ring_carrier k /\
          (!g. g IN h0 INSERT gens ==> thetabar' g IN ring_carrier k) /\
          ~(h0 IN gens) /\ (!g. g IN gens ==> op g = op' g) /\
          (!g. g IN gens ==> thetabar g = thetabar' g) /\
          g1 IN gens /\ thetabar' h0 = thetabar g1 /\
          (!v. v IN group_carrier V ==> op' h0 v = op g1 v)
          ==> ?f. module_isomorphism r
                   ((FST(cohcarrier_heckedata_ml r (V,e) (h0 INSERT gens) op' k
                          alg thetabar'),
                     (\a. SND(cohcarrier_heckedata_ml r (V,e) (h0 INSERT gens)
                               op' k alg thetabar')
                          (ring_fractionate (poly_ring r (h0 INSERT gens))
                            (ring_carrier (poly_ring r (h0 INSERT gens)) DIFF
                             cohcarrier_heckedata_mtheta r (h0 INSERT gens) k
                               alg thetabar')
                            (poly_const r a)))),
                    FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                    (\a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                              thetabar)
                         (ring_fractionate (poly_ring r gens)
                           (ring_carrier (poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thetabar)
                           (poly_const r a)))) f /\
                  (!g x. g IN gens /\
                         x IN group_carrier(FST(cohcarrier_heckedata_ml r (V,e)
                                (h0 INSERT gens) op' k alg thetabar'))
                         ==> f (SND(cohcarrier_heckedata_ml r (V,e)
                                  (h0 INSERT gens) op' k alg thetabar')
                                 (ring_fractionate (poly_ring r (h0 INSERT
                                     gens))
                                   (ring_carrier (poly_ring r (h0 INSERT gens))
                                    DIFF cohcarrier_heckedata_mtheta r
                                           (h0 INSERT gens) k alg thetabar')
                                   (poly_var r g)) x) =
                             SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                  thetabar)
                               (ring_fractionate (poly_ring r gens)
                                 (ring_carrier (poly_ring r gens) DIFF
                                  cohcarrier_heckedata_mtheta r gens k alg
                                    thetabar)
                                 (poly_var r g)) (f x))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC twq_remove_gen THEN
    EXISTS_TAC `poly_var (r:A ring) (g1:H)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_INSERT] THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
        ASM_REWRITE_TAC[IN_INSERT] THEN NO_TAC);
      STRIP_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; POLY_EXTEND_VAR] THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR] THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[POLY_VARS_VAR] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[EMPTY_SUBSET; SING_SUBSET];
      MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `alg:A->K`; `thetabar:H->K`;
        `g1:H`] POLY_EXTEND_VAR) THEN ASM_SIMP_TAC[IN_INSERT]])) in
  let twq_add_gens = (prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:H->bool) (op:H->B->B) (k:K ring)
      (alg:A->K) (thetabar:H->K) (m:A->bool).
     noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
     adically_complete r m /\ module r (V,e) /\
     finitely_generated_module r (V,e) /\
     field k /\ ring_homomorphism (r,k) alg /\
     IMAGE alg (ring_carrier r) = ring_carrier k
     ==> !E. FINITE E
             ==> (!g. g IN gens UNION E
                      ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
                 (!g g' x. g IN gens UNION E /\ g' IN gens UNION E /\
                           x IN group_carrier V
                           ==> op g (op g' x) = op g' (op g x)) /\
                 (!g. g IN gens UNION E ==> thetabar g IN ring_carrier k) /\
                 (!g. g IN E
                      ==> ?g1. g1 IN gens /\ thetabar g = thetabar g1 /\
                               !v. v IN group_carrier V ==> op g v = op g1 v)
                 ==> ?f. module_isomorphism r
           ((FST(cohcarrier_heckedata_ml r (V,e) (gens UNION E) op k alg
             thetabar),
            (\a. SND(cohcarrier_heckedata_ml r (V,e) (gens UNION E) op k alg
              thetabar)
              (ring_fractionate (poly_ring r (gens UNION E))
               (ring_carrier (poly_ring r (gens UNION E)) DIFF
                cohcarrier_heckedata_mtheta r (gens UNION E) k alg thetabar)
               (poly_const r a)))),
            (FST(cohcarrier_heckedata_ml r (V,e) (gens) op k alg thetabar),
            (\a. SND(cohcarrier_heckedata_ml r (V,e) (gens) op k alg thetabar)
              (ring_fractionate (poly_ring r (gens))
               (ring_carrier (poly_ring r (gens)) DIFF
                cohcarrier_heckedata_mtheta r (gens) k alg thetabar)
               (poly_const r a))))) f /\
         (!g x. g IN gens /\ x IN group_carrier(FST(cohcarrier_heckedata_ml r
           (V,e) (gens UNION E) op k alg thetabar))
           ==> f (SND(cohcarrier_heckedata_ml r (V,e) (gens UNION E) op k alg
             thetabar)
              (ring_fractionate (poly_ring r (gens UNION E))
               (ring_carrier (poly_ring r (gens UNION E)) DIFF
                cohcarrier_heckedata_mtheta r (gens UNION E) k alg thetabar)
               (poly_var r g)) x) =
               SND(cohcarrier_heckedata_ml r (V,e) (gens) op k alg thetabar)
              (ring_fractionate (poly_ring r (gens))
               (ring_carrier (poly_ring r (gens)) DIFF
                cohcarrier_heckedata_mtheta r (gens) k alg thetabar)
               (poly_var r g)) (f x))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_EMPTY; NOT_IN_EMPTY] THEN STRIP_TAC THEN
      EXISTS_TAC `\x:(B#((H->num)->A))->bool. x` THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_ID];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`h:H`; `s:H->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC)] THEN
    ASM_CASES_TAC `(h:H) IN gens` THENL
     [SUBGOAL_THEN `gens UNION ((h:H) INSERT s) = gens UNION s` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `f:((B#((H->num)->A))->bool)->((B#((H->num)->A))->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `gens UNION ((h:H) INSERT s) = h INSERT (gens UNION s)`
    SUBST_ALL_TAC THENL [SET_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `?g1:H. g1 IN gens /\ (thetabar:H->K) h = thetabar g1 /\
        !v. v IN group_carrier V ==> (op:H->B->B) h v = op g1 v`
    (X_CHOOSE_THEN `g1:H` STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens UNION s:H->bool`;
      `op:H->B->B`; `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`;
      `thetabar:H->K`; `h:H`; `g1:H`; `m:A->bool`] twq_remove_twin) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `f2:((B#((H->num)->A))->bool)->((B#((H->num)->A))->bool)`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\x. (f:((B#((H->num)->A))->bool)->((B#((H->num)->A))->bool))
      ((f2:((B#((H->num)->A))->bool)->((B#((H->num)->A))->bool)) x)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
        MP_TAC(MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ th1 th2)))) THEN
      REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    REPEAT STRIP_TAC) THEN
    (REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f2:((B#((H->num)->A))->bool)->((B#((H->num)->A))->bool)) x IN
       group_carrier(FST(cohcarrier_heckedata_ml (r:A ring) (V:B
         group,e:A->B->B)
         (gens UNION s:H->bool) (op:H->B->B) (k:K ring) (alg:A->K)
           (thetabar:H->K)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
        MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_UNION]]))) in
  let twq_loc_smul_cong = (prove
   (`!(r:A ring) s (M:B group#(A->B->B)) c c' w.
          ring_multsys r s /\ module r M /\
          c IN ring_carrier r /\ c' IN ring_carrier r /\
          (!x. x IN group_carrier(FST M) ==> SND M c x = SND M c' x) /\
          w IN group_carrier(FST(module_localization r s M))
          ==> SND(module_localization r s M) (ring_fractionate r s c) w =
              SND(module_localization r s M) (ring_fractionate r s c') w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(w:(B#A)->bool) IN group_carrier(FST(module_localization (r:A ring) s
                                            (M:B group#(A->B->B))))` THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ring_fractionate] THEN
    SUBGOAL_THEN `ring_1 (r:A ring) IN s` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_multsys]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION; RING_1])) in
  let twq_ml_twin_act = (prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:H->bool) (op:H->B->B) (k:K ring)
      (alg:A->K) (thetabar:H->K) g g1 x.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          g IN gens /\ g1 IN gens /\
          (!v. v IN group_carrier V ==> op g v = op g1 v) /\
          x IN group_carrier(FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                  thetabar))
          ==> SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
               (ring_fractionate (poly_ring r gens)
                 (ring_carrier (poly_ring r gens) DIFF
                  cohcarrier_heckedata_mtheta r gens k alg thetabar)
                 (poly_var r g)) x =
              SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
               (ring_fractionate (poly_ring r gens)
                 (ring_carrier (poly_ring r gens) DIFF
                  cohcarrier_heckedata_mtheta r gens k alg thetabar)
                 (poly_var r g1)) x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`]
      COHCARRIER_HECKEDATA_ML_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:(B#((H->num)->A))->bool) IN
      group_carrier(FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (op:H->B->B) (k:K ring) (alg:A->K) (thetabar:H->K)))`
          THEN
    REWRITE_TAC[cohcarrier_heckedata_ml; cohcarrier_heckedata_module] THEN
    DISCH_TAC THEN MATCH_MP_TAC twq_loc_smul_cong THEN
    ASM_SIMP_TAC[POLY_VAR; RESTRICTION])) in
  let twq_iso_inv_compat = (prove
   (`!(r:A ring) (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) f
      (P:H->bool) actM actN.
          module r (G,e) /\ module r (G',e') /\
          module_isomorphism r ((G,e),(G',e')) f /\
          (!g x. g IN P /\ x IN group_carrier G
                 ==> actM g x IN group_carrier G) /\
          (!g x. g IN P /\ x IN group_carrier G
                 ==> f (actM g x) = actN g (f x))
          ==> ?f'. module_isomorphism r ((G',e'),(G,e)) f' /\
                   (!g y. g IN P /\ y IN group_carrier G'
                          ==> f' (actN g y) = actM g (f' y))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_isomorphism])
        THEN
    REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':C->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f':C->B` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
        `e':A->C->C`; `f:B->C`; `f':C->B`] MODULE_ISOMORPHISM_INVERSE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; SIMP_TAC[]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f':C->B) y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(actN:H->C->C) g y = f ((actM:H->B->B) g ((f':C->B) y))`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]])) in
  let twq_diamond_inv = (prove
   (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) (u:int).
          ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
          module r (V,e) /\
          u IN group_carrier(unit_group(integer_mod_ring M))
          ==> ?Dvi. module_homomorphism r
                     ((FST(cohcarrier_h1 M H (V,e)),
                       SND(cohcarrier_h1 M H (V,e))),
                      (FST(cohcarrier_h1 M H (V,e)),
                       SND(cohcarrier_h1 M H (V,e)))) Dvi /\
                    (!x. x IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                         ==> cohcarrier_diamond M H u (Dvi x) = x /\
                             Dvi (cohcarrier_diamond M H u x) = x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (integer_mod_ring M) (u:int)` ASSUME_TAC THENL
     [UNDISCH_TAC `u IN group_carrier(unit_group(integer_mod_ring M))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv (integer_mod_ring M) (u:int) IN
                  group_carrier(unit_group(integer_mod_ring M))` ASSUME_TAC
                      THENL
     [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_INV]; ALL_TAC] THEN
    EXISTS_TAC `cohcarrier_diamond M (H:int->bool)
                  (ring_inv (integer_mod_ring M)
                      (u:int)):(int^2^2->B)->int^2^2->B` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[PAIR] THEN MATCH_MP_TAC COHCARRIER_DIAMOND_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `u:int`; `ring_inv (integer_mod_ring M) (u:int)`;
      `x:int^2^2->B`] COHCARRIER_DIAMOND_MUL) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `ring_inv (integer_mod_ring M) (u:int)`; `u:int`;
      `x:int^2^2->B`] COHCARRIER_DIAMOND_MUL) THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_LINV] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `x:int^2^2->B`] COHCARRIER_DIAMOND_ONE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[])) in
  let twq2_unit_lift = (prove
   (`!N q (d:int).
      ~(N = 0) /\ prime q /\ ~(q divides N) /\
      d IN group_carrier(unit_group(integer_mod_ring N))
      ==> ?d'. d' IN group_carrier(unit_group(integer_mod_ring(N * q))) /\
               d' rem &N = d`,
    (REPEAT GEN_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `coprime(&q:int,&N)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ; num_coprime]; ALL_TAC] THEN
    SUBGOAL_THEN `?x:int. (x == d) (mod &N) /\ (x == &1) (mod &q)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(&q:int,&N)` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    EXISTS_TAC `x rem &(N * q)`) THEN
    (REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`x:int`; `&(N * q):int`] INT_REM_MOD_SELF) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      UNDISCH_TAC `coprime(d:int,&N)` THEN UNDISCH_TAC `coprime(&q:int,&N)` THEN
      UNDISCH_TAC `(x:int == d) (mod &N)` THEN UNDISCH_TAC `(x:int == &1) (mod
        &q)` THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
      TRANS_TAC EQ_TRANS `(d:int) rem &N` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_REM_EQ];
        UNDISCH_TAC `(d:int) IN ring_carrier(integer_mod_ring N)` THEN
        ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[INT_REM_LT; INT_ABS_NUM]]]))) in
  let twq2_opv_facts = (prove
   (`!(r:R ring) N (H:int->bool) S (V:B group) (e:R->B->B) (X:num+int->bool).
       ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
       module r (V,e) /\
       (!g. g IN X
            ==> (if ?l. g = INL l then g else INR(OUTR g rem &N)) IN
                cohcarrier_gens N S)
       ==> (!g. g IN X
                ==> module_homomorphism r
                     (cohcarrier_h1 N H (V,e),cohcarrier_h1 N H (V,e))
                     (cohcarrier_op_family N H (V,e)
                       (if ?l. g = INL l then g else INR(OUTR g rem &N)))) /\
           (!g g' f. g IN X /\ g' IN X /\
                     f IN group_carrier(FST(cohcarrier_h1 N H (V,e)))
                     ==> cohcarrier_op_family N H (V,e)
                          (if ?l. g = INL l then g else INR(OUTR g rem &N))
                          (cohcarrier_op_family N H (V,e)
                            (if ?l. g' = INL l then g' else INR(OUTR g' rem &N))
                            f) =
                         cohcarrier_op_family N H (V,e)
                          (if ?l. g' = INL l then g' else INR(OUTR g' rem &N))
                          (cohcarrier_op_family N H (V,e)
                            (if ?l. g = INL l then g else INR(OUTR g rem &N))
                            f))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `S:num->bool`;
        `V:B group`; `e:R->B->B`;
        `if ?l. (g:num+int) = INL l then g else INR(OUTR g rem &N)`]
        COHCARRIER_OP_FAMILY_HOMOMORPHISM) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `S:num->bool`;
        `V:B group`; `e:R->B->B`;
        `if ?l. (g:num+int) = INL l then g else INR(OUTR g rem &N)`;
        `if ?l. (g':num+int) = INL l then g' else INR(OUTR g' rem &N)`;
        `f:int^2^2->B`] twq_op_family_comm) THEN ASM_SIMP_TAC[]])) in
  let twq2_gens_rho = (prove
   (`!N q S. ~(N = 0) /\ prime q /\ ~(q IN S) /\ ~(q divides N)
     ==> (!l. INL l IN cohcarrier_gens (N * q) S <=> INL l IN cohcarrier_gens N
       S) /\
         (!g. g IN INR(-- &1) INSERT
                   (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)
              ==> (if ?l. g = INL l then g else INR(OUTR g rem &N)) IN
                  cohcarrier_gens N S)`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!l. INL l IN cohcarrier_gens (N * q) S <=>
                      INL l IN cohcarrier_gens N S` ASSUME_TAC THENL
     [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
        distinctness "sum"] THEN
      REWRITE_TAC[MESON[] `!P a:num. (?x. P x /\ a = x) <=> P a`] THEN
      X_GEN_TAC `l:num` THEN ASM_CASES_TAC `l:num = q` THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides N * q`] THEN
      ASM_CASES_TAC `prime l` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[FORALL_SUM_THM; IN_INSERT; IN_UNION; distinctness "sum";
      injectivity "sum"; OUTR; OUTL] THEN
    REWRITE_TAC[MESON[] `?l':num. l = l'`] THEN
    REWRITE_TAC[MESON[distinctness "sum"] `!d:int. ~(?l:num. INR d:num+int =
      INL l)`]) THEN
    (CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; distinctness "sum";
      injectivity "sum"] THEN
    REWRITE_TAC[MESON[] `!P a:int. (?x. P x /\ a = x) <=> P a`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
        INTEGER_MOD_RING_CARRIER_REM] THEN
      MP_TAC(ISPECL [`-- &1:int`; `&N:int`] INT_REM_MOD_SELF) THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC COHCARRIER_UNITS_REM_OF_DIVIDES THEN EXISTS_TAC `N * q:num`
        THEN
      ASM_REWRITE_TAC[NUMBER_RULE `!a b:num. a divides a * b`];
      MATCH_MP_TAC COHCARRIER_UNITS_REM_OF_DIVIDES THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[DIVIDES_REFL]]))) in
  let twq_ml_restrict = (prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:H->bool) op (k:K ring)
      (alg:A->K) thetabar.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k)
          ==> module r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                (\a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier (poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a)))) /\
              (!g x. g IN gens /\
                     x IN group_carrier
                      (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                            thetabar))
                     ==> SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                              thetabar)
                          (ring_fractionate (poly_ring r gens)
                            (ring_carrier (poly_ring r gens) DIFF
                             cohcarrier_heckedata_mtheta r gens k alg thetabar)
                            (poly_var r g)) x IN
                         group_carrier
                          (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                thetabar)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`]
      COHCARRIER_HECKEDATA_ML_BASICS) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `op:H->B->B`; `k:K ring`; `alg:A->K`; `thetabar:H->K`]
      MODULE_COHCARRIER_HECKEDATA_ML) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
       `ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (ring_carrier (poly_ring r gens) DIFF
          cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar)`;
       `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (ring_carrier (poly_ring r gens) DIFF
          cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar) o
        poly_const r`;
       `FST(cohcarrier_heckedata_ml (r:A ring) (V,(e:A->B->B)) (gens:H->bool)
             op (k:K ring) (alg:A->K) thetabar)`;
       `SND(cohcarrier_heckedata_ml (r:A ring) (V,(e:A->B->B)) (gens:H->bool)
             op (k:K ring) (alg:A->K) thetabar)`]
       MODULE_RESTRICT_SCALARS) THEN
      REWRITE_TAC[o_THM; PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_FRACTIONATE];
      MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
       `FST(cohcarrier_heckedata_ml (r:A ring) (V,(e:A->B->B)) (gens:H->bool)
             op (k:K ring) (alg:A->K) thetabar)`;
       `\c. SND(cohcarrier_heckedata_ml (r:A ring) (V,(e:A->B->B))
                 (gens:H->bool) op (k:K ring) (alg:A->K) thetabar)
             (ring_fractionate (poly_ring r gens)
               (ring_carrier (poly_ring r gens) DIFF
                cohcarrier_heckedata_mtheta r gens k alg thetabar) c)`]
       MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `poly_var (r:A ring) (g:H)`) THEN
      ASM_SIMP_TAC[POLY_VAR]])) in
  let twq2_fin_inr = (prove
   (`!N. ~(N = 0)
         ==> FINITE {INR d:num+int |
                     d IN group_carrier(unit_group(integer_mod_ring N))}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring N)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; UNIT_GROUP; SUBSET; IN_ELIM_THM;
                    INTEGER_MOD_RING_UNIT] THEN
    MESON_TAC[])) in
  let twq2_sets = (prove
   (`!N q S. ~(N = 0) /\ prime q /\ ~(q IN S) /\ ~(q divides N)
     ==> cohcarrier_gens (N * q) S UNION
         (INR(-- &1) INSERT
          {INR d:num+int | d IN group_carrier(unit_group(integer_mod_ring N))})
            =
         INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION cohcarrier_gens N
           S) /\
         (INR(-- &1) INSERT cohcarrier_gens N S) UNION
         {INR d:num+int |
          d IN group_carrier(unit_group(integer_mod_ring (N * q)))} =
         INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION cohcarrier_gens N
           S)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP twq2_gens_rho) THEN
    REWRITE_TAC[cohcarrier_gens; EXTENSION; FORALL_SUM_THM; IN_UNION;
                IN_INSERT; IN_ELIM_THM; injectivity "sum"; distinctness "sum";
                GSYM(distinctness "sum"); UNWIND_THM1] THEN
    SMT_TAC[])) in
  let twq2_rho = (prove
   (`(!N (l:num). (if ?l'. INL l = INL l':num+int then INL l
                   else INR(OUTR(INL l:num+int) rem &N)) = INL l:num+int) /\
     (!N (d:int). (if ?l:num. INR d = INL l:num+int then INR d
                   else INR(OUTR(INR d:num+int) rem &N)) =
                  INR(d rem &N):num+int)`,
    REWRITE_TAC[injectivity "sum"; GSYM(distinctness "sum"); OUTR] THEN
    MESON_TAC[])) in
  let twq2_twin = (prove
   (`!N q S (d0:int).
       ~(N = 0) /\ prime q /\ ~(q IN S) /\ ~(q divides N) /\
       INR d0 IN INR(-- &1) INSERT
                 (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)
       ==> INR(d0 rem &N) IN cohcarrier_gens N S /\
           ?d'. INR d' IN cohcarrier_gens (N * q) S /\ d' rem &N = d0 rem &N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`] twq2_gens_rho) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `INR d0:num+int` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[twq2_rho] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `q:num`; `(d0:int) rem &N`] twq2_unit_lift) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `INR((d0:int) rem &N) IN cohcarrier_gens N S` THEN
      REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                  GSYM(distinctness "sum")] THEN MESON_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN
      REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                  GSYM(distinctness "sum")] THEN MESON_TAC[]])) in
  let twq2_rho_id = (prove
   (`!N S (g:num+int).
       ~(N = 0) /\ g IN cohcarrier_gens N S
       ==> (if ?l. g = INL l then g else INR(OUTR g rem &N)) = g`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_SUM_THM; twq2_rho] THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                GSYM(distinctness "sum"); UNWIND_THM1; UNIT_GROUP;
                INTEGER_MOD_RING_UNIT] THEN
    X_GEN_TAC `d:int` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `0 < N` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(d':int) IN ring_carrier(integer_mod_ring N)` THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[])) in
  let twq_iso_chain_tac names (asl,w) = (let iso n = snd(find (fun (_,th) ->
    let t = concl th in
       (try fst(dest_const(fst(strip_comb t))) = "module_isomorphism" &&
            fst(dest_var(rand t)) = n
        with Failure _ -> false)) asl) in
    let th = rev_itlist
      (fun n acc -> MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ acc (iso n)))
      (tl names) (iso (hd names)) in
    ACCEPT_TAC th (asl,w)) in
  let twq2_iso_maps = (prove
   (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) f.
       module_isomorphism r ((G,e),(G',e')) f
       ==> !x. x IN group_carrier G ==> f x IN group_carrier G'`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism] THEN SET_TAC[])) in
  let twq2_iso_in_tac n (asl,w) = (let th = snd(find (fun (_,th) -> let t =
    concl th in
       (try fst(dest_const(fst(strip_comb t))) = "module_isomorphism" &&
            fst(dest_var(rand t)) = n
        with Failure _ -> false)) asl) in
    MP_TAC(MATCH_MP twq2_iso_maps th) (asl,w)) in
  let twq2_reindex = (prove
   (`!(r:R ring) (m:R->bool) N (H:int->bool) S q (k:K ring) (alg:R->K)
     (thetabar:num+int->K).
     noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
     adically_complete r m /\ field k /\ ring_homomorphism (r,k) alg /\
     IMAGE alg (ring_carrier r) = ring_carrier k /\ ~(N = 0) /\
     H subgroup_of unit_group(integer_mod_ring N) /\
     (!g. thetabar g IN ring_carrier k) /\ (!d:int. thetabar (INR d) = ring_1
       k) /\
     prime q /\ ~(q IN S) /\ ~(q divides N)
     ==> ?f. module_isomorphism r ((FST(cohcarrier_heckedata_ml r
       (FST(cohcarrier_h1 N H (ring_module r)),SND(cohcarrier_h1 N H
         (ring_module r))) (cohcarrier_gens (N * q) S) (\g.
           cohcarrier_op_family N H (ring_module r) (if ?l. g = INL l then g
             else INR(OUTR g rem &N))) k alg thetabar), \a.
               SND(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 N H
                 (ring_module r)),SND(cohcarrier_h1 N H (ring_module r)))
                   (cohcarrier_gens (N * q) S) (\g. cohcarrier_op_family N H
                     (ring_module r) (if ?l. g = INL l then g else INR(OUTR g
                       rem &N))) k alg thetabar) (ring_fractionate (poly_ring r
                         (cohcarrier_gens (N * q) S)) (ring_carrier (poly_ring
                           r (cohcarrier_gens (N * q) S)) DIFF
                             cohcarrier_heckedata_mtheta r (cohcarrier_gens (N
                               * q) S) k alg thetabar) (poly_const r a))),
                                 (FST(cohcarrier_heckedata_ml r
                                   (FST(cohcarrier_h1 N H (ring_module
                                     r)),SND(cohcarrier_h1 N H (ring_module
                                       r))) (cohcarrier_gens N S)
                                        (cohcarrier_op_family N H (ring_module
                                        r)) k alg thetabar), \a.
                                        SND(cohcarrier_heckedata_ml r
                                        (FST(cohcarrier_h1 N H (ring_module
                                        r)),SND(cohcarrier_h1 N H (ring_module
                                        r))) (cohcarrier_gens N S)
                                        (cohcarrier_op_family N H (ring_module
                                        r)) k alg thetabar) (ring_fractionate
                                        (poly_ring r (cohcarrier_gens N S))
                                        (ring_carrier (poly_ring r
                                        (cohcarrier_gens N S)) DIFF
                                        cohcarrier_heckedata_mtheta r
                                        (cohcarrier_gens N S) k alg thetabar)
                                        (poly_const r a)))) f /\
             (!g x. g IN (cohcarrier_gens (N * q) S) /\ x IN
               group_carrier(FST(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 N
                 H (ring_module r)),SND(cohcarrier_h1 N H (ring_module r)))
                   (cohcarrier_gens (N * q) S) (\g. cohcarrier_op_family N H
                     (ring_module r) (if ?l. g = INL l then g else INR(OUTR g
                       rem &N))) k alg thetabar))
                    ==> f (SND(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 N H
                      (ring_module r)),SND(cohcarrier_h1 N H (ring_module r)))
                        (cohcarrier_gens (N * q) S) (\g. cohcarrier_op_family N
                          H (ring_module r) (if ?l. g = INL l then g else
                            INR(OUTR g rem &N))) k alg thetabar)
                              (ring_fractionate (poly_ring r (cohcarrier_gens
                                (N * q) S)) (ring_carrier (poly_ring r
                                  (cohcarrier_gens (N * q) S)) DIFF
                                    cohcarrier_heckedata_mtheta r
                                      (cohcarrier_gens (N * q) S) k alg
                                        thetabar) (poly_var r g)) x) =
                                        SND(cohcarrier_heckedata_ml r
                                        (FST(cohcarrier_h1 N H (ring_module
                                        r)),SND(cohcarrier_h1 N H (ring_module
                                        r))) (cohcarrier_gens N S)
                                        (cohcarrier_op_family N H (ring_module
                                        r)) k alg thetabar) (ring_fractionate
                                        (poly_ring r (cohcarrier_gens N S))
                                        (ring_carrier (poly_ring r
                                        (cohcarrier_gens N S)) DIFF
                                        cohcarrier_heckedata_mtheta r
                                        (cohcarrier_gens N S) k alg thetabar)
                                        (poly_var r (if ?l. g = INL l then g
                                        else INR(OUTR g rem &N)))) (f x))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module r (FST(cohcarrier_h1 N H (ring_module r)),
                SND(cohcarrier_h1 N H (ring_module (r:R ring)))) /\
      finitely_generated_module r
       (FST(cohcarrier_h1 N H (ring_module r)),
        SND(cohcarrier_h1 N (H:int->bool) (ring_module (r:R ring))))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[PAIR] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
        ASM_REWRITE_TAC[MODULE_RING_MODULE];
        MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`;
          `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
          COHCARRIER_H1_FINITELY_GENERATED) THEN
        ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE;
                        FINITELY_GENERATED_RING_MODULE]];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`] twq2_gens_rho) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`] twq2_sets) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `S:num->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `INR(-- &1) INSERT
       (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)`]
      twq2_opv_facts) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N H (ring_module(r:R
      ring)))`;
      `SND(cohcarrier_h1 N H (ring_module(r:R ring)))`;
      `cohcarrier_gens (N * q) S`;
      `\g. cohcarrier_op_family N H (ring_module(r:R ring))
             (if ?l. g = INL l then g else INR(OUTR g rem &N))`;
      `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `m:R->bool`]
      twq_add_gens) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `INR(-- &1) INSERT
      {INR d:num+int | d IN group_carrier(unit_group(integer_mod_ring N))}`)
        THEN
    ASM_SIMP_TAC[FINITE_INSERT; twq2_fin_inr; PAIR] THEN ANTS_TAC THENL
     [X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?d0:int. (g:num+int) = INR d0`
     (X_CHOOSE_THEN `d0:int` SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `(g:num+int) IN INR(-- &1) INSERT
        {INR d:num+int | d IN group_carrier(unit_group(integer_mod_ring N))}`
      THEN REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`; `d0:int`] twq2_twin) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!x:num+int s t u. s UNION t = u /\ x IN t ==> x IN u`) THEN
      EXISTS_TAC `cohcarrier_gens (N * q) S` THEN
      EXISTS_TAC `INR(-- &1) INSERT
        {INR d:num+int | d IN group_carrier(unit_group(integer_mod_ring N))}`
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d':int` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `INR d':num+int` THEN ASM_REWRITE_TAC[twq2_rho];
      DISCH_THEN(X_CHOOSE_THEN `fa2:((int^2^2->R)#((num+int->num)->R)->bool)->
        ((int^2^2->R)#((num+int->num)->R)->bool)` STRIP_ASSUME_TAC)]) THEN
    (MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N H (ring_module(r:R
      ring)))`;
      `SND(cohcarrier_h1 N H (ring_module(r:R ring)))`;
      `INR(-- &1) INSERT cohcarrier_gens N S`;
      `\g. cohcarrier_op_family N H (ring_module(r:R ring))
             (if ?l. g = INL l then g else INR(OUTR g rem &N))`;
      `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `m:R->bool`]
      twq_add_gens) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `{INR d:num+int |
      d IN group_carrier(unit_group(integer_mod_ring (N * q)))}`) THEN
    ASM_SIMP_TAC[twq2_fin_inr; MULT_EQ_0; PRIME_IMP_NZ; PAIR] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?d0:int. (g:num+int) = INR d0`
       (X_CHOOSE_THEN `d0:int` SUBST_ALL_TAC) THENL
       [UNDISCH_TAC `(g:num+int) IN {INR d:num+int |
          d IN group_carrier(unit_group(integer_mod_ring (N * q)))}`
        THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`; `d0:int`] twq2_twin) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE
         `!x:num+int s t u. s UNION t = u /\ x IN t ==> x IN u`) THEN
        EXISTS_TAC `INR(-- &1) INSERT cohcarrier_gens N S` THEN
        EXISTS_TAC `{INR d:num+int |
          d IN group_carrier(unit_group(integer_mod_ring (N * q)))}` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      EXISTS_TAC `INR((d0:int) rem &N):num+int` THEN
      ASM_REWRITE_TAC[twq2_rho; INT_REM_REM; IN_INSERT];
      DISCH_THEN(X_CHOOSE_THEN `fa1:((int^2^2->R)#((num+int->num)->R)->bool)->
        ((int^2^2->R)#((num+int->num)->R)->bool)` STRIP_ASSUME_TAC)]) THEN
    (MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N H (ring_module(r:R
      ring)))`;
      `SND(cohcarrier_h1 N H (ring_module(r:R ring)))`;
      `cohcarrier_gens N S`; `cohcarrier_op_family N H (ring_module(r:R ring))`;
      `\g. cohcarrier_op_family N H (ring_module(r:R ring))
             (if ?l. g = INL l then g else INR(OUTR g rem &N))`;
      `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `thetabar:num+int->K`;
      `INR(-- &1):num+int`; `INR((-- &1) rem &N):num+int`; `m:R->bool`]
      twq_remove_twin) THEN
    ASM_REWRITE_TAC[PAIR; twq2_rho] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        POP_ASSUM MP_TAC THEN SET_TAC[];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[SET_RULE
         `!x:num+int a s t. x IN a INSERT s ==> x IN a INSERT (t UNION s)`];
        ASM_SIMP_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
          GSYM(distinctness "sum"); UNIT_GROUP; INTEGER_MOD_RING_UNIT;
          INTEGER_MOD_RING; LE_1; UNWIND_THM1; INT_ARITH `~(&0:int <= -- &1)`]
            THEN
        MESON_TAC[INT_ARITH `~(&0:int <= -- &1)`];
        X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`N:num`; `S:num->bool`; `g:num+int`] twq2_rho_id) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
        MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`; `-- &1:int`]
          twq2_twin) THEN ASM_SIMP_TAC[IN_INSERT]];
      DISCH_THEN(X_CHOOSE_THEN `fr1:((int^2^2->R)#((num+int->num)->R)->bool)->
        ((int^2^2->R)#((num+int->num)->R)->bool)` STRIP_ASSUME_TAC)]) THEN
    (SUBGOAL_THEN `!g:num+int. g IN (cohcarrier_gens (N * q) S) ==> g IN
      (INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION cohcarrier_gens N
        S))` (LABEL_TAC "SUBG") THENL
     [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N H (ring_module(r:R ring)))`;
    `SND(cohcarrier_h1 N H (ring_module(r:R ring)))`; `(INR(-- &1) INSERT
      (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S))`; `(\g.
        cohcarrier_op_family N H (ring_module(r:R ring)) (if ?l. g = INL l then
          g else INR(OUTR g rem &N)))`; `k:K ring`; `alg:R->K`;
            `thetabar:num+int->K`] twq_ml_restrict) THEN
    ASM_SIMP_TAC[PAIR] THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N H (ring_module(r:R
      ring)))`; `SND(cohcarrier_h1 N H (ring_module(r:R ring)))`;
        `(cohcarrier_gens (N * q) S)`; `(\g. cohcarrier_op_family N H
          (ring_module(r:R ring)) (if ?l. g = INL l then g else INR(OUTR g rem
            &N)))`; `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
              twq_ml_restrict) THEN
    ASM_SIMP_TAC[PAIR] THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_heckedata_ml r (cohcarrier_h1 N
      H (ring_module(r:R ring))) (INR(-- &1) INSERT (cohcarrier_gens (N * q) S
        UNION cohcarrier_gens N S)) (\g. cohcarrier_op_family N H
          (ring_module(r:R ring)) (if ?l. g = INL l then g else INR(OUTR g rem
            &N))) (k:K ring) (alg:R->K) (thetabar:num+int->K))`;
   `\a. SND(cohcarrier_heckedata_ml r (cohcarrier_h1 N H (ring_module(r:R
     ring))) (INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION
       cohcarrier_gens N S)) (\g. cohcarrier_op_family N H (ring_module(r:R
         ring)) (if ?l. g = INL l then g else INR(OUTR g rem &N))) (k:K ring)
           (alg:R->K) (thetabar:num+int->K)) (ring_fractionate (poly_ring r
             (INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION
               cohcarrier_gens N S))) (ring_carrier (poly_ring r (INR(-- &1)
                 INSERT (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)))
                   DIFF cohcarrier_heckedata_mtheta r (INR(-- &1) INSERT
                     (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)) k
                       alg thetabar) (poly_const r a))`;
   `FST(cohcarrier_heckedata_ml r (cohcarrier_h1 N H (ring_module(r:R ring)))
     (cohcarrier_gens (N * q) S) (\g. cohcarrier_op_family N H (ring_module(r:R
       ring)) (if ?l. g = INL l then g else INR(OUTR g rem &N))) (k:K ring)
         (alg:R->K) (thetabar:num+int->K))`;
   `\a. SND(cohcarrier_heckedata_ml r (cohcarrier_h1 N H (ring_module(r:R
     ring))) (cohcarrier_gens (N * q) S) (\g. cohcarrier_op_family N H
       (ring_module(r:R ring)) (if ?l. g = INL l then g else INR(OUTR g rem
         &N))) (k:K ring) (alg:R->K) (thetabar:num+int->K)) (ring_fractionate
           (poly_ring r (cohcarrier_gens (N * q) S)) (ring_carrier (poly_ring r
             (cohcarrier_gens (N * q) S)) DIFF cohcarrier_heckedata_mtheta r
               (cohcarrier_gens (N * q) S) k alg thetabar) (poly_const r a))`;
   `fa2:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
     num)->R)->bool)`;
   `(cohcarrier_gens (N * q) S)`;
   `\g. SND(cohcarrier_heckedata_ml r (cohcarrier_h1 N H (ring_module(r:R
     ring))) (INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION
       cohcarrier_gens N S)) (\g. cohcarrier_op_family N H (ring_module(r:R
         ring)) (if ?l. g = INL l then g else INR(OUTR g rem &N))) (k:K ring)
           (alg:R->K) (thetabar:num+int->K)) (ring_fractionate (poly_ring r
             (INR(-- &1) INSERT (cohcarrier_gens (N * q) S UNION
               cohcarrier_gens N S))) (ring_carrier (poly_ring r (INR(-- &1)
                 INSERT (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)))
                   DIFF cohcarrier_heckedata_mtheta r (INR(-- &1) INSERT
                     (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S)) k
                       alg thetabar) (poly_var r g))`;
   `\g. SND(cohcarrier_heckedata_ml r (cohcarrier_h1 N H (ring_module(r:R
     ring))) (cohcarrier_gens (N * q) S) (\g. cohcarrier_op_family N H
       (ring_module(r:R ring)) (if ?l. g = INL l then g else INR(OUTR g rem
         &N))) (k:K ring) (alg:R->K) (thetabar:num+int->K)) (ring_fractionate
           (poly_ring r (cohcarrier_gens (N * q) S)) (ring_carrier (poly_ring r
             (cohcarrier_gens (N * q) S)) DIFF cohcarrier_heckedata_mtheta r
               (cohcarrier_gens (N * q) S) k alg thetabar) (poly_var r g))`]
                 twq_iso_inv_compat) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `fa2i:((int^2^2->R)#((num+int->num)->R)->bool)->
      ((int^2^2->R)#((num+int->num)->R)->bool)` STRIP_ASSUME_TAC)) THEN
    (EXISTS_TAC `(fr1:((int^2^2->R)#((num+int->num)->R)->bool)->
        ((int^2^2->R)#((num+int->num)->R)->bool)) o
        (fa1:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->
          R)#((num+int->num)->R)->bool)) o
        (fa2i:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->
          R)#((num+int->num)->R)->bool))` THEN
    CONJ_TAC THENL [twq_iso_chain_tac ["fa2i"; "fa1"; "fr1"]; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:num+int`;
      `x:(int^2^2->R)#((num+int->num)->R)->bool`]
    THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `(if ?l. (g:num+int) = INL l then g else INR(OUTR g rem &N))
      IN cohcarrier_gens N S` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN USE_THEN "SUBG" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
    (twq2_iso_in_tac "fa2i" THEN DISCH_THEN(MP_TAC o SPEC
      `x:(int^2^2->R)#((num+int->num)->R)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (twq2_iso_in_tac "fa1" THEN DISCH_THEN(MP_TAC o SPEC
      `(fa2i:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->
        R)#((num+int->num)->R)->bool)) x`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N H (ring_module(r:R
      ring)))`; `SND(cohcarrier_h1 N H (ring_module(r:R ring)))`; `(INR(-- &1)
        INSERT (cohcarrier_gens (N * q) S UNION cohcarrier_gens N S))`; `(\g.
          cohcarrier_op_family N H (ring_module(r:R ring)) (if ?l. g = INL l
            then g else INR(OUTR g rem &N)))`; `k:K ring`; `alg:R->K`;
    `thetabar:num+int->K`; `g:num+int`; `(if ?l. (g:num+int) = INL l then g
      else INR(OUTR g rem &N))`;
        `(fa2i:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->
          R)#((num+int->num)->R)->bool)) x`] twq_ml_twin_act) THEN
    ASM_SIMP_TAC[PAIR; IN_INSERT; IN_UNION; twq2_rho_id]) THEN
    (ANTS_TAC THENL
     [MP_TAC(ISPECL [`N:num`; `S:num->bool`;
        `(if ?l. (g:num+int) = INL l then g else INR(OUTR g rem &N))`]
        twq2_rho_id) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[IN_INSERT]]))) in
  let twq2_al = (prove
   (`!(r:R ring) (m:R->bool) N (H:int->bool) (H':int->bool) S q (k:K ring)
     (alg:R->K)
     (thetabar:num+int->K) (a:K).
     noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
     adically_complete r m /\ field k /\ ring_homomorphism (r,k) alg /\
     IMAGE alg (ring_carrier r) = ring_carrier k /\ ~(N = 0) /\
     H subgroup_of unit_group(integer_mod_ring N) /\
     H' subgroup_of unit_group(integer_mod_ring (N * q)) /\
     (!x. x IN group_carrier(unit_group(integer_mod_ring (N * q)))
          ==> (x IN H' <=> x rem &N IN H)) /\
     cohcarrier_level_le N (N * q) H H' 1 /\
     (!g. thetabar g IN ring_carrier k) /\ (!d:int. thetabar (INR d) = ring_1
       k) /\
     prime q /\ ~(q IN S) /\ ~(q divides N) /\ ring_of_num k q = ring_1 k /\
     a IN ring_carrier k /\
     ring_add k (ring_pow k a 2)
       (ring_mul k (ring_of_num k q) (thetabar (INR (&q:int)))) =
     ring_mul k (thetabar (INL q)) a /\
     ~(ring_mul k (ring_of_num k 2) a = thetabar (INL q))
     ==> ?f. module_isomorphism r ((FST(cohcarrier_heckedata_ml r
       (FST(cohcarrier_h1 (N * q) H' (ring_module r)),SND(cohcarrier_h1 (N * q)
         H' (ring_module r))) (cohcarrier_gens (N * q) S) (cohcarrier_op_family
           (N * q) H' (ring_module r)) k alg (\g:num+int. if g = INL q then a
             else thetabar g)), \c. SND(cohcarrier_heckedata_ml r
               (FST(cohcarrier_h1 (N * q) H' (ring_module r)),SND(cohcarrier_h1
                 (N * q) H' (ring_module r))) (cohcarrier_gens (N * q) S)
                   (cohcarrier_op_family (N * q) H' (ring_module r)) k alg
                     (\g:num+int. if g = INL q then a else thetabar g))
                       (ring_fractionate (poly_ring r (cohcarrier_gens (N * q)
                         S)) (ring_carrier (poly_ring r (cohcarrier_gens (N *
                           q) S)) DIFF cohcarrier_heckedata_mtheta r
                             (cohcarrier_gens (N * q) S) k alg (\g:num+int. if
                               g = INL q then a else thetabar g)) (poly_const r
                                 c))), (FST(cohcarrier_heckedata_ml r
                                   (FST(cohcarrier_h1 N H (ring_module
                                     r)),SND(cohcarrier_h1 N H (ring_module
                                       r))) (cohcarrier_gens (N * q) S) (\g.
                                        cohcarrier_op_family N H (ring_module
                                        r) (if ?l. g = INL l then g else
                                        INR(OUTR g rem &N))) k alg thetabar),
                                        \c. SND(cohcarrier_heckedata_ml r
                                        (FST(cohcarrier_h1 N H (ring_module
                                        r)),SND(cohcarrier_h1 N H (ring_module
                                        r))) (cohcarrier_gens (N * q) S) (\g.
                                        cohcarrier_op_family N H (ring_module
                                        r) (if ?l. g = INL l then g else
                                        INR(OUTR g rem &N))) k alg thetabar)
                                        (ring_fractionate (poly_ring r
                                        (cohcarrier_gens (N * q) S))
                                        (ring_carrier (poly_ring r
                                        (cohcarrier_gens (N * q) S)) DIFF
                                        cohcarrier_heckedata_mtheta r
                                        (cohcarrier_gens (N * q) S) k alg
                                        thetabar) (poly_const r c)))) f /\
             (!g y. g IN (cohcarrier_gens (N * q) S) /\ ~(g = INL q) /\ y IN
               group_carrier(FST(cohcarrier_heckedata_ml r (FST(cohcarrier_h1
                 (N * q) H' (ring_module r)),SND(cohcarrier_h1 (N * q) H'
                   (ring_module r))) (cohcarrier_gens (N * q) S)
                     (cohcarrier_op_family (N * q) H' (ring_module r)) k alg
                       (\g:num+int. if g = INL q then a else thetabar g)))
                    ==> f (SND(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 (N
                      * q) H' (ring_module r)),SND(cohcarrier_h1 (N * q) H'
                        (ring_module r))) (cohcarrier_gens (N * q) S)
                          (cohcarrier_op_family (N * q) H' (ring_module r)) k
                            alg (\g:num+int. if g = INL q then a else thetabar
                              g)) (ring_fractionate (poly_ring r
                                (cohcarrier_gens (N * q) S)) (ring_carrier
                                  (poly_ring r (cohcarrier_gens (N * q) S))
                                    DIFF cohcarrier_heckedata_mtheta r
                                      (cohcarrier_gens (N * q) S) k alg
                                        (\g:num+int. if g = INL q then a else
                                        thetabar g)) (poly_var r g)) y) =
                                        SND(cohcarrier_heckedata_ml r
                                        (FST(cohcarrier_h1 N H (ring_module
                                        r)),SND(cohcarrier_h1 N H (ring_module
                                        r))) (cohcarrier_gens (N * q) S) (\g.
                                        cohcarrier_op_family N H (ring_module
                                        r) (if ?l. g = INL l then g else
                                        INR(OUTR g rem &N))) k alg thetabar)
                                        (ring_fractionate (poly_ring r
                                        (cohcarrier_gens (N * q) S))
                                        (ring_carrier (poly_ring r
                                        (cohcarrier_gens (N * q) S)) DIFF
                                        cohcarrier_heckedata_mtheta r
                                        (cohcarrier_gens (N * q) S) k alg
                                        thetabar) (poly_var r g)) (f y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((q:num) = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`; `H':int->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
      COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int`
      (X_CHOOSE_THEN `w:(int^2^2->R)->int^2^2->R` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:int) rem &N IN group_carrier(unit_group(integer_mod_ring
      N))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_UNITS_REM_OF_DIVIDES THEN EXISTS_TAC `N * q:num`
       THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[NUMBER_RULE `!m n:num. m divides m * n`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 N (H:int->bool)
      (ring_module(r:R ring)))`; `SND(cohcarrier_h1 N (H:int->bool)
        (ring_module(r:R ring)))`; `FST(cohcarrier_h1 (N * q) (H':int->bool)
          (ring_module(r:R ring)))`; `SND(cohcarrier_h1 (N * q) (H':int->bool)
            (ring_module(r:R ring)))`;
      `k:K ring`; `alg:R->K`; `m:R->bool`; `cohcarrier_gens (N * q) S`; `INL
        q:num+int`;
      `(\g. cohcarrier_op_family N (H:int->bool) (ring_module(r:R ring)) (if
        ?l. g = INL l then g else INR(OUTR g rem &N)))`; `thetabar:num+int->K`;
          `(cohcarrier_op_family (N * q) (H':int->bool) (ring_module(r:R
            ring)))`; `(\g:num+int. if g = INL q then (a:K) else thetabar g)`;
      `cohcarrier_i_deg (N * q) (H':int->bool) 1:(int^2^2->R)->int^2^2->R`;
      `cohcarrier_j_deg N (H:int->bool) (N * q) (H':int->bool) 1
        (ring_module(r:R ring))`;
      `w:(int^2^2->R)->int^2^2->R`; `q:num`; `INR(u:int):num+int`; `a:K`;
      `ring_sub (k:K ring) (thetabar(INL q:num+int)) (a:K)`]
      COHCARRIER_HECKEDATA_ML_EQUIV_OF_DEGENERACY_AL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [(MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE]);
     (MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
      COHCARRIER_H1_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE]);
     (MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
       ASM_REWRITE_TAC[MODULE_RING_MODULE]);
     (MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `S:num->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `cohcarrier_gens (N * q) S`] twq2_opv_facts) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN ANTS_TAC THENL
     [X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`] twq2_gens_rho) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_INSERT; IN_UNION];
      SIMP_TAC[]]);
     (MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `S:num->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `cohcarrier_gens (N * q) S`] twq2_opv_facts) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN ANTS_TAC THENL
     [X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`N:num`; `q:num`; `S:num->bool`] twq2_gens_rho) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_INSERT; IN_UNION];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN MESON_TAC[]]);
     (X_GEN_TAC `h:num+int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q:num`; `H':int->bool`; `S:num->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`; `h:num+int`]
      COHCARRIER_OP_FAMILY_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[PAIR; MODULE_RING_MODULE; MULT_EQ_0]);
     (REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q:num`; `H':int->bool`; `S:num->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`; `h:num+int`;
      `h':num+int`; `y:int^2^2->R`] twq_op_family_comm) THEN
    ASM_SIMP_TAC[PAIR; MODULE_RING_MODULE; MULT_EQ_0]);
     (X_GEN_TAC `h:num+int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[]);
     ((REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
      GSYM(distinctness "sum"); UNWIND_THM1] THEN
    ASM_REWRITE_TAC[NUMBER_RULE `!m n:num. n divides m * n`]) THEN
     (EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[NUMBER_RULE `!m n:num. n divides m * n`]));
     (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);
     (SUBST1_TAC(ISPEC `ring_module(r:R ring)` (GSYM PAIR)) THEN
    MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_EQ_0; PAIR; MODULE_RING_MODULE]);
     (SUBST1_TAC(ISPEC `ring_module(r:R ring)` (GSYM PAIR)) THEN
    MATCH_MP_TAC COHCARRIER_J_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_EQ_0; PAIR; MODULE_RING_MODULE]);
     (REWRITE_TAC[FORALL_SUM_THM; twq2_rho] THEN CONJ_TAC THENL
    [X_GEN_TAC `l:num` THEN X_GEN_TAC `x:int^2^2->R` THEN
     REWRITE_TAC[COHCARRIER_OP_FAMILY; cohcarrier_gens; IN_UNION; IN_ELIM_THM;
       injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
     REPEAT STRIP_TAC THEN
     TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
       check (fun th -> is_var(lhs(concl th)) && is_var(rhs(concl th))))) THEN
     ((MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q:num`; `H:int->bool`;
         `H':int->bool`; `1`; `l:num`; `FST(ring_module(r:R ring))`;
         `SND(ring_module(r:R ring))`; `x:int^2^2->R`]
         COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME) THEN
       ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; COPRIME_1; ARITH_EQ] THEN
       NO_TAC) ORELSE
      (SUBGOAL_THEN `(l:num) divides N` ASSUME_TAC THENL
        [ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
       SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
        [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
       MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q:num`; `H:int->bool`;
         `H':int->bool`; `1`; `l:num`; `FST(ring_module(r:R ring))`;
         `SND(ring_module(r:R ring))`; `x:int^2^2->R`]
         COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD) THEN
       ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; COPRIME_1; ARITH_EQ]));
     X_GEN_TAC `d:int` THEN X_GEN_TAC `x:int^2^2->R` THEN
     REWRITE_TAC[COHCARRIER_OP_FAMILY; cohcarrier_gens; IN_UNION; IN_ELIM_THM;
       injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
     REPEAT STRIP_TAC THEN
     TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
       check (fun th -> is_var(lhs(concl th)) && is_var(rhs(concl th))))) THEN
     MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`;
       `H':int->bool`; `FST(ring_module(r:R ring))`;
       `SND(ring_module(r:R ring))`; `d:int`; `x:int^2^2->R`]
       twq_i_deg_diamond) THEN
     ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]]);
     (REWRITE_TAC[FORALL_SUM_THM; twq2_rho] THEN CONJ_TAC THENL
    [X_GEN_TAC `l:num` THEN X_GEN_TAC `y:int^2^2->R` THEN
     REWRITE_TAC[COHCARRIER_OP_FAMILY; cohcarrier_gens; IN_UNION; IN_ELIM_THM;
       injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
     REPEAT STRIP_TAC THEN
     TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
       check (fun th -> is_var(lhs(concl th)) && is_var(rhs(concl th))))) THEN
     ((MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `N * q:num`;
         `H':int->bool`; `1`; `l:num`; `FST(ring_module(r:R ring))`;
         `SND(ring_module(r:R ring))`; `y:int^2^2->R`]
         COHCARRIER_J_DEG_HECKE_T_COMM_FLAT) THEN
       ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; COPRIME_1; ARITH_EQ;
         MULT_EQ_0] THEN
       MESON_TAC[]) ORELSE
      (SUBGOAL_THEN `(l:num) divides N` ASSUME_TAC THENL
        [ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
       SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
        [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
       SUBGOAL_THEN `coprime(l:num,q)` ASSUME_TAC THENL
        [ASM_SMT_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
       MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `N * q:num`;
         `H':int->bool`; `1`; `l:num`; `FST(ring_module(r:R ring))`;
         `SND(ring_module(r:R ring))`; `y:int^2^2->R`]
         COHCARRIER_J_DEG_HECKE_T_COMM_OF_DVD_COPRIME) THEN
       ASM_SIMP_TAC[PAIR; MODULE_RING_MODULE; ARITH_EQ; MULT_EQ_0;
         MULT_CLAUSES; DIV_MULT] THEN
       MESON_TAC[]));
     X_GEN_TAC `d:int` THEN X_GEN_TAC `y:int^2^2->R` THEN
     REWRITE_TAC[COHCARRIER_OP_FAMILY; cohcarrier_gens; IN_UNION; IN_ELIM_THM;
       injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
     REPEAT STRIP_TAC THEN
     TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
       check (fun th -> is_var(lhs(concl th)) && is_var(rhs(concl th))))) THEN
     MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`;
       `H':int->bool`; `FST(ring_module(r:R ring))`;
       `SND(ring_module(r:R ring))`; `d:int`; `y:int^2^2->R`]
       twq_j_deg_diamond) THEN
     ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]]);
     (REWRITE_TAC[FORALL_SUM_THM] THEN CONJ_TAC THENL
    [X_GEN_TAC `l:num`; X_GEN_TAC `d:int`] THEN X_GEN_TAC `y:int^2^2->R` THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY; cohcarrier_gens; IN_UNION; IN_ELIM_THM;
      injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
    REPEAT STRIP_TAC THEN
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_var(lhs(concl th)) && is_var(rhs(concl th))))) THEN
    ((ASM_SIMP_TAC[] THEN NO_TAC) ORELSE ASM_MESON_TAC[]));
     (REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
      distinctness "sum"; GSYM(distinctness "sum")] THEN
    ASM_SMT_TAC[]);
     (REWRITE_TAC[distinctness "sum"; GSYM(distinctness "sum")]);
     (REWRITE_TAC[twq2_rho] THEN REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `(u:int) rem &N`] twq_diamond_inv) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]);
     (REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q:num`; `H':int->bool`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `u:int`] twq_diamond_inv) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; MULT_EQ_0]);
     (REWRITE_TAC[twq2_rho] THEN REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    ASM_SIMP_TAC[]);
     (REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
       ASM_SIMP_TAC[]);
     (REWRITE_TAC[twq2_rho] THEN REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    ASM_SIMP_TAC[]);
     (REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN ASM_SIMP_TAC[]);
     (REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN ASM_SIMP_TAC[]);
     (MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]);
     (MP_TAC(RING_RULE
     `!a b:K. a IN ring_carrier (k:K ring) /\ b IN ring_carrier k
              ==> ring_add k a (ring_sub k b a) = b`) THEN
    ASM_SMT_TAC[]);
     (UNDISCH_TAC `ring_add (k:K ring) (ring_pow k (a:K) 2)
       (ring_mul k (ring_of_num k q) ((thetabar:num+int->K) (INR (&q:int)))) =
       ring_mul k (thetabar (INL q)) a` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(RING_RULE
     `!a b:K. a IN ring_carrier (k:K ring) /\ b IN ring_carrier k /\
              ring_add k (ring_pow k a 2) (ring_mul k (ring_1 k) (ring_1 k)) =
              ring_mul k b a
              ==> ring_mul k a (ring_sub k b a) = ring_1 k`) THEN
    ASM_SMT_TAC[]);
     (MP_TAC(RING_RULE
     `!a b:K. a IN ring_carrier (k:K ring) /\ b IN ring_carrier k /\
              a = ring_sub k b a
              ==> ring_mul k (ring_of_num k 2) a = b`) THEN
    ASM_SMT_TAC[])])) in
  let twq2_mlat_restrict = (prove
   (`!(r:R ring) M (H:int->bool) (S:num->bool) (k:K ring) (alg:R->K)
     (thetabar:num+int->K).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ ring_homomorphism (r,k) alg /\ (!g. thetabar g IN ring_carrier
       k)
     ==> module r (FST(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 M H
       (ring_module r)),SND(cohcarrier_h1 M H (ring_module r)))
         (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module r)) k alg
           thetabar), \c. SND(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 M H
             (ring_module r)),SND(cohcarrier_h1 M H (ring_module r)))
               (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module r))
                 k alg thetabar) (ring_fractionate (poly_ring r
                   (cohcarrier_gens M S)) (ring_carrier (poly_ring r
                     (cohcarrier_gens M S)) DIFF cohcarrier_heckedata_mtheta r
                       (cohcarrier_gens M S) k alg thetabar) (poly_const r c)))
                         /\
         (!g x. g IN (cohcarrier_gens M S) /\ x IN
           group_carrier(FST(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 M H
             (ring_module r)),SND(cohcarrier_h1 M H (ring_module r)))
               (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module r))
                 k alg thetabar))
                ==> SND(cohcarrier_heckedata_ml r (FST(cohcarrier_h1 M H
                  (ring_module r)),SND(cohcarrier_h1 M H (ring_module r)))
                    (cohcarrier_gens M S) (cohcarrier_op_family M H
                      (ring_module r)) k alg thetabar) (ring_fractionate
                        (poly_ring r (cohcarrier_gens M S)) (ring_carrier
                          (poly_ring r (cohcarrier_gens M S)) DIFF
                            cohcarrier_heckedata_mtheta r (cohcarrier_gens M S)
                              k alg thetabar) (poly_var r g)) x IN
                                group_carrier(FST(cohcarrier_heckedata_ml r
                                  (FST(cohcarrier_h1 M H (ring_module
                                    r)),SND(cohcarrier_h1 M H (ring_module r)))
                                      (cohcarrier_gens M S)
                                        (cohcarrier_op_family M H (ring_module
                                        r)) k alg thetabar)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC twq_ml_restrict THEN
    ASM_REWRITE_TAC[PAIR] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
       ASM_REWRITE_TAC[MODULE_RING_MODULE];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
        `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
        `g:num+int`] COHCARRIER_OP_FAMILY_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
        `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
        `g:num+int`; `g':num+int`; `x:int^2^2->R`]
        COHCARRIER_OP_FAMILY_COMM) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]])) in
  prove
   (`!(r:R ring) (m:R->bool) (p:num) (N:num) (Tp:num->bool) (S:num->bool)
    (k:K ring) (alg:R->K) (thetabar:num+int->K) (q:num) (a:K).
     noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
     adically_complete r m /\ field k /\ ring_homomorphism (r,k) alg /\
     IMAGE alg (ring_carrier r) = ring_carrier k /\ ~(N = 0) /\
     (!v. v IN Tp ==> v divides N) /\ (!g. thetabar g IN ring_carrier k) /\
     (!d:int. thetabar (INR d) = ring_1 k) /\
     prime q /\ ~(q IN S) /\ ~(q divides N) /\ ring_of_num k q = ring_1 k /\
          a IN ring_carrier k /\
          ring_add k (ring_pow k a 2)
            (ring_mul k (ring_of_num k q) (thetabar (INR (&q:int)))) =
          ring_mul k (thetabar (INL q)) a /\
          ~(ring_mul k (ring_of_num k 2) a = thetabar (INL q))
     ==> let L = N * q
         and th = (\g:num+int. if g = INL q then a else thetabar g) in
         let M0 =
           cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg thetabar
         and M1 = cohcarrier_ml_at r L (cohcarrier_tw_units p L Tp) S k alg th
           in
         ?f. module_isomorphism r
              (restrict_scalars
                (cohcarrier_ml_at_frac r N S k alg thetabar o poly_const r) M0,
               restrict_scalars
                (cohcarrier_ml_at_frac r L S k alg th o poly_const r) M1) f /\
             (!l x. prime l /\ ~(l IN S) /\ ~(l divides L) /\
                    x IN group_carrier(FST M0)
                    ==> f (SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                    (poly_var r (INL l))) x) =
                        SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                 (poly_var r (INL l))) (f x)) /\
             (!d x. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                    x IN group_carrier(FST M0)
                    ==> f (SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                    (poly_var r (INR (d rem &N)))) x) =
                        SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                 (poly_var r (INR d))) (f x))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac; restrict_scalars;
      o_THM]) THEN
    (SUBGOAL_THEN
     `cohcarrier_tw_units p N Tp subgroup_of unit_group(integer_mod_ring N) /\
      cohcarrier_tw_units p (N * q) Tp subgroup_of
        unit_group(integer_mod_ring (N * q)) /\
      (!x:int. x IN group_carrier(unit_group(integer_mod_ring (N * q)))
               ==> (x IN cohcarrier_tw_units p (N * q) Tp <=>
                    x rem &N IN cohcarrier_tw_units p N Tp)) /\
      cohcarrier_level_le N (N * q) (cohcarrier_tw_units p N Tp)
        (cohcarrier_tw_units p (N * q) Tp) 1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[twq_tw_units_pre_h; COHCARRIER_LEVEL_LE_PRE_H;
        COHCARRIER_PRE_H_SUBGROUP; COHCARRIER_TW_UNITS_SUBGROUP] THEN
      REWRITE_TAC[cohcarrier_pre_h; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC]) THEN
    (MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:R ring`; `m:R->bool`; `N:num`;
      `cohcarrier_tw_units p N Tp`; `cohcarrier_tw_units p (N * q) Tp`;
      `S:num->bool`; `q:num`; `k:K ring`; `alg:R->K`; `thetabar:num+int->K`;
      `a:K`] twq2_al)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `fal:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
        num)->R)->bool)` STRIP_ASSUME_TAC) THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:R ring`; `m:R->bool`; `N:num`;
      `cohcarrier_tw_units p N Tp`; `S:num->bool`; `q:num`; `k:K ring`;
      `alg:R->K`; `thetabar:num+int->K`] twq2_reindex)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `fre:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
        num)->R)->bool)` STRIP_ASSUME_TAC)) THEN
    (W(fun (asl,w) ->
     let iso n = snd(find (fun (_,th) -> let t = concl th in
         (try fst(dest_const(fst(strip_comb t))) = "module_isomorphism" &&
              fst(dest_var(rand t)) = n
          with Failure _ -> false)) asl) in
     ASSUME_TAC(MATCH_MP MODULE_ISOMORPHISM_COMPOSE
       (CONJ (iso "fal") (iso "fre"))))) THEN
    (W(fun (asl,w) ->
     let th = snd(find (fun (_,th) ->
         let t = concl th in
        (try fst(dest_const(fst(strip_comb t))) = "module_isomorphism" &&
             fst(dest_const(fst(strip_comb(rand t)))) = "o"
         with Failure _ -> false)) asl) in
     let pr = rand(rator(concl th)) in
     let m1, m0 = dest_pair pr in
     let g1, e1 = dest_pair m1 and g0, e0 = dest_pair m0 in
     let c1, b1 = dest_abs e1 and c0, b0 = dest_abs e0 in
     let g = `g:num+int` in
     let rho = `if ?l. (g:num+int) = INL l then g else INR(OUTR g rem &N)` in
     let pv x = mk_comb(`(poly_var:R ring->num+int->(num+int->num)->R) r`, x)
     and pc x = mk_comb(`(poly_const:R ring->R->(num+int->num)->R) r`, x) in
     let actM = mk_abs(g, subst [pv g, pc c1] b1) in
     let actN = mk_abs(g, subst [pv rho, pc c0] b0) in
     let pp = `{g:num+int | g IN cohcarrier_gens (N * q) S /\ ~(g = INL q)}` in
     MP_TAC(ISPECL [`r:R ring`; g1; e1; g0; e0; rand(concl th); pp; actM; actN]
       twq_iso_inv_compat))) THEN
    (ASSUM_LIST(fun ths -> EVERY (mapfilter (fun th ->
      ASSUME_TAC(REWRITE_RULE[] (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
        (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)))) ths))) THEN
    (ANTS_TAC THENL
    [MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:R ring`; `N * q:num`;
       `cohcarrier_tw_units p (N * q) Tp`; `S:num->bool`; `k:K ring`;
       `alg:R->K`; `\g:num+int. if g = INL q then (a:K) else thetabar g`]
       twq2_mlat_restrict)) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
        [ASM_SMT_TAC[PRIME_IMP_NZ];
         GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
       STRIP_TAC] THEN
     MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:R ring`; `N:num`;
       `cohcarrier_tw_units p N Tp`; `S:num->bool`; `k:K ring`; `alg:R->K`;
       `thetabar:num+int->K`] twq2_mlat_restrict)) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
     ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
     (CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
     (DISCH_THEN(X_CHOOSE_THEN
       `fi:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
         num)->R)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ci" o
        REWRITE_RULE[IN_ELIM_THM]))) THEN
    EXISTS_TAC `fi:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->
      R)#((num+int->num)->R)->bool)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "ci" (MP_TAC o SPECL [`INL l:num+int`;
       `x:((int^2^2->R)#((num+int->num)->R)->bool)`]) THEN
      REWRITE_TAC[twq2_rho] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM;
          injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
        ASM_SMT_TAC[NUMBER_RULE `!m q:num. q divides m * q`];
        SIMP_TAC[]];
      USE_THEN "ci" (MP_TAC o SPECL [`INR d:num+int`;
        `x:((int^2^2->R)#((num+int->num)->R)->bool)`]) THEN
      REWRITE_TAC[twq2_rho] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM;
          injectivity "sum"; distinctness "sum"; GSYM(distinctness "sum")] THEN
        ASM_SMT_TAC[];
        SIMP_TAC[]]])]));;

(* ========================================================================= *)
(* COHCARRIER_ML_AT_TW_QOLD_EQUIV: a finite set Q of primes, level N to      *)
(* level cohcarrier_tw_level N Q, by induction over Q from the one-prime     *)
(* step.                                                                     *)
(* ========================================================================= *)

let COHCARRIER_ML_AT_TW_QOLD_EQUIV =
  let twq2_level_insert = (prove
   (`!N (Q:num->bool) q.
       FINITE Q /\ ~(q IN Q)
       ==> cohcarrier_tw_level N (q INSERT Q) = cohcarrier_tw_level N Q * q`,
    SIMP_TAC[cohcarrier_tw_level; NPRODUCT_CLAUSES; I_THM] THEN
    REWRITE_TAC[MULT_AC])) in
  let twq2_nproduct_ndvd = (prove
   (`!Q:num->bool.
       FINITE Q
       ==> !q. prime q /\ ~(q IN Q) /\ (!x. x IN Q ==> prime x)
               ==> ~(q divides nproduct Q I)`,
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT; NOT_IN_EMPTY; I_THM; DIVIDES_ONE;
      DE_MORGAN_THM] THEN
    CONJ_TAC THENL [MESON_TAC[PRIME_1]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `x:num`; `nproduct s (I:num->num)`] PRIME_DIVPROD)
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ASM_MESON_TAC[]])) in
  let twq2_nproduct_nz = (prove
   (`!Q:num->bool.
       FINITE Q ==> (!x. x IN Q ==> prime x) ==> ~(nproduct Q I = 0)`,
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT; I_THM; MULT_EQ_0; ARITH_EQ] THEN
    MESON_TAC[PRIME_IMP_NZ])) in
  prove
   (`!(r:R ring) (m:R->bool) (p:num) (N:num) (Tp:num->bool) (S:num->bool)
    (k:K ring) (alg:R->K) (thetabar:num+int->K) (Q:num->bool) (al:num->K).
     noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
     adically_complete r m /\ field k /\ ring_homomorphism (r,k) alg /\
     IMAGE alg (ring_carrier r) = ring_carrier k /\ ~(N = 0) /\
     (!v. v IN Tp ==> v divides N) /\ (!g. thetabar g IN ring_carrier k) /\
     (!d:int. thetabar (INR d) = ring_1 k) /\
     FINITE Q /\
     (!q. q IN Q
        ==> prime q /\ ~(q IN S) /\ ~(q divides N) /\
          ring_of_num k q = ring_1 k /\
          al q IN ring_carrier k /\
          ring_add k (ring_pow k (al q) 2)
            (ring_mul k (ring_of_num k q) (thetabar (INR (&q:int)))) =
          ring_mul k (thetabar (INL q)) (al q) /\
          ~(ring_mul k (ring_of_num k 2) (al q) = thetabar (INL q)))
     ==> let L = cohcarrier_tw_level N Q
         and th = (\g:num+int. if ?q. q IN Q /\ g = INL q then al (OUTL g)
                                   else thetabar g) in
         let M0 =
           cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg thetabar
         and M1 = cohcarrier_ml_at r L (cohcarrier_tw_units p L Tp) S k alg th
           in
         ?f. module_isomorphism r
              (restrict_scalars
                (cohcarrier_ml_at_frac r N S k alg thetabar o poly_const r) M0,
               restrict_scalars
                (cohcarrier_ml_at_frac r L S k alg th o poly_const r) M1) f /\
             (!l x. prime l /\ ~(l IN S) /\ ~(l divides L) /\
                    x IN group_carrier(FST M0)
                    ==> f (SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                    (poly_var r (INL l))) x) =
                        SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                 (poly_var r (INL l))) (f x)) /\
             (!d x. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                    x IN group_carrier(FST M0)
                    ==> f (SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                    (poly_var r (INR (d rem &N)))) x) =
                        SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                 (poly_var r (INR d))) (f x))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`Q:num->bool`,`Q:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC) THENL
    [(REWRITE_TAC[NOT_IN_EMPTY; cohcarrier_tw_level; NPRODUCT_CLAUSES;
      MULT_CLAUSES; ETA_AX] THEN
    EXISTS_TAC `\x:((int^2^2->R)#((num+int->num)->R)->bool). x` THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_ID] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(d:int) rem &N = d` SUBST1_TAC THENL
     [UNDISCH_TAC `(d:int) IN group_carrier(unit_group(integer_mod_ring N))`
       THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
      SUBGOAL_THEN `0 < N` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[];
      REFL_TAC]);
     ((MAP_EVERY X_GEN_TAC [`q:num`; `Q:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(LABEL_TAC "hq") THEN
    USE_THEN "hq" (MP_TAC o SPEC `q:num`) THEN REWRITE_TAC[IN_INSERT] THEN
    STRIP_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "hq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `f0:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
        num)->R)->bool)` STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN `!x:num. x IN Q ==> prime x` ASSUME_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      USE_THEN "hq" (MP_TAC o SPEC `x:num`) THEN ASM_SIMP_TAC[IN_INSERT];
      ALL_TAC]) THEN
    (MP_TAC(BETA_RULE(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
     [`r:R ring`; `m:R->bool`; `p:num`; `cohcarrier_tw_level N Q`;
      `Tp:num->bool`; `S:num->bool`; `k:K ring`; `alg:R->K`;
      `\g:num+int. if ?q'. q' IN Q /\ g = INL q' then (al:num->K) (OUTL g)
                   else thetabar g`; `q:num`; `(al:num->K) q`]
     COHCARRIER_ML_AT_TW_QOLD_STEP))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      (SUBGOAL_THEN `~(?q'. q' IN Q /\ (q:num) = q')` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_add (k:K ring) (ring_pow k ((al:num->K) q) 2)
       (ring_mul k (ring_of_num k q) (thetabar (INR (&q:int)))) =
       ring_mul k (thetabar (INL q)) (al q)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[distinctness "sum"; GSYM(distinctness "sum");
      injectivity "sum"] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[cohcarrier_tw_level; MULT_EQ_0] THEN
      ASM_SMT_TAC[twq2_nproduct_nz];
      REWRITE_TAC[cohcarrier_tw_level] THEN ASM_SMT_TAC[DIVIDES_RMUL];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q0:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[OUTL] THEN USE_THEN "hq" (MP_TAC o SPEC `q0:num`) THEN
      ASM_SIMP_TAC[IN_INSERT];
      REWRITE_TAC[cohcarrier_tw_level] THEN
      MP_TAC(SPEC `Q:num->bool` twq2_nproduct_ndvd) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[PRIME_DIVPROD]]);
      ALL_TAC]) THEN
    (DISCH_THEN(X_CHOOSE_THEN
      `f1:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
        num)->R)->bool)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `cohcarrier_tw_level N (q INSERT Q) = cohcarrier_tw_level N Q * q`
    SUBST1_TAC THENL [ASM_SIMP_TAC[twq2_level_insert]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\g:num+int. if ?q'. (q' = q \/ q' IN Q) /\ g = INL q'
                   then (al:num->K) (OUTL g) else thetabar g) =
      (\g. if g = INL q then al q
           else if ?q'. q' IN Q /\ g = INL q' then al (OUTL g)
           else thetabar g)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:num+int` THEN
      ASM_CASES_TAC `g = INL (q:num):num+int` THEN
      ASM_REWRITE_TAC[OUTL; injectivity "sum"] THENL
       [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]];
      ALL_TAC]) THEN
    ((ASSUM_LIST(fun ths -> EVERY (mapfilter (fun th ->
      ASSUME_TAC(REWRITE_RULE[restrict_scalars]
        (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
          (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)))) ths)) THEN
    EXISTS_TAC `(f1:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->
      R)#((num+int->num)->R)->bool)) o
        (f0:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
          num)->R)->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN ASM_SMT_TAC[]; ALL_TAC])
       THEN
    (CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM]) THENL
    [(SUBGOAL_THEN `~((l:num) divides cohcarrier_tw_level N Q)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[]);
     (SUBGOAL_THEN
     `(d:int) rem &(cohcarrier_tw_level N Q) IN
      group_carrier(unit_group(integer_mod_ring (cohcarrier_tw_level N Q)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_UNITS_REM_OF_DIVIDES THEN EXISTS_TAC
       `cohcarrier_tw_level N Q * q`
      THEN ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL] THEN
      REWRITE_TAC[cohcarrier_tw_level; MULT_EQ_0; DE_MORGAN_THM] THEN
      ASM_SIMP_TAC[twq2_nproduct_nz];
      ALL_TAC]) THEN
     (SUBGOAL_THEN `((d:int) rem &(cohcarrier_tw_level N Q)) rem &N = d rem &N`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[cohcarrier_tw_level; GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[])]))]);;
