(* ========================================================================= *)
(* Ihara at the level of H1: Ihara's lemma in the Eisenstein form, over the  *)
(* coefficients reduced modulo the uniformizer, gives the form modulo the    *)
(* uniformizer that the rung at p assumes. The coefficient change of H1      *)
(* along a module map rho commutes with cohcarrier_i_deg, with the           *)
(* corestrictions (T_l, the lower operator, cohcarrier_j_deg) and with the   *)
(* diamond operators, and its kernel is w H1 when the kernel of rho is w V.  *)
(* The file needs FLT/cohlower.ml.                                           *)
(*                                                                           *)
(*   cohcarrier_coeff_map and COHCARRIER_COEFF_MAP_HOMOMORPHISM,             *)
(*   COHCARRIER_COEFF_MAP_I_DEG, COHCARRIER_COEFF_MAP_CORES,                 *)
(*   COHCARRIER_COEFF_MAP_DIAMOND_RAW and COHCARRIER_COEFF_MAP_KERNEL: the   *)
(*   coefficient change.                                                     *)
(*                                                                           *)
(*   COHCARRIER_IHARA_MOD_UNIFORMIZER_OF_EISENSTEIN and                      *)
(*   COHCARRIER_IHARA_COMB_MOD_UNIFORMIZER_OF_EISENSTEIN: Ihara modulo the   *)
(*   uniformizer.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

needs "FLT/cohlower.ml";;

(* ------------------------------------------------------------------------- *)
(* The coefficient change. For a module map rho from (V,e) to (V',e'),       *)
(* cohcarrier_coeff_map M H rho: f |-> rho o f on Gamma_H(M), a module map   *)
(* from H1(M,H,V) to H1(M,H,V') (COHCARRIER_COEFF_MAP_HOMOMORPHISM;          *)
(* COHCARRIER_H1_VALUES: the values of an element of H1 lie in V).           *)
(* Postcomposition commutes with the precompositions cohcarrier_i_deg        *)
(* (COHCARRIER_COEFF_MAP_I_DEG) and cohcarrier_diamond_raw                   *)
(* (COHCARRIER_COEFF_MAP_DIAMOND_RAW), and with the corestrictions, as rho   *)
(* preserves finite sums (COHCARRIER_COEFF_MAP_CORES, so with T_l, the lower *)
(* operator and cohcarrier_j_deg). If the kernel of rho is w V and w is      *)
(* injective on V (V = O with V' = O/w, for O a domain), the kernel of the   *)
(* coefficient change is w H1: an f with all values in w V is w f' for the   *)
(* homomorphism f' of the quotients (COHCARRIER_COEFF_MAP_KERNEL), and w H1  *)
(* maps to 0 (COHCARRIER_COEFF_MAP_SMUL_KERNEL).                             *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_coeff_map = new_definition
 `cohcarrier_coeff_map M (H:int->bool) (rho:B->C) (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M H) (rho o f)`;;

let COHCARRIER_H1_VALUES = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) e f g.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        g IN cohcarrier_gamma_h M H
        ==> f g IN group_carrier V`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
   `(f:int^2^2->B) IN
    group_carrier(FST(cohcarrier_h1 M (H:int->bool) (V:B group,e:R->B->B)))`
   THEN REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

let COHCARRIER_COEFF_MAP_HOMOMORPHISM = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) e (V':C group) e' rho.
        H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ module r (V',e') /\
        module_homomorphism r ((V,e),(V',e')) rho
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M H (V',e'))
             (cohcarrier_coeff_map M H rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B))) /\
          g IN cohcarrier_gamma_h M H
          ==> (f:int^2^2->B) g IN group_carrier V`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M:num`; `H:int->bool`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> can (find_term ((=) `rho:B->C`)) (concl th))) THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V':C group,e':R->C->C)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  ASM_REWRITE_TAC[COHCARRIER_H1_OPS; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->B` THEN STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `V:B group` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:int^2^2->B`; `f':int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_coeff_map; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `group_homomorphism (V:B group,V':C group) rho` THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`a:R`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_coeff_map; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let COHCARRIER_COEFF_MAP_I_DEG = prove
 (`!M M' (H:int->bool) (H':int->bool) d (rho:B->C) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0)
        ==> cohcarrier_coeff_map M' H' rho (cohcarrier_i_deg M' H' d f) =
            cohcarrier_i_deg M' H' d (cohcarrier_coeff_map M H rho f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_coeff_map; cohcarrier_i_deg; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `z:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower d z IN cohcarrier_gamma_h M (H:int->bool)`
  (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
  MAP_EVERY EXISTS_TAC [`M':num`; `H':int->bool`] THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_COEFF_MAP_DIAMOND_RAW = prove
 (`!M (H:int->bool) s (rho:B->C) f.
        s IN congruence_subgroup_0 M
        ==> cohcarrier_coeff_map M H rho (cohcarrier_diamond_raw M H s f) =
            cohcarrier_diamond_raw M H s (cohcarrier_coeff_map M H rho f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_coeff_map; cohcarrier_diamond_raw; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL]);;

let COHCARRIER_COEFF_MAP_KERNEL = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) e (V':C group) (e':R->C->C)
    rho w f.
        H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ w IN ring_carrier r /\
        (!x. x IN group_carrier V
             ==> (rho x = group_id V' <=>
                  ?y. y IN group_carrier V /\ x = e w y)) /\
        (!x y. x IN group_carrier V /\ y IN group_carrier V /\ e w x = e w y
               ==> x = y) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        cohcarrier_coeff_map M H rho f =
        group_id(FST(cohcarrier_h1 M H (V',e')))
        ==> ?f'. f' IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
                 f = SND(cohcarrier_h1 M H (V,e)) w f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h M H
        ==> (f:int^2^2->B) g IN group_carrier V /\
            ?y:B. y IN group_carrier V /\ f g = e (w:R) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:int^2^2->B) g IN group_carrier V` ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_H1_VALUES THEN
      MAP_EVERY EXISTS_TAC
       [`r:R ring`; `M:num`; `H:int->bool`; `e:R->B->B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `(f:int^2^2->B) g` th)) o
      check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `rho:B->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:int^2^2` o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `rho:B->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[COHCARRIER_H1_OPS; cohcarrier_coeff_map; RESTRICTION;
                    o_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (cohcarrier_gamma_h M H)
     (\g. @y:B. y IN group_carrier V /\ (f:int^2^2->B) g = e (w:R) y)` THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h M H
        ==> (@y:B. y IN group_carrier V /\ (f:int^2^2->B) g = e (w:R) y) IN
              group_carrier V /\
            f g = e w (@y:B. y IN group_carrier V /\ f g = e w y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV SELECT_CONV) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `cohcarrier_gamma_h M (H:int->bool)`)) (concl th) &&
      can (find_term ((=) `w:R`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) (f:int^2^2->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 M (H:int->bool) (V:B group,e:R->B->B)))`
    THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`g1:int^2^2`; `g2:int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) g1 g2 IN
      cohcarrier_gamma_h M (H:int->bool)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(MP (SPEC `group_mul (special_linear_group integer_ring) g1
                         (g2:int^2^2)` th)
                (ASSUME `group_mul (special_linear_group integer_ring) g1
                          (g2:int^2^2) IN cohcarrier_gamma_h M (H:int->bool)`))
      THEN
      MP_TAC(MP (SPEC `g1:int^2^2` th)
                (ASSUME `(g1:int^2^2) IN cohcarrier_gamma_h M (H:int->bool)`))
      THEN
      MP_TAC(MP (SPEC `g2:int^2^2` th)
                (ASSUME `(g2:int^2^2) IN cohcarrier_gamma_h M (H:int->bool)`)))
      o check (fun th -> is_forall(concl th) &&
               can (find_term is_select) (concl th))) THEN
    ABBREV_TAC
     `y2 = @y:B. y IN group_carrier V /\ (f:int^2^2->B) g2 = e (w:R) y` THEN
    ABBREV_TAC
     `y1 = @y:B. y IN group_carrier V /\ (f:int^2^2->B) g1 = e (w:R) y` THEN
    ABBREV_TAC
     `yp = @y:B. y IN group_carrier V /\
                 (f:int^2^2->B) (group_mul (special_linear_group integer_ring)
                                   g1 g2) = e (w:R) y` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `e:R->B->B`)) (concl th) &&
      (let b = snd(strip_forall(concl th)) in
       is_imp b && is_eq(rand b) && is_var(lhs(rand b))))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th])
      o check (fun th -> concl th = `module (r:R ring) (V:B group,e)`)) THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o
                          check (fun th -> concl th = t)))
     [`(f:int^2^2->B) g1 = (e:R->B->B) w y1`;
      `(f:int^2^2->B) g2 = (e:R->B->B) w y2`;
      `(f:int^2^2->B) (group_mul (special_linear_group integer_ring) g1 g2) =
       (e:R->B->B) w yp`] THEN
    UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H),V) (f:int^2^2->B)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED];
    REWRITE_TAC[COHCARRIER_H1_OPS; FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[];
      UNDISCH_TAC `(f:int^2^2->B) IN
        group_carrier(FST(cohcarrier_h1 M (H:int->bool)
                            (V:B group,e:R->B->B)))`
      THEN ASM_SIMP_TAC[IN_ELIM_THM; EXTENSIONAL]]]);;

let COHCARRIER_COEFF_MAP_SMUL_KERNEL = prove
 (`!(l:R ring) M (H:int->bool) (V:B group) e (V':C group) (e':R->C->C)
    rho w x.
        H subgroup_of unit_group(integer_mod_ring M) /\ module l (V,e) /\
        w IN ring_carrier l /\
        (!x. x IN group_carrier V
             ==> (rho x = group_id V' <=>
                  ?y. y IN group_carrier V /\ x = e w y)) /\
        x IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_coeff_map M H rho (SND(cohcarrier_h1 M H (V,e)) w x) =
            group_id(FST(cohcarrier_h1 M H (V',e')))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COHCARRIER_H1_OPS; cohcarrier_coeff_map; FUN_EQ_THM;
              RESTRICTION; o_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:int^2^2->B) g IN group_carrier V` ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC [`l:R ring`; `M:num`; `H:int->bool`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:R->B->B) w ((x:int^2^2->B) g)` o
    check (fun th -> is_forall(concl th) &&
           can (find_term ((=) `rho:B->C`)) (concl th))) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) o
      check (fun th -> concl th = `module (l:R ring) (V:B group,e)`));
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `(x:int^2^2->B) g` THEN
    ASM_REWRITE_TAC[]]);;
