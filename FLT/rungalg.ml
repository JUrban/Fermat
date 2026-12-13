(* ========================================================================= *)
(* Rung at p I: the algebra of the level-raising rung at p, in the module    *)
(* language of ISOMORPHISM_AND_FREE_OF_LADDER. Two degeneracy legs combine   *)
(* into maps i, j with j o i = Delta; at the point, Delta is (alpha -        *)
(* beta)(alpha^2 - 1) for the unit root alpha of X^2 - T_p X + p; and        *)
(* saturation (Ihara) with a rank bound gives the image of the torsion. The  *)
(* file needs FLT/numcrit.ml, ANT/valuation_ring.ml and                      *)
(* ANT/ideal_arith.ml.                                                       *)
(*                                                                           *)
(*   RUNG_LEGS_COMBINATION_TWO: two legs combined.                           *)
(*                                                                           *)
(*   RUNG_DELTA_SQ_SUB and RUNG_DELTA_IDEAL_UNIT_ROOT: Delta at the point.   *)
(*                                                                           *)
(*   SATURATED_SUBMODULE_EQ_OF_DIMENSION_LE,                                 *)
(*   MODULE_HOMOMORPHISM_SATURATED_INJECTIVE,                                *)
(*   MODULE_HOMOMORPHISM_SATURATED_IMAGE_EQ and                              *)
(*   TORSION_IMAGE_OF_SATURATED_RANK_LE: the image of the torsion.           *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

needs "FLT/numcrit.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_arith.ml";;

(* ------------------------------------------------------------------------- *)
(* The image of the torsion, over a DVR O with uniformizer w and finite free *)
(* modules. SATURATED_SUBMODULE_EQ_OF_DIMENSION_LE: a saturated submodule W  *)
(* of a submodule B equals B if B has rank at most that of W                 *)
(* (PID_SATURATED_SUBMODULE_RETRACTION and PID_MODULE_COMPLEMENT_TRIVIAL).   *)
(* MODULE_HOMOMORPHISM_SATURATED_INJECTIVE: a map i with i v in w M' only    *)
(* for v in w M is injective (Krull's intersection theorem).                 *)
(* MODULE_HOMOMORPHISM_SATURATED_IMAGE_EQ: such an i maps a saturated        *)
(* submodule A onto every submodule B that contains i(A) and has rank at     *)
(* most that of A. TORSION_IMAGE_OF_SATURATED_RANK_LE: for a T-module M and  *)
(* a T'-module M', such an i is injective and maps the torsion M[ker pi]     *)
(* onto M'[ker pi'] when it maps it into M'[ker pi'] and rank M'[ker pi'] <= *)
(* rank M[ker pi].                                                           *)
(* ------------------------------------------------------------------------- *)

let SATURATED_SUBMODULE_EQ_OF_DIMENSION_LE = prove
 (`!(l:L ring) (G:N group) (e:L->N->N) sb w b.
        PID l /\ module l (G,e) /\ FINITE sb /\ module_basis l (G,e) sb /\
        submodule l (G,e) w /\ submodule l (G,e) b /\ w SUBSET b /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\
               x IN group_carrier G /\ e c x IN w
               ==> x IN w) /\
        module_dimension l (subgroup_generated G b,e) <=
        module_dimension l (subgroup_generated G w,e)
        ==> w = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 l:L = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; integral_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:N->bool) subgroup_of G /\ (w:N->bool) subgroup_of G /\
                b SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:N group) b) = b`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `module l (subgroup_generated (G:N group) b,(e:L->N->N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:N group`; `e:L->N->N`; `sb:N->bool`;
                 `b:N->bool`] PID_SUBMODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sbb:N->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `G:N group`; `e:L->N->N`; `sb:N->bool`;
                 `w:N->bool`] PID_SUBMODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:N->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `submodule l (subgroup_generated (G:N group) b,(e:L->N->N)) w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `subgroup_generated (G:N group) b`;
                 `e:L->N->N`; `sbb:N->bool`; `w:N->bool`]
    PID_SATURATED_SUBMODULE_RETRACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `w:N->bool`)) (concl th) &&
      can (find_term ((=) `ring_0(l:L ring)`)) (concl th))) THEN
    EXISTS_TAC `c:L` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `r:N->N` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `group_homomorphism(subgroup_generated (G:N group) b,
                       subgroup_generated G b) (r:N->N)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN b
        ==> (r:N->N) x IN w /\
            r (group_mul G (group_inv G (r x)) x) = group_id G /\
            group_mul G (group_inv G (r x)) x IN b`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:N` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:N->N) x IN w /\ r x IN b` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[subgroup_of]] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> can (find_term ((=) `r:N->N`)) (concl th) &&
             fst(dest_const(fst(strip_comb(concl th)))) =
             "group_homomorphism")) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_inv G ((r:N->N) x) IN b` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(r:N->N) x IN w`)]) o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `w:N->bool`)) (concl th) &&
        not(can (find_term ((=) `ring_0(l:L ring)`)) (concl th)))) THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `subgroup_generated (G:N group) b`;
                 `e:L->N->N`; `sbb:N->bool`; `w:N->bool`;
                 `{x | x IN b /\ (r:N->N) x = group_id G}`; `bw:N->bool`]
    PID_MODULE_COMPLEMENT_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`subgroup_generated (G:N group) b`;
                       `subgroup_generated (G:N group) b`; `r:N->N`]
          SUBGROUP_GROUP_KERNEL) THEN
        ASM_REWRITE_TAC[group_kernel; CONJUNCT2 SUBGROUP_GENERATED];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
         [ASM_SMT_TAC[MODULE_SMUL];
          FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP
            MODULE_HOMOMORPHISM_SMUL th]) THEN
          FIRST_ASSUM(fun th -> ASM_SIMP_TAC[REWRITE_RULE[CONJUNCT2
            SUBGROUP_GENERATED] (MATCH_MP MODULE_SMUL_ID th)])]];
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
      X_GEN_TAC `x:N` THEN EQ_TAC THENL
       [ASM_MESON_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[subgroup_of]];
      REWRITE_TAC[group_setmul; CONJUNCT2 SUBGROUP_GENERATED] THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:N` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
         ASM_SMT_TAC[subgroup_of; SUBSET];
        DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`(r:N->N) x`; `group_mul G (group_inv G ((r:N->N) x)) x`] THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `(x:N) IN group_carrier G /\ (r:N->N) x IN
          group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID]];
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
      MP_TAC(ISPECL [`l:L ring`; `(subgroup_generated (G:N group)
        b,(e:L->N->N))`;
                     `sbb:N->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
      MP_TAC(ISPECL [`l:L ring`; `(subgroup_generated (G:N group)
        w,(e:L->N->N))`;
                     `bw:N->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
      ASM_SIMP_TAC[MODULE_SUBMODULE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G ((r:N->N) x)) x` o
    GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
      is_eq(concl th) && rand(concl th) = `{group_id (G:N group)}`)) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; IN_SING] THEN
  SUBGOAL_THEN `(x:N) IN group_carrier G /\ (r:N->N) x IN group_carrier G /\
                r x IN w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_RULE
   `group_mul (G:N group) (group_inv G a) x = group_id G <=> x = a`] THEN
  ASM_SMT_TAC[]);;

let MODULE_HOMOMORPHISM_SATURATED_INJECTIVE = prove
 (`!(l:L ring) (G:M group) e sb (G':N group) e' sb' (i:M->N) w.
        DVR l /\ maximal_ideal l (ideal_generated l {w}) /\
        w IN ring_carrier l /\
        module l (G,e) /\ FINITE sb /\ module_basis l (G,e) sb /\
        module l (G',e') /\ FINITE sb' /\ module_basis l (G',e') sb' /\
        module_homomorphism l ((G,e),(G',e')) i /\
        (!v x. v IN group_carrier G /\ x IN group_carrier G' /\ i v = e' w x
               ==> ?v1. v1 IN group_carrier G /\ v = e w v1)
        ==> !x y. x IN group_carrier G /\ y IN group_carrier G /\ i x = i y
                  ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ noetherian_ring l /\
                local_ring l /\ ~(w:L = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR(l:L ring)` THEN REWRITE_TAC[DVR; PID] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN ASM_REWRITE_TAC[PID];
      DISCH_TAC THEN
      UNDISCH_TAC `maximal_ideal l (ideal_generated l {w:L})` THEN
      ASM_REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_torsion l (G':N group,e':L->N->N) = {group_id G'}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_TORSION_FREE THEN
    EXISTS_TAC `sb':N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(G:M group,G':N group) i` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier G /\ (i:M->N) v = group_id G'
        ==> v = group_id G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. ?u. u IN group_carrier G /\ (i:M->N) u = group_id G' /\
              v = (e:L->M->M) (ring_pow l w n) u`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [EXISTS_TAC `v:M` THEN ASM_REWRITE_TAC[ring_pow] THEN
        ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL
          (ASSUME `module l (G:M group,e:L->M->M)`)];
        FIRST_X_ASSUM(X_CHOOSE_THEN `u:M` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`u:M`; `group_id G':N`] o check
          (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `w:L`)) (concl th))) THEN
        ASM_SIMP_TAC[GROUP_ID; MATCH_MP MODULE_SMUL_ID
          (ASSUME `module l (G':N group,e':L->N->N)`)] THEN
        DISCH_THEN(X_CHOOSE_THEN `u1:M` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `u1:M` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `module_torsion l (G':N group,e':L->N->N) =
                       {group_id G'}` THEN
          REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
          DISCH_THEN(MP_TAC o SPEC `(i:M->N) u1`) THEN
          SUBGOAL_THEN
           `(i:M->N) u1 IN group_carrier G' /\
            (e':L->N->N) w (i u1) = group_id G'`
          STRIP_ASSUME_TAC THENL
           [CONJ_TAC THENL
             [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
                MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
              ASM_REWRITE_TAC[];
              FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP
                MODULE_HOMOMORPHISM_SMUL th)]) THEN
              ASM_MESON_TAC[]];
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            EXISTS_TAC `w:L` THEN ASM_REWRITE_TAC[]];
          REWRITE_TAC[ring_pow] THEN
          ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
            (ASSUME `module l (G:M group,e:L->M->M)`); RING_POW] THEN
          ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_SMUL_SYM
            (ASSUME `module l (G:M group,e:L->M->M)`); RING_POW]]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[FST; SND]
     (ISPECL [`l:L ring`; `(G:M group,e:L->M->M)`;
              `ideal_generated l {w:L}`; `v:M`]
      KRULL_INTERSECTION_LOCAL)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL];
      REWRITE_TAC[finitely_generated_module] THEN EXISTS_TAC `sb:M->bool` THEN
      ASM_SMT_TAC[module_basis; module_independent];
      X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `u:M` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `(G:M group,e:L->M->M)`;
                     `ideal_generated l {w:L}`; `n:num`;
                     `ring_pow l (w:L) n`; `u:M`] MODULE_IDEAL_POW_INC) THEN
      ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SELF; RING_POW;
                   FST; SND]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G x (group_inv G y):M`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
    MATCH_MP GROUP_HOMOMORPHISM_MUL th; MATCH_MP
      GROUP_HOMOMORPHISM_INV th]) THEN
  SUBGOAL_THEN `(i:M->N) y IN group_carrier G'` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_RULE
   `group_mul (G:M group) x (group_inv G y) = group_id G <=> x = y`]);;

let MODULE_HOMOMORPHISM_SATURATED_IMAGE_EQ = prove
 (`!(l:L ring) (G:M group) e sb (G':N group) e' sb' (i:M->N) w a b.
        DVR l /\ maximal_ideal l (ideal_generated l {w}) /\
        w IN ring_carrier l /\
        module l (G,e) /\ FINITE sb /\ module_basis l (G,e) sb /\
        module l (G',e') /\ FINITE sb' /\ module_basis l (G',e') sb' /\
        module_homomorphism l ((G,e),(G',e')) i /\
        (!v x. v IN group_carrier G /\ x IN group_carrier G' /\ i v = e' w x
               ==> ?v1. v1 IN group_carrier G /\ v = e w v1) /\
        submodule l (G,e) a /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\
               x IN group_carrier G /\ e c x IN a
               ==> x IN a) /\
        submodule l (G',e') b /\ IMAGE i a SUBSET b /\
        module_dimension l (subgroup_generated G' b,e') <=
        module_dimension l (subgroup_generated G a,e)
        ==> IMAGE i a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `e:L->M->M`; `sb:M->bool`;
                 `G':N group`; `e':L->N->N`; `sb':N->bool`; `i:M->N`; `w:L`]
    MODULE_HOMOMORPHISM_SATURATED_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ PID l /\ ~(w:L = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR(l:L ring)` THEN REWRITE_TAC[DVR; PID] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal l (ideal_generated l {w:L})` THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_torsion l (G':N group,e':L->N->N) = {group_id G'}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_TORSION_FREE THEN
    EXISTS_TAC `sb':N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule l (G':N group,e':L->N->N) (IMAGE (i:M->N) a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
      [`l:L ring`; `(G:M group,e:L->M->M)`; `(G':N group,e':L->N->N)`]
      SUBMODULE_HOMOMORPHIC_IMAGE)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:M->bool) SUBSET group_carrier G /\ IMAGE (i:M->N) a SUBSET
    group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. x IN group_carrier G' /\
          (e':L->N->N) (ring_pow l w s) x IN IMAGE (i:M->N) a
          ==> x IN IMAGE i a`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ring_pow] THEN X_GEN_TAC `x:N` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term ((=) `ring_1(l:L ring)`)) (concl th))) THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL
        (ASSUME `module l (G':N group,e':L->N->N)`)];
      ALL_TAC] THEN
    X_GEN_TAC `x:N` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e':L->N->N) (ring_pow l w s) x IN group_carrier G'`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL; RING_POW]; ALL_TAC] THEN
    UNDISCH_TAC `(e':L->N->N) (ring_pow l w (SUC s)) x IN
                 IMAGE (i:M->N) a` THEN
    REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
      (ASSUME `module l (G':N group,e':L->N->N)`); RING_POW] THEN
    UNDISCH_TAC `(e':L->N->N) (ring_pow l w s) x IN group_carrier G'` THEN
    SPEC_TAC(`(e':L->N->N) (ring_pow l w s) x`,`y:N`) THEN
    X_GEN_TAC `y:N` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:M` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:M`; `y:N`] o check
      (fun th -> is_forall(concl th) &&
                 can (find_term ((=) `w:L`)) (concl th) &&
                 can (find_term ((=) `i:M->N`)) (concl th) &&
                 not(can (find_term ((=) `a:M->bool`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:M` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v1:M` THEN CONJ_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `a:M->bool`)) (concl th) &&
        can (find_term ((=) `ring_0(l:L ring)`)) (concl th))) THEN
      EXISTS_TAC `w:L` THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]] THEN
    UNDISCH_TAC `module_torsion l (G':N group,e':L->N->N) = {group_id G'}` THEN
    REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `group_mul G' y
      (group_inv G' ((i:M->N) v1))`) THEN
    SUBGOAL_THEN `(i:M->N) v1 IN group_carrier G'` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
     `group_mul (G':N group) y (group_inv G' x) = group_id G' <=> y = x`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `w:L` THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL
      (ASSUME `module l (G':N group,e':L->N->N)`); GROUP_INV] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_INV
      (ASSUME `module l (G':N group,e':L->N->N)`)] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP
      MODULE_HOMOMORPHISM_SMUL th)]) THEN
    UNDISCH_TAC `(v:M) = (e:L->M->M) w v1` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(e':L->N->N) w y`)) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; MATCH_MP MODULE_SMUL
      (ASSUME `module l (G':N group,e':L->N->N)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN group_carrier G' /\
          (e':L->N->N) c x IN IMAGE (i:M->N) a
          ==> x IN IMAGE i a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `w:L`; `c:L`] DVR_DIVIDES_UNIFORMIZER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:L`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_pow")) (concl th))) THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_pow l (w:L) s`)) THEN
    SUBGOAL_THEN `ring_mul l c d = ring_mul l d (c:L)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
      (ASSUME `module l (G':N group,e':L->N->N)`)] THEN
    UNDISCH_TAC `submodule l (G':N group,e':L->N->N) (IMAGE (i:M->N) a)` THEN
    REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN a /\ y IN a /\ (i:M->N) x = i y ==> x = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension l (subgroup_generated G' (IMAGE (i:M->N) a),e') =
    module_dimension l (subgroup_generated G a,(e:L->M->M))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `group_carrier(subgroup_generated (G:M group) a) = a`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `(subgroup_generated (G:M group)
      a,(e:L->M->M))`;
                   `(G':N group,(e':L->N->N))`; `i:M->N`]
      MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[module_monomorphism; group_monomorphism] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `(G:M group,(e:L->M->M))`;
                     `(G':N group,(e':L->N->N))`; `a:M->bool`; `i:M->N`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN SIMP_TAC[module_homomorphism];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND; group_image] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN EXISTS_TAC `i:M->N` THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G':N group`; `e':L->N->N`; `sb':N->bool`;
                 `IMAGE (i:M->N) a`; `b:N->bool`]
    SATURATED_SUBMODULE_EQ_OF_DIMENSION_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TORSION_IMAGE_OF_SATURATED_RANK_LE = prove
 (`!(l:L ring) (t:T ring) (ht:L->T) (G:M group) s (t':U ring) (ht':L->U)
    (G':N group) s' (i:M->N) (ev:T->L) (ev':U->L) w.
        DVR l /\ maximal_ideal l (ideal_generated l {w}) /\
        w IN ring_carrier l /\
        ring_homomorphism(l,t) ht /\ module t (G,s) /\
        (?b. FINITE b /\ module_basis l (G,\c. s (ht c)) b) /\
        ring_homomorphism(l,t') ht' /\ module t' (G',s') /\
        (?b. FINITE b /\ module_basis l (G',\c. s' (ht' c)) b) /\
        module_homomorphism l ((G,\c. s (ht c)),(G',\c. s' (ht' c))) i /\
        ring_homomorphism(t,l) ev /\ ring_homomorphism(t',l) ev' /\
        (!v x. v IN group_carrier G /\ x IN group_carrier G' /\
               i v = s' (ht' w) x
               ==> ?v1. v1 IN group_carrier G /\ v = s (ht w) v1) /\
        IMAGE i {x | x IN group_carrier G /\
                     !a. a IN ring_kernel(t,l) ev ==> s a x = group_id G}
        SUBSET {x | x IN group_carrier G' /\
                    !a. a IN ring_kernel(t',l) ev' ==> s' a x = group_id G'} /\
        module_dimension l
          (subgroup_generated G'
             {x | x IN group_carrier G' /\
                  !a. a IN ring_kernel(t',l) ev' ==> s' a x = group_id G'},
           \c. s' (ht' c)) <=
        module_dimension l
          (subgroup_generated G
             {x | x IN group_carrier G /\
                  !a. a IN ring_kernel(t,l) ev ==> s a x = group_id G},
           \c. s (ht c))
        ==> (!x y. x IN group_carrier G /\ y IN group_carrier G /\ i x = i y
                   ==> x = y) /\
            IMAGE i {x | x IN group_carrier G /\
                         !a. a IN ring_kernel(t,l) ev ==> s a x = group_id G} =
            {x | x IN group_carrier G' /\
                 !a. a IN ring_kernel(t',l) ev' ==> s' a x = group_id G'}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `sb:M->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `sb':N->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN
   `module l (G:M group,\c. (s:T->M->M) ((ht:L->T) c)) /\
    module l (G':N group,\c. (s':U->N->N) ((ht':L->U) c))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THENL
     [EXISTS_TAC `t:T ring`; EXISTS_TAC `t':U ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `\c. (s:T->M->M) ((ht:L->T) c)`;
                 `sb:M->bool`; `G':N group`; `\c. (s':U->N->N) ((ht':L->U) c)`;
                 `sb':N->bool`; `i:M->N`; `w:L`]
    MODULE_HOMOMORPHISM_SATURATED_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `\c. (s:T->M->M) ((ht:L->T) c)`;
                 `sb:M->bool`; `G':N group`; `\c. (s':U->N->N) ((ht':L->U) c)`;
                 `sb':N->bool`; `i:M->N`; `w:L`]
    MODULE_HOMOMORPHISM_SATURATED_IMAGE_EQ) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_kernel(t,l) (ev:T->L) SUBSET ring_carrier t /\
    ring_kernel(t',l) (ev':U->L) SUBSET ring_carrier t'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC((ISPECL
      [`l:L ring`; `t:T ring`; `ht:L->T`; `G:M group`; `s:T->M->M`]
      SUBMODULE_RESTRICT_SCALARS)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:L`; `x:M`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(s:T->M->M) ((ht:L->T) c) x IN
      {x | x IN group_carrier G /\
           !a. a IN ring_kernel(t,l) (ev:T->L) ==> s a x = group_id G}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    X_GEN_TAC `a:T` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `G:M group`; `\c. (s:T->M->M) ((ht:L->T) c)`;
                   `sb:M->bool`] MODULE_BASIS_TORSION_FREE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
    REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `(s:T->M->M) a x`) THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q) ==> q`) THEN
    SUBGOAL_THEN `(a:T) IN ring_carrier t` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    EXISTS_TAC `c:L` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(ht:L->T) c IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_SMUL_SYM
      (ASSUME `module t (G:M group,s:T->M->M)`)];
    MATCH_MP_TAC((ISPECL
      [`l:L ring`; `t':U ring`; `ht':L->U`; `G':N group`; `s':U->N->N`]
      SUBMODULE_RESTRICT_SCALARS)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN ASM_REWRITE_TAC[]]);;
