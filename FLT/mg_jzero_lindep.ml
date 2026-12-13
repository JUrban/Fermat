(* ========================================================================= *)
(* Independence of Hecke operators on the rational Tate module of J_0(N):    *)
(* elements t i of hecke_alg whose actions on J_0(N) are independent over    *)
(* the integers act on the rational Tate module at p independently over the  *)
(* p-adic numbers                                                            *)
(* (LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_LINEAR_INDEPENDENT).            *)
(*                                                                           *)
(* The statement comes down from J_1(N), where it is                         *)
(* LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_ONE of FLT/mg_lat_lindep.ml,        *)
(* along the conorm c and the norm n between J_0(N) and J_1(N) (CJ1_DESCENT  *)
(* of FLT/mg_jzero_descent_geo.ml): with P the homomorphism of               *)
(* hecke_alg into hecke_alg_one and s the sum of the diamond generators over *)
(* the set ds of the descent, the family P (t i) * s is independent over the *)
(* integers on J_1(N), because P t * s kills J_1(N) only if t kills J_0(N)   *)
(* (JZERO_HECKE_MODULE_KILL_OF_DESCENT: c o n is the action of s and n o c   *)
(* is a power map of the divisible group J_0(N)); and a relation of the t i  *)
(* on the rational Tate module of J_0(N), taken at n y and carried up by c,  *)
(* is a relation of the P (t i) * s at y.                                    *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_lindep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_ranktwo.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_lindep.ml";;

let mg_jzero_lindep_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("mgjd_cl",
  `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;

(* ------------------------------------------------------------------------- *)
(* For homomorphisms cn : J_0(N) -> J_1(N) and nm : J_1(N) -> J_0(N) with    *)
(* nm o cn a power map, cn o nm the sum of the diamond operators over ds and *)
(* cn carrying the Hecke operators: t kills J_0(N) as soon as its image      *)
(* times the sum of the diamond generators over ds kills J_1(N).             *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_MODULE_KILL_OF_DESCENT = prove
 (`!(k:B ring) (h:real->B) N (cn:mgjd_cl->mgjd_cl) (nm:mgjd_cl->mgjd_cl)
     e ds t.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
     group_homomorphism (jzero k h N,jone k h N) cn /\
     group_homomorphism (jone k h N,jzero k h N) nm /\
     ~(e = 0) /\
     (!x. x IN group_carrier(jzero k h N)
          ==> nm (cn x) = group_pow (jzero k h N) x e) /\
     FINITE ds /\
     (!y. y IN group_carrier(jone k h N)
          ==> cn (nm y) =
              group_sum (jone k h N) ds (\d. diamond_one_bar k h N d y)) /\
     (!l x. prime l /\ x IN group_carrier(jzero k h N)
            ==> cn (hecke_operator_along k h N l x) =
                hecke_operator_one_along k h N l (cn x)) /\
     t IN ring_carrier hecke_alg /\
     (!y. y IN group_carrier(jone k h N)
          ==> hecke_module_one_bar k h N
                (ring_mul hecke_alg_one
                   (poly_extend (integer_ring,hecke_alg_one)
                      (ring_of_int hecke_alg_one) hecke_gen_one t)
                   (ring_sum hecke_alg_one ds diamond_gen)) y =
              group_id(jone k h N))
     ==> !x. x IN group_carrier(jzero k h N)
             ==> hecke_module_bar k h N t x = group_id(jzero k h N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) h N`
  (LABEL_TAC "c0") THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m0") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  USE_THEN "m0" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "m1" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier (jone (k:B ring) h N)
         ==> (nm:mgjd_cl->mgjd_cl) y IN group_carrier (jzero k h N)) /\
    (!x. x IN group_carrier (jzero (k:B ring) h N)
         ==> (cn:mgjd_cl->mgjd_cl) x IN group_carrier (jone k h N)) /\
    nm (group_id (jone (k:B ring) h N)) = group_id (jzero k h N) /\
    cn (group_id (jzero (k:B ring) h N)) = group_id (jone k h N)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (jone (k:B ring) h N,jzero k h N)
                         (nm:mgjd_cl->mgjd_cl)` THEN
    UNDISCH_TAC
     `group_homomorphism (jzero (k:B ring) h N,jone k h N)
                         (cn:mgjd_cl->mgjd_cl)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `cn:mgjd_cl->mgjd_cl`]
    JZERO_JONE_INTERTWINE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  MP_TAC POLY_EXTEND_HECKE_GEN_ONE THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lh") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `P = poly_extend (integer_ring,hecke_alg_one)
          (ring_of_int hecke_alg_one) hecke_gen_one (t:(num->num)->int)` THEN
  ABBREV_TAC `sD = ring_sum hecke_alg_one ds diamond_gen` THEN
  SUBGOAL_THEN
   `(P:((num+num)->num)->int) IN ring_carrier hecke_alg_one /\
    (sD:((num+num)->num)->int) IN ring_carrier hecke_alg_one`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      USE_THEN "lh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      EXPAND_TAC "sD" THEN REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier (jone (k:B ring) h N)
        ==> hecke_module_one_bar k h N sD z = (cn:mgjd_cl->mgjd_cl) (nm z)`
  (LABEL_TAC "cs") THENL
   [MP_TAC(ISPECL
     [`hecke_alg_one`; `jone (k:B ring) h N`;
      `hecke_module_one_bar (k:B ring) h N`; `ds:num->bool`; `diamond_gen`]
     MODULE_RING_SUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
      JONE_HECKE_MODULE_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[el 4 (CONJUNCTS th)]);
    ALL_TAC] THEN
  X_GEN_TAC `x:mgjd_cl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `e * e`; `x:mgjd_cl`]
    JZERO_DIVISIBLE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:mgjd_cl`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `jzero (k:B ring) h N`; `hecke_module_bar (k:B ring) h N`;
    `t:(num->num)->int`] GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  SUBGOAL_THEN
   `hecke_module_bar (k:B ring) h N t (x1:mgjd_cl) IN
    group_carrier (jzero k h N)`
  ASSUME_TAC THENL
   [USE_THEN "m0" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ev" (MP_TAC o SPECL [`t:(num->num)->int`; `x1:mgjd_cl`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = hecke_module_bar (k:B ring) h N t (x1:mgjd_cl)` THEN
  DISCH_THEN(LABEL_TAC "cw") THEN ASM_SIMP_TAC[GROUP_POW_MUL] THEN
  SUBGOAL_THEN
   `(cn:mgjd_cl->mgjd_cl) (group_pow (jzero (k:B ring) h N) w e) =
    group_id (jone k h N)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_pow (jzero (k:B ring) h N) w e = (nm:mgjd_cl->mgjd_cl) (cn w)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "cs" (fun th ->
      MP_TAC(SPEC `(cn:mgjd_cl->mgjd_cl) w` th)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "cw" SUBST1_TAC THEN
    SUBGOAL_THEN
     `hecke_module_one_bar (k:B ring) h N sD
        (hecke_module_one_bar k h N P ((cn:mgjd_cl->mgjd_cl) x1)) =
      hecke_module_one_bar k h N (ring_mul hecke_alg_one P sD) (cn x1)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_mul hecke_alg_one P sD = ring_mul hecke_alg_one sD P`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "m1" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (jzero (k:B ring) h N) w e IN group_carrier (jzero k h N)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  UNDISCH_TAC
   `!x. x IN group_carrier (jzero (k:B ring) h N)
        ==> (nm:mgjd_cl->mgjd_cl) (cn x) = group_pow (jzero k h N) x e` THEN
  DISCH_THEN(MP_TAC o SPEC `group_pow (jzero (k:B ring) h N) w e`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The independence, for every such pair of homomorphisms.                   *)
(* ------------------------------------------------------------------------- *)

let LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_DESCENT = prove
 (`!(k:B ring) (h:real->B) N p n t (cn:mgjd_cl->mgjd_cl)
     (nm:mgjd_cl->mgjd_cl) e ds.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     group_homomorphism (jzero k h N,jone k h N) cn /\
     group_homomorphism (jone k h N,jzero k h N) nm /\
     ~(e = 0) /\
     (!x. x IN group_carrier(jzero k h N)
          ==> nm (cn x) = group_pow (jzero k h N) x e) /\
     FINITE ds /\
     (!y. y IN group_carrier(jone k h N)
          ==> cn (nm y) =
              group_sum (jone k h N) ds (\d. diamond_one_bar k h N d y)) /\
     (!l x. prime l /\ x IN group_carrier(jzero k h N)
            ==> cn (hecke_operator_along k h N l x) =
                hecke_operator_one_along k h N l (cn x)) /\
     (!i. i < n ==> t i IN ring_carrier hecke_alg) /\
     (!a. (!x. x IN group_carrier (jzero k h N)
               ==> hecke_module_bar k h N
                     (ring_sum hecke_alg {i | i < n}
                        (\i. ring_mul hecke_alg
                               (ring_of_int hecke_alg (a i)) (t i))) x =
                   group_id (jzero k h N))
          ==> (!i. i < n ==> a i = &0))
     ==> !c. (!i. i < n ==> c i IN ring_carrier (padic_number_field p)) /\
             (!y. y IN group_carrier
                        (FST (rational_tate_module (jzero k h N) p))
                  ==> group_sum (FST (rational_tate_module (jzero k h N) p))
                        {i | i < n}
                        (\i. SND (rational_tate_module (jzero k h N) p) (c i)
                               (rational_hecke_rep (hecke_module_bar k h N)
                                  (t i) y)) =
                      group_id (FST (rational_tate_module (jzero k h N) p)))
             ==> (!i. i < n ==> c i = ring_0 (padic_number_field p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) h N`
  (LABEL_TAC "c0") THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m0") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  USE_THEN "m0" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "m1" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier (jone (k:B ring) h N)
         ==> (nm:mgjd_cl->mgjd_cl) y IN group_carrier (jzero k h N)) /\
    (!x. x IN group_carrier (jzero (k:B ring) h N)
         ==> (cn:mgjd_cl->mgjd_cl) x IN group_carrier (jone k h N)) /\
    nm (group_id (jone (k:B ring) h N)) = group_id (jzero k h N) /\
    cn (group_id (jzero (k:B ring) h N)) = group_id (jone k h N)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (jone (k:B ring) h N,jzero k h N)
                         (nm:mgjd_cl->mgjd_cl)` THEN
    UNDISCH_TAC
     `group_homomorphism (jzero (k:B ring) h N,jone k h N)
                         (cn:mgjd_cl->mgjd_cl)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `cn:mgjd_cl->mgjd_cl`]
    JZERO_JONE_INTERTWINE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  MP_TAC POLY_EXTEND_HECKE_GEN_ONE THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lh") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `ph = poly_extend (integer_ring,hecke_alg_one)
           (ring_of_int hecke_alg_one) hecke_gen_one` THEN
  ABBREV_TAC `sD = ring_sum hecke_alg_one ds diamond_gen` THEN
  SUBGOAL_THEN
   `(!u. u IN ring_carrier hecke_alg
         ==> (ph:((num->num)->int)->((num+num)->num)->int) u IN
             ring_carrier hecke_alg_one) /\
    (sD:((num+num)->num)->int) IN ring_carrier hecke_alg_one`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "lh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      EXPAND_TAC "sD" THEN REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier (jone (k:B ring) h N)
        ==> hecke_module_one_bar k h N sD z = (cn:mgjd_cl->mgjd_cl) (nm z)`
  (LABEL_TAC "cs") THENL
   [MP_TAC(ISPECL
     [`hecke_alg_one`; `jone (k:B ring) h N`;
      `hecke_module_one_bar (k:B ring) h N`; `ds:num->bool`; `diamond_gen`]
     MODULE_RING_SUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
      JONE_HECKE_MODULE_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[el 4 (CONJUNCTS th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `n:num`;
    `\i:num. ring_mul hecke_alg_one
               ((ph:((num->num)->int)->((num+num)->num)->int) (t i)) sD`]
   LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_ONE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HECKE_DIAMOND_INPUTS_ALL; HECKE_DIAMOND_COMMUTE_BAR;
                 RING_MUL] THEN
    X_GEN_TAC `a:num->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `a:num->int`) THEN
    MATCH_MP_TAC JZERO_HECKE_MODULE_KILL_OF_DESCENT THEN
    MAP_EVERY EXISTS_TAC
     [`cn:mgjd_cl->mgjd_cl`; `nm:mgjd_cl->mgjd_cl`; `e:num`;
      `ds:num->bool`] THEN
    ASM_REWRITE_TAC[RING_SUM] THEN
    SUBGOAL_THEN
     `ring_mul hecke_alg_one
        ((ph:((num->num)->int)->((num+num)->num)->int)
           (ring_sum hecke_alg {i | i < n}
              (\i. ring_mul hecke_alg (ring_of_int hecke_alg (a i)) (t i))))
        sD =
      ring_sum hecke_alg_one {i | i < n}
        (\i. ring_mul hecke_alg_one (ring_of_int hecke_alg_one (a i))
                (ring_mul hecke_alg_one (ph (t i)) sD))`
    SUBST1_TAC THENL
     [USE_THEN "lh" (fun th ->
        MP_TAC(ISPECL
         [`\i:num. ring_mul hecke_alg (ring_of_int hecke_alg ((a:num->int) i))
                            (t i)`;
          `{i:num | i < n}`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`hecke_alg_one`;
        `(ph:((num->num)->int)->((num+num)->num)->int) o
         (\i:num. ring_mul hecke_alg (ring_of_int hecke_alg ((a:num->int) i))
                           (t i))`;
        `sD:((num+num)->num)->int`; `{i:num | i < n}`] RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_THM; RING_MUL;
                   RING_OF_INT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "lh" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                     RING_OF_INT]) THEN
      MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_SIMP_TAC[RING_OF_INT];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")) THEN
    MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:num->mgjd_cl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`jzero (k:B ring) h N`; `p:num`]
    MODULE_RATIONAL_TATE_MODULE) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h N`; `p:num`]
    MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  DISCH_THEN(LABEL_TAC "v1") THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  DISCH_THEN(LABEL_TAC "v0") THEN
  USE_THEN "v0" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "v1" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) h N`; `jone (k:B ring) h N`; `p:num`;
    `cn:mgjd_cl->mgjd_cl`] RATIONAL_TATE_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o BINOP_CONV)
   [GSYM PAIR] THEN
  REWRITE_TAC[module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cg") (LABEL_TAC "cl")) THEN
  SUBGOAL_THEN
   `(\j. (nm:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) j)) IN
    group_carrier (FST (rational_tate_module (jzero (k:B ring) h N) p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`jone (k:B ring) h N`; `jzero (k:B ring) h N`; `p:num`;
      `nm:mgjd_cl->mgjd_cl`; `y:num->mgjd_cl`]
     RATIONAL_TATE_MODULE_MAP_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> rational_hecke_rep (hecke_module_bar (k:B ring) h N) (t i)
              (\j. (nm:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) j)) IN
            group_carrier (FST (rational_tate_module (jzero k h N) p))`
  (LABEL_TAC "xin") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[rational_hecke_rep] THEN
    MP_TAC(ISPECL
     [`jzero (k:B ring) h N`; `jzero (k:B ring) h N`; `p:num`;
      `hecke_module_bar (k:B ring) h N (t (i:num))`;
      `\j. (nm:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) j)`]
     RATIONAL_TATE_MODULE_MAP_IN_CARRIER) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `hecke_alg` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(\(x:num->mgjd_cl) (j:num). (cn:mgjd_cl->mgjd_cl) (x j))
    (group_sum (FST (rational_tate_module (jzero (k:B ring) h N) p))
       {i | i < n}
       (\i. SND (rational_tate_module (jzero k h N) p) (c i)
              (rational_hecke_rep (hecke_module_bar k h N) (t i)
                 (\j. (nm:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) j)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`FST (rational_tate_module (jzero (k:B ring) h N) p)`;
      `FST (rational_tate_module (jone (k:B ring) h N) p)`;
      `\(x:num->mgjd_cl) (j:num). (cn:mgjd_cl->mgjd_cl) (x j)`;
      `{i:num | i < n}`;
      `\i:num. SND (rational_tate_module (jzero (k:B ring) h N) p) (c i)
                 (rational_hecke_rep (hecke_module_bar k h N) (t i)
                    (\j. (nm:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) j)))`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "v0" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "cl" (fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
    REWRITE_TAC[rational_hecke_rep_one; rational_hecke_rep] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(y:num->mgjd_cl) j IN group_carrier (jone (k:B ring) h N)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `y IN group_carrier
              (FST (rational_tate_module (jone (k:B ring) h N) p))` THEN
      ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE];
      ALL_TAC] THEN
    USE_THEN "m1" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]);
    REMOVE_THEN "rel" (MP_TAC o SPEC
      `\j. (nm:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) j)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "cg" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* With the conorm and the norm between J_0(N) and J_1(N).                   *)
(* ------------------------------------------------------------------------- *)

let LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_LINEAR_INDEPENDENT = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num) (n:num) (t:num->(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    (!q. prime q ==> hecke_inputs_along k h N q) /\
    hecke_operators_commute_bar k h N /\
    (!i. i < n ==> t i IN ring_carrier hecke_alg) /\
    (!a. (!x. x IN group_carrier(jzero k h N)
              ==> hecke_module_bar k h N
                    (ring_sum hecke_alg {i | i < n}
                       (\i. ring_mul hecke_alg
                              (ring_of_int hecke_alg (a i)) (t i))) x =
                  group_id(jzero k h N))
         ==> !i. i < n ==> a i = &0)
    ==> !c. (!i. i < n ==> c i IN ring_carrier(padic_number_field p)) /\
            (!y. y IN group_carrier
                       (FST(rational_tate_module (jzero k h N) p))
                 ==> group_sum (FST(rational_tate_module (jzero k h N) p))
                       {i | i < n}
                       (\i. SND(rational_tate_module (jzero k h N) p) (c i)
                              (rational_hecke_rep
                                 (hecke_module_bar k h N) (t i) y)) =
                     group_id(FST(rational_tate_module (jzero k h N) p)))
            ==> !i. i < n ==> c i = ring_0(padic_number_field p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`] CJ1_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cn:mgjd_cl->mgjd_cl`
   (X_CHOOSE_THEN `nm:mgjd_cl->mgjd_cl`
     (X_CHOOSE_THEN `e:num`
       (X_CHOOSE_THEN `ds:num->bool` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_DESCENT THEN
  MAP_EVERY EXISTS_TAC
   [`cn:mgjd_cl->mgjd_cl`; `nm:mgjd_cl->mgjd_cl`; `e:num`; `ds:num->bool`] THEN
  ASM_REWRITE_TAC[]);;

remove_type_abbrev "mgjd_cl";;

the_interface := mg_jzero_lindep_saved_interface;;
type_invention_error := mg_jzero_lindep_saved_tie;;
