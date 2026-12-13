(* ========================================================================= *)
(* The two ways back: from torsion of J_0(N) to residual modularity of the   *)
(* level N.                                                                  *)
(*                                                                           *)
(* Setting as in FLT/mg_ribet_jzero.ml. MG_RB_BACK, for every field          *)
(* k: a class y other than 0 of J_0(N) of order p                            *)
(* that T_l - a_l kills at the good primes l outside N p makes the model     *)
(* residually modular of the level N. The proof: the images in the Hecke     *)
(* algebra of the cusp forms away from the bad primes of the elements of     *)
(* hecke_alg that kill y form a proper ideal (an element with image 1 would  *)
(* kill y minus itself, since an element with image 0 kills the classes of   *)
(* p-power order: JZERO_HECKE_PROJ_ZERO_KILLS_PRIME_POWER_TORSION of         *)
(* FLT/mg_jzero_bound.ml); a maximal ideal over it gives the modularity      *)
(* by EC_RESIDUALLY_MODULAR_OF_LEVEL_IFF_EXISTS_HECKE_MAXIMAL_IDEAL          *)
(* (FLT/ecresmodhecke.ml).                                                   *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs lines;  *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_rb_back_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_rb_real.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_bound.ml";;

let mg_rb_back_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A simplification step with the laws of the ring homomorphism labelled     *)
(* "ph" and of the module labelled "mod" among the assumptions.              *)
(* ------------------------------------------------------------------------- *)

let mg_rb_hom_simp_tac ths =
  USE_THEN "ph" (fun ph -> USE_THEN "mod" (fun md ->
    ASM_SIMP_TAC(ths @
     [MATCH_MP RING_HOMOMORPHISM_0 ph; MATCH_MP RING_HOMOMORPHISM_1 ph;
      MATCH_MP RING_HOMOMORPHISM_NEG ph; MATCH_MP RING_HOMOMORPHISM_ADD ph;
      MATCH_MP RING_HOMOMORPHISM_MUL ph; MATCH_MP RING_HOMOMORPHISM_SUB ph;
      MATCH_MP MODULE_0_SMUL md; MATCH_MP MODULE_1_SMUL md;
      MATCH_MP MODULE_NEG_SMUL md; MATCH_MP MODULE_ADD_SMUL md;
      MATCH_MP MODULE_MUL_SMUL md; MATCH_MP MODULE_SUB_SMUL md;
      MATCH_MP MODULE_SMUL_ID md; MATCH_MP MODULE_OF_NUM_SMUL md;
      RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL; RING_SUB;
      group_div; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID])));;

(* ------------------------------------------------------------------------- *)
(* A class y other than 0 of order p that X_l - c l kills at the primes l    *)
(* outside N and a set sp gives a maximal ideal of the Hecke algebra of the  *)
(* cusp forms away from sp that holds p and the T_l - c l.                   *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_EIGENVECTOR_HECKE_MAXIMAL_IDEAL = prove
 (`!(k:A ring) (h:real->A) N p sp (c:num->int) y.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        hecke_operators_commute_bar k h N /\
        y IN group_carrier (jzero k h N) /\
        ~(y = group_id (jzero k h N)) /\
        group_pow (jzero k h N) y p = group_id (jzero k h N) /\
        (!l. prime l /\ ~(l divides N) /\ ~(l IN sp)
             ==> hecke_module_bar k h N
                  (ring_sub hecke_alg (hecke_gen l)
                     (ring_of_int hecke_alg (c l))) y =
                 group_id (jzero k h N))
        ==> ?mS. maximal_ideal (gamma0_hecke_algebra N sp) mS /\
                 ring_of_num (gamma0_hecke_algebra N sp) p IN mS /\
                 !l. prime l /\ ~(l divides N) /\ ~(l IN sp)
                     ==> ring_sub (gamma0_hecke_algebra N sp)
                           (heckerest N (hecke l 2))
                           (ring_of_int (gamma0_hecke_algebra N sp) (c l))
                         IN mS`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mod") THEN
  LABEL_TAC "ph" (SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
  ABBREV_TAC `jz = jzero (k:A ring) h N` THEN
  ABBREV_TAC `hm = hecke_module_bar (k:A ring) h N` THEN
  ABBREV_TAC
   `m0 = {s | s IN ring_carrier (gamma0_hecke_algebra N sp) /\
              ?t. t IN ring_carrier hecke_alg /\
                  gamma0_hecke_proj N t = s /\
                  (hm:((num->num)->int)->mg_jzero_class->mg_jzero_class)
                    t y = group_id jz}` THEN
  SUBGOAL_THEN
   `!s. s IN (m0:((complex->complex)->complex->complex)->bool) <=>
        s IN ring_carrier (gamma0_hecke_algebra N sp) /\
        ?t. t IN ring_carrier hecke_alg /\ gamma0_hecke_proj N t = s /\
            (hm:((num->num)->int)->mg_jzero_class->mg_jzero_class) t y =
            group_id jz`
  (LABEL_TAC "mem") THENL
   [EXPAND_TAC "m0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg /\
        gamma0_hecke_proj N t IN ring_carrier (gamma0_hecke_algebra N sp) /\
        (hm:((num->num)->int)->mg_jzero_class->mg_jzero_class) t y =
        group_id jz
        ==> gamma0_hecke_proj N t IN
            (m0:((complex->complex)->complex->complex)->bool)`
  (LABEL_TAC "in") THENL
   [USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (gamma0_hecke_algebra N sp)
        ==> ?t. t IN ring_carrier hecke_alg /\ gamma0_hecke_proj N t = x`
  (LABEL_TAC "sur") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_PROJ_SURJECTIVE THEN
    MP_TAC(SPECL [`N:num`; `sp:num->bool`; `{}:num->bool`]
      GAMMA0_HECKE_ALGEBRA_CARRIER_MONO) THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (gamma0_hecke_algebra N sp) = ring_0 (gamma0_hecke_algebra N {}) /\
    ring_1 (gamma0_hecke_algebra N sp) = ring_1 (gamma0_hecke_algebra N {}) /\
    ring_neg (gamma0_hecke_algebra N sp) =
    ring_neg (gamma0_hecke_algebra N {}) /\
    ring_add (gamma0_hecke_algebra N sp) =
    ring_add (gamma0_hecke_algebra N {}) /\
    ring_mul (gamma0_hecke_algebra N sp) =
    ring_mul (gamma0_hecke_algebra N {})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `proper_ideal (gamma0_hecke_algebra N sp)
     (m0:((complex->complex)->complex->complex)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PROPER_IDEAL; ring_ideal; SUBSET] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[RING_0];
      EXISTS_TAC `ring_0 hecke_alg` THEN mg_rb_hom_simp_tac[];
      X_GEN_TAC `x:(complex->complex)->complex->complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_neg hecke_alg t` THEN mg_rb_hom_simp_tac[];
      MAP_EVERY X_GEN_TAC
       [`x:(complex->complex)->complex->complex`;
        `x':(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `t':(num->num)->int` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_add hecke_alg t t'` THEN mg_rb_hom_simp_tac[];
      MAP_EVERY X_GEN_TAC
       [`x:(complex->complex)->complex->complex`;
        `x':(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `t':(num->num)->int` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "sur" (MP_TAC o
        SPEC `x:(complex->complex)->complex->complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul hecke_alg t t'` THEN mg_rb_hom_simp_tac[];
      DISCH_THEN(X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `h:real->A`; `N:num`; `p:num`;
        `ring_sub hecke_alg (ring_1 hecke_alg) t`]
        JZERO_HECKE_PROJ_ZERO_KILLS_PRIME_POWER_TORSION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
        mg_rb_hom_simp_tac[RING_SUB_REFL];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`1`; `y:mg_jzero_class`]) THEN
      ASM_REWRITE_TAC[EXP_1] THEN mg_rb_hom_simp_tac[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `mS:((complex->complex)->complex->complex)->bool` THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM(SPECL [`N:num`; `sp:num->bool`]
      GAMMA0_HECKE_PROJ_OF_NUM)] THEN
    USE_THEN "in" MATCH_MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM;
                SPECL [`N:num`; `sp:num->bool`] GAMMA0_HECKE_PROJ_OF_NUM] THEN
    mg_rb_hom_simp_tac[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`; `(c:num->int) l`]
    GAMMA0_HECKE_PROJ_GEN_SUB_OF_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "in" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_INT] THEN
    ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SPECL [`N:num`; `sp:num->bool`]
      GAMMA0_HECKE_PROJ_GEN_SUB_OF_INT] THEN
    MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_INT] THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE WAY BACK. A nonzero element y of J_0(N) with p y = 0 that is killed   *)
(* by T_l - a_l at the good primes l outside N p makes the curve RM(N) (the  *)
(* hypotheses hecke_inputs_along k h N l and hecke_operators_commute_bar k h *)
(* N are kept).                                                              *)
(* RM(N) stands for ec_residually_modular_of_level (a1,a2,a3,a4,a6) p N.     *)
(* ------------------------------------------------------------------------- *)

let MG_RB_BACK = prove
 (`!(k:A ring) (h:real->A) (a1:int) (a2:int) (a3:int) (a4:int) (a6:int)
    (p:num) (N:num) y.
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       prime p /\ ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
       ~(N = 0) /\
       (!l. prime l ==> hecke_inputs_along k h N l) /\
       hecke_operators_commute_bar k h N /\
       y IN group_carrier (jzero k h N) /\
       ~(y = group_id (jzero k h N)) /\
       group_pow (jzero k h N) y p = group_id (jzero k h N) /\
       (!l. prime l /\ ec_good_prime_for (a1,a2,a3,a4,a6) l /\
            ~(l divides N) /\ ~(l = p)
            ==> hecke_module_bar k h N
                 (ring_sub hecke_alg (hecke_gen l)
                   (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l))) y =
                group_id (jzero k h N))
       ==> ec_residually_modular_of_level (a1,a2,a3,a4,a6) p N`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_RESIDUALLY_MODULAR_OF_LEVEL_IFF_EXISTS_HECKE_MAXIMAL_IDEAL]
  THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `N:num`; `p:num`;
    `{l | ~ec_good_prime_for (a1,a2,a3,a4,a6) l \/ l = p \/ l divides N}`;
    `ec_ap (a1,a2,a3,a4,a6)`; `y:mg_jzero_class`]
    JZERO_TORSION_EIGENVECTOR_HECKE_MAXIMAL_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

the_interface := mg_rb_back_saved_interface;;
type_invention_error := mg_rb_back_saved_tie;;
