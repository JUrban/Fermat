(* ========================================================================= *)
(* Level lowering: the way back at a good prime q, for every field k (the    *)
(* setting of FLT/mg_ribet_jzero.ml): torsion of lower                       *)
(* level in J_0(N), away from a set of primes of N q, at a maximal ideal m   *)
(* of the Hecke algebra over p that holds the T_l - a_l(E) at the good       *)
(* primes l outside N q p, makes the curve E residually modular of the       *)
(* level N. The class y of that torsion gives a maximal ideal of the Hecke   *)
(* algebra of the cusp forms away from the primes that are bad, p or q       *)
(* (JZERO_TORSION_EIGENVECTOR_HECKE_MAXIMAL_IDEAL), so a maximal ideal m1 of *)
(* the Hecke algebra of all primes with a class x0 <> 0 that m1 kills (the   *)
(* opening of the proof of JZERO_TORSION_EMBEDDING_OF_HECKE_MAXIMAL_IDEAL,   *)
(* repeated here); on the m1-torsion T_q acts as a_q(E)                      *)
(* (HECKE_TORSION_EIGENVALUE_AT_GOOD_PRIME, FLT/mg_rb_cayley.ml), and        *)
(* the way back MG_RB_BACK applies to x0. The oddness of p, the              *)
(* irreducibility of the p-torsion of E and its being unramified at q are    *)
(* not used. Two theorems, no definitions. The numeral priorities are pinned *)
(* after the needs lines; the interface is restored at the end.              *)
(* ========================================================================= *)

let mg_rb_backgood_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_rb_back.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_rb_cayley.ml";;
type_invention_error := false;;
needs "FLT/mg_j0_frobquad.ml";;

let mg_rb_backgood_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A maximal ideal of the Hecke algebra of the cusp forms away from sp that  *)
(* holds p and the T_l - a_l gives a class y <> 0 of order p killed by the   *)
(* X_l - a_l (l outside M and sp) and by X_q - a_q at every good prime q     *)
(* other than p outside M.                                                   *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_EIGENVECTOR_AT_GOOD_PRIME = prove
 (`!(k:A ring) (h:real->A) a1 a2 a3 a4 a6 p q M sp s mS.
        qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
        prime p /\ ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
        ~(M = 0) /\ hecke_operators_commute_bar k h M /\ FINITE s /\
        (!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (a1,a2,a3,a4,a6) l
             ==> ~(l divides M) /\ ~(l IN sp)) /\
        maximal_ideal (gamma0_hecke_algebra M sp) mS /\
        ring_of_num (gamma0_hecke_algebra M sp) p IN mS /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
             ==> ring_sub (gamma0_hecke_algebra M sp) (heckerest M (hecke l 2))
                   (ring_of_int (gamma0_hecke_algebra M sp)
                      (ec_ap (a1,a2,a3,a4,a6) l)) IN mS) /\
        prime q /\ ~(q = p) /\ ~(q divides M) /\
        ec_good_prime_for (a1,a2,a3,a4,a6) q
        ==> ?y. y IN group_carrier (jzero k h M) /\
                ~(y = group_id (jzero k h M)) /\
                group_pow (jzero k h M) y p = group_id (jzero k h M) /\
                (!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
                     ==> hecke_module_bar k h M
                           (ring_sub hecke_alg (hecke_gen l)
                              (ring_of_int hecke_alg
                                 (ec_ap (a1,a2,a3,a4,a6) l))) y =
                         group_id (jzero k h M)) /\
                hecke_module_bar k h M
                  (ring_sub hecke_alg (hecke_gen q)
                     (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) q))) y =
                group_id (jzero k h M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  (* The maximal ideal m of hecke_alg over mS. *)
  MP_TAC(SPECL
   [`M:num`; `sp:num->bool`;
    `mS:((complex->complex)->complex->complex)->bool`]
    GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `mA:((complex->complex)->complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ms"))) THEN
  ABBREV_TAC
   `m = {t | t IN ring_carrier hecke_alg /\
             gamma0_hecke_proj M t IN
             (mA:((complex->complex)->complex->complex)->bool)}` THEN
  SUBGOAL_THEN `maximal_ideal hecke_alg (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC HECKE_ALG_MAXIMAL_IDEAL_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num hecke_alg p IN (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[SPECL [`M:num`; `sp:num->bool`] GAMMA0_HECKE_PROJ_OF_NUM] THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
        ==> ring_sub hecke_alg (hecke_gen l)
              (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l)) IN
            (m:((num->num)->int)->bool)`
  (LABEL_TAC "cong") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_INT] THEN
      ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SPECL [`M:num`; `sp:num->bool`]
      GAMMA0_HECKE_PROJ_GEN_SUB_OF_INT] THEN
    SUBGOAL_THEN
     `ring_sub (gamma0_hecke_algebra M sp) (heckerest M (hecke l 2))
        (ring_of_int (gamma0_hecke_algebra M sp)
           (ec_ap (a1,a2,a3,a4,a6) l)) IN
      ring_carrier (gamma0_hecke_algebra M sp)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_INT] THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* The support: a class x0 other than 0 that m kills. *)
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `M:num`; `p:num`;
    `mA:((complex->complex)->complex->complex)->bool`]
    JZERO_HECKE_TORSION_NONTRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `{}:num->bool`; `p:num`]
      GAMMA0_HECKE_PROJ_OF_NUM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ring_of_num hecke_alg p IN (m:((num->num)->int)->bool)` THEN
    EXPAND_TAC "m" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x0:mg_jzero_class) IN
    hecke_torsion (jzero (k:A ring) h M,hecke_module_bar k h M) m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The antecedents of HECKE_TORSION_EIGENVALUE_AT_GOOD_PRIME. *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    JZERO_GALOIS_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `p:num`]
    FROBENIUS_QUADRATIC_JZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `p:num`;
                 `m:((num->num)->int)->bool`]
    JZERO_HECKE_TORSION_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (a1,a2,a3,a4,a6) l
        ==> ring_sub hecke_alg (hecke_gen l)
              (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l)) IN
            (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (a1,a2,a3,a4,a6) l
          ==> ~(l divides M) /\ ~(l IN sp)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The class x0: of order p, killed by m and by X_q - a_q. *)
  SUBGOAL_THEN
   `!t. t IN m
        ==> hecke_module_bar (k:A ring) h M t x0 = group_id (jzero k h M)`
  (LABEL_TAC "kill") THENL
   [UNDISCH_TAC
     `(x0:mg_jzero_class) IN
      hecke_torsion (jzero (k:A ring) h M,hecke_module_bar k h M) m` THEN
    REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `x0:mg_jzero_class` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`p:num`; `x0:mg_jzero_class`] o
      MATCH_MP MODULE_OF_NUM_SMUL o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_module]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "kill" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN USE_THEN "kill" MATCH_MP_TAC THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `jzero (k:A ring) h M`; `hecke_module_bar (k:A ring) h M`;
      `mg_jzero_act (k:A ring)`; `M:num`; `p:num`; `a1:int`; `a2:int`;
      `a3:int`; `a4:int`; `a6:int`; `m:((num->num)->int)->bool`;
      `s:num->bool`; `q:num`; `x0:mg_jzero_class`]
      HECKE_TORSION_EIGENVALUE_AT_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE WAY BACK AT A GOOD PRIME q. For a prime q other than p at which the   *)
(* model is good (and the p-torsion unramified), N prime to q, a maximal     *)
(* ideal m over p that holds T_l - a_l at the good primes l outside N q p,   *)
(* and a set Sp of primes of N q: m-torsion of lower level in J_0(N) away    *)
(* from Sp (has_lower_level_torsion, FLT/toricdichotomy.ml) makes the        *)
(* curve RM(N).                                                              *)
(* RM(N) stands for ec_residually_modular_of_level (a1,a2,a3,a4,a6) p N. The *)
(* proof: the class of the lower level torsion is killed by p and by the X_l *)
(* - a_l at the good primes l outside N q p (these primes are not in Sp); sp *)
(* is the set of the primes that are bad, p or q.                            *)
(* ------------------------------------------------------------------------- *)

let MG_RB_BACK_GOOD = prove
 (`!(k:A ring) (h:real->A) (a1:int) (a2:int) (a3:int) (a4:int) (a6:int)
    (p:num) (q:num) (N:num) m (Sp:num->bool).
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       prime p /\ ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
       ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
       prime q /\ ~(q = p) /\
       ec_galois_unramified_at (subfield_generated k {},k) I
         (k,ring_of_int k a1,ring_of_int k a2,ring_of_int k a3,
          ring_of_int k a4,ring_of_int k a6) p q /\
       ec_good_prime_for (a1,a2,a3,a4,a6) q /\
       ~(N = 0) /\ ~(q divides N) /\
       (!l. prime l ==> hecke_inputs_along k h N l) /\
       hecke_operators_commute_bar k h N /\
       maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
       (!l. prime l /\ ec_good_prime_for (a1,a2,a3,a4,a6) l /\
            ~(l divides N * q) /\ ~(l = p)
            ==> ring_sub hecke_alg (hecke_gen l)
                  (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l)) IN m) /\
       (!l. l IN Sp ==> prime l /\ l divides N * q) /\
       has_lower_level_torsion Sp m (jzero k h N,hecke_module_bar k h N)
       ==> ec_residually_modular_of_level (a1,a2,a3,a4,a6) p N`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mod") THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [has_lower_level_torsion]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:mg_jzero_class` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ynum")
     (LABEL_TAC "ygen"))))) THEN
  ABBREV_TAC
   `sp = {l | ~ec_good_prime_for (a1,a2,a3,a4,a6) l \/ l = p \/ l = q}` THEN
  (* A maximal ideal of the Hecke algebra of the cusp forms away from sp. *)
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `sp:num->bool`;
    `ec_ap (a1,a2,a3,a4,a6)`; `y:mg_jzero_class`]
    JZERO_TORSION_EIGENVECTOR_HECKE_MAXIMAL_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "mod" (MP_TAC o SPECL [`p:num`; `y:mg_jzero_class`] o
        MATCH_MP MODULE_OF_NUM_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "ynum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN EXPAND_TAC "sp" THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM; MG_HECKE_ALG_OF_INT] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides N * q)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    USE_THEN "ygen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `!l. l IN Sp ==> prime l /\ l divides N * q` THEN
      DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MG_HECKE_ALG_OF_INT] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `mS:((complex->complex)->complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  (* A class y1 that X_q - a_q kills as well. *)
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
    `a6:int`; `p:num`; `q:num`; `N:num`; `sp:num->bool`;
    `p INSERT q INSERT {l | l divides N}`;
    `mS:((complex->complex)->complex->complex)->bool`]
    JZERO_HECKE_EIGENVECTOR_AT_GOOD_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "sp" THEN
    REWRITE_TAC[FINITE_INSERT; IN_INSERT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  (* The way back at y1. *)
  MP_TAC(ISPEC `k:A ring` MG_RB_BACK) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`h:real->A`; `y1:mg_jzero_class`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = q` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "sp" THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

the_interface := mg_rb_backgood_saved_interface;;
type_invention_error := mg_rb_backgood_saved_tie;;
