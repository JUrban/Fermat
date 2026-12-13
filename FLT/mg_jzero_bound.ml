(* ========================================================================= *)
(* The bound on the classes of p-power order of J_0(N) on which T_p T_p is   *)
(* (p + 1)^2, p a prime not dividing N: one power of p kills them all.       *)
(*                                                                           *)
(* THE LINK (JZERO_HECKE_PROJ_ZERO_KILLS_PRIME_POWER_TORSION). An element t  *)
(* of hecke_alg, the integer polynomial ring on the primes, whose image in   *)
(* the Hecke algebra of the cusp forms of weight 2 on Gamma_0(N) is zero     *)
(* kills every class of J_0(N) of p-power order: it kills every class of     *)
(* J_0(N), as the relations of the cusp forms hold on J_0(N) (CJ1_HREL of    *)
(* FLT/mg_jzero_heckehom.ml).                                                *)
(*                                                                           *)
(* THE BOUND. There are an integer c other than zero and q in hecke_alg such *)
(* that q (X_p X_p - (p + 1)^2) - c has the image zero                       *)
(* (GAMMA0_HECKE_PROJ_T_SQ_SUB_DIVIDES_INTEGER). On a class y of p-power     *)
(* order with T_p T_p y = (p + 1)^2 y the link gives c y = 0 (the variable   *)
(* X_p acts as the Hecke operator along p when the operators commute:        *)
(* CB1_J0_COMM of FLT/mg_bridge_hecke.ml); the order of y is a power         *)
(* of p that divides c, so p^|c| kills y.                                    *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_jzero_bound_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_heckehom.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
type_invention_error := false;;
needs "FLT/mg_hecke_tsq_regular.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_tate_hecke_torsion.ml";;

let mg_jzero_bound_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The link: an element of hecke_alg whose image in the Hecke algebra of the *)
(* cusp forms is zero kills the classes of p-power order of J_0(N).          *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_PROJ_ZERO_KILLS_PRIME_POWER_TORSION = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num) t.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     hecke_operators_commute_bar k h N /\
     t IN ring_carrier hecke_alg /\
     gamma0_hecke_proj N t = ring_0 (gamma0_hecke_algebra N {})
     ==> !n y. y IN group_carrier (jzero k h N) /\
               group_pow (jzero k h N) y (p EXP n) =
               group_id (jzero k h N)
               ==> hecke_module_bar k h N t y = group_id (jzero k h N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `t:(num->num)->int`]
    CJ1_HREL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound. With c and q of GAMMA0_HECKE_PROJ_T_SQ_SUB_DIVIDES_INTEGER the *)
(* element q (X_p X_p - (p + 1)^2) - c of hecke_alg kills every class y of   *)
(* p-power order; if T_p T_p y = (p + 1)^2 y, the first summand kills y, so  *)
(* c y = 0 and p^|c| y = 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let EXISTS_POW_SMUL_EQ_ZERO_OF_HECKE_OPERATOR_BAR_HECKE_OPERATOR_BAR_EQ_SMUL =
  prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p divides N)
     ==> ?e. !j y.
           y IN group_carrier (jzero k h N) /\
           group_pow (jzero k h N) y (p EXP j) = group_id (jzero k h N) /\
           hecke_operator_along k h N p (hecke_operator_along k h N p y) =
           group_zpow (jzero k h N) y ((&p + &1) pow 2)
           ==> group_pow (jzero k h N) y (p EXP e) =
               group_id (jzero k h N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] CB1_J0_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `hecke_gen p IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub hecke_alg
      (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
      (ring_of_num hecke_alg ((p + 1) EXP 2)) IN ring_carrier hecke_alg`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `p:num`]
    GAMMA0_HECKE_PROJ_T_SQ_SUB_DIVIDES_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `q:(num->num)->int`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `num_of_int(abs c)` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_POW_PRIME_POWER_OF_ZPOW_EQ_ID THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`;
    `ring_sub hecke_alg
      (ring_mul hecke_alg q
        (ring_sub hecke_alg
          (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
          (ring_of_num hecke_alg ((p + 1) EXP 2))))
      (ring_of_int hecke_alg c)`]
   JZERO_HECKE_PROJ_ZERO_KILLS_PRIME_POWER_TORSION) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM; RING_OF_INT] THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hecke_module_bar (k:B ring) (h:real->B) N (hecke_gen p) y =
    hecke_operator_along k h N p y`
  (LABEL_TAC "g1") THENL
   [MATCH_MP_TAC HECKE_MODULE_BAR_HECKE_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_operator_along (k:B ring) (h:real->B) N p y IN
    group_carrier (jzero k h N)`
  ASSUME_TAC THENL
   [USE_THEN "g1" (SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_module_bar (k:B ring) (h:real->B) N (hecke_gen p)
      (hecke_operator_along k h N p y) =
    group_pow (jzero k h N) y ((p + 1) EXP 2)`
  (LABEL_TAC "g2") THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) HECKE_MODULE_BAR_HECKE_GEN o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; GROUP_NPOW];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                 MATCH_MP MODULE_OF_INT_SMUL th;
                 MATCH_MP MODULE_OF_NUM_SMUL th;
                 MATCH_MP MODULE_SMUL_ID th;
                 RING_SUB; RING_MUL; RING_OF_NUM; RING_OF_INT;
                 GROUP_DIV_REFL; GROUP_POW]) THEN
  ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_ID; GROUP_ZPOW]);;

the_interface := mg_jzero_bound_saved_interface;;
type_invention_error := mg_jzero_bound_saved_tie;;
