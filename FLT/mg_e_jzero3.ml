(* ========================================================================= *)
(* A character of the Hecke algebra of the cusp forms of weight 2 on         *)
(* Gamma_0(N) extends to the rational Hecke algebra of J_0(N).               *)
(*                                                                           *)
(* The main theorem: for a homomorphism chi of the Hecke algebra of the      *)
(* cusp forms of weight 2 on Gamma_0(N) (outside a set sp of primes) into    *)
(* an algebraically closed field om that receives Q_p through jq, the        *)
(* rational Hecke algebra hk of J_0(N) has a homomorphism lam into om that   *)
(* is jq on the scalars and chi (T_l) on the operator T_l for the primes l   *)
(* outside sp that do not divide N.                                          *)
(*                                                                           *)
(* hk is the algebra that the operators of hecke_alg, the integer polynomial *)
(* ring on the primes, generate on the rational Tate module V of J_0(N); it  *)
(* is finite over Q_p because V is                                           *)
(* (RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE; no statement on the rank   *)
(* of V over hk is used). The general theorem                                *)
(* RATIONAL_HECKE_CHARACTER_EXTEND gives lam from two inputs: an integer     *)
(* polynomial in the T_l that kills J_0(N) is zero in the Hecke algebra of   *)
(* the cusp forms (HECKE_RELATION_JZERO_CUSP_FORM), and a family of          *)
(* hecke_alg that is independent over the integers modulo the annihilator of *)
(* J_0(N) gives operators on V that are independent over Q_p (the theorem    *)
(* LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_LINEAR_INDEPENDENT of            *)
(* FLT/mg_jzero_lindep.ml).                                                  *)
(*                                                                           *)
(* The first section holds general lemmas. No new definitions. Numeral       *)
(* priority: num, pinned after the needs; the interface is restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

let mg_e_jzero3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_e_hecke_relation2.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_absval.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_hecke_extend.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_lindep.ml";;
type_invention_error := false;;
needs "FLT/mg_tatemodule_operators.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_laurentindep.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/jonehecke.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_basechangediv.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_laurentfamily.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;

let mg_e_jzero3_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rational Tate module of J_0(N) is finitely generated over Q_p: it has *)
(* a basis of 2 g elements, g the genus (RATIONAL_TATE_MODULE_BASIS with the *)
(* count of the torsion and the divisibility of J_0(N)).                     *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_JZERO_FINITELY_GENERATED = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num).
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\ prime p
        ==> finitely_generated_module (padic_number_field p)
             (rational_tate_module (jzero k h N) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (jzero (k:B ring) (h:real->B) N)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HECKE_MODULE_BAR; MODULE_IMP_ABELIAN_GROUP;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`; `p:num`;
    `2 * curve_genus (k:B ring,modular_function_field_bar k (h:real->B) N)
                     (laurent_const k)`]
   RATIONAL_TATE_MODULE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `&p:int`]
        JZERO_ZPOW_SURJECTIVE) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ; GROUP_NPOW];
      X_GEN_TAC `m:num` THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `m:num`]
        JZERO_TORSION_CARD_GENUS) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]];
    DISCH_THEN(CHOOSE_THEN (fun th ->
      let th1,th2 = CONJ_PAIR th in
      MATCH_ACCEPT_TAC(MATCH_MP MODULE_BASIS_IMP_FINITELY_GENERATED
        (CONJ (CONJUNCT1(REWRITE_RULE[HAS_SIZE] th2)) th1))))]);;

(* ------------------------------------------------------------------------- *)
(* rational_hecke_rep e as a function of its argument.                       *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_REP_FUN = prove
 (`!(e:((num->num)->int)->A->A).
        rational_hecke_rep e = (\t y n. e t (y n))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[rational_hecke_rep]);;

(* ========================================================================= *)
(* The extension of a character.                                             *)
(* ========================================================================= *)

(* The free variable of a goal with a given name (its type is long).         *)

let mg_e3_free (s:string) ((asl,w):goal) : term =
  let fvs = itlist (union o frees o concl o snd) asl (frees w) in
  find (fun v -> fst(dest_var v) = s) fvs;;

let EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_EXTENDS_HECKE_CHAR = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num) (sp:num->bool) (om:D ring) jq
   chi.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    (!q. prime q ==> hecke_inputs_along k h N q) /\
    hecke_operators_commute_bar k h N /\
    algebraically_closed_field om /\
    ring_homomorphism (padic_number_field p,om) jq /\
    ring_homomorphism (gamma0_hecke_algebra N sp,om) chi
    ==> ?lam. ring_homomorphism
               (rational_hecke_algebra (jzero k h N) p
                  (hecke_module_bar k h N),om) lam /\
              (!c. c IN ring_carrier(padic_number_field p)
                   ==> lam (RESTRICTION
                             (group_carrier
                               (FST(rational_tate_module (jzero k h N) p)))
                             (SND(rational_tate_module (jzero k h N) p) c)) =
                       jq c) /\
              (!l. prime l /\ ~(l divides N) /\ ~(l IN sp)
                   ==> lam (RESTRICTION
                             (group_carrier
                               (FST(rational_tate_module (jzero k h N) p)))
                             (rational_hecke_rep (hecke_module_bar k h N)
                               (hecke_gen l))) =
                       chi (heckerest N (hecke l 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[hecke_alg] THEN DISCH_TAC THEN
  (fun gl -> MP_TAC(ISPECL
    [`jzero (k:B ring) (h:real->B) N`; `p:num`; `{l | prime l}`;
     `hecke_module_bar (k:B ring) (h:real->B) N`;
     `{l | prime l /\ ~(l divides N) /\ ~(l IN (sp:num->bool))}`;
     `om:D ring`; mg_e3_free "jq" gl; `gamma0_hecke_algebra N sp`;
     mg_e3_free "chi" gl; `\l. heckerest N (hecke l 2)`]
    RATIONAL_HECKE_CHARACTER_EXTEND) gl) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`jzero (k:B ring) (h:real->B) N`; `p:num`;
        `poly_ring integer_ring {l | prime l}`;
        `hecke_module_bar (k:B ring) (h:real->B) N`]
       RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC RATIONAL_TATE_MODULE_JZERO_FINITELY_GENERATED THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:(num->num)->int` THEN STRIP_TAC THEN
      MATCH_MP_TAC HECKE_RELATION_JZERO_CUSP_FORM THEN
      MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `t:num->(num->num)->int`] THEN
      DISCH_TAC THEN
      MP_TAC(REWRITE_RULE[hecke_alg; rational_hecke_rep]
       (ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `n:num`;
                `t:num->(num->num)->int`]
                  LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_LINEAR_INDEPENDENT))
                  THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[rational_hecke_algebra; RATIONAL_HECKE_REP_FUN; hecke_alg;
              hecke_gen; IN_ELIM_THM] THEN
  DISCH_THEN ACCEPT_TAC);;

the_interface := mg_e_jzero3_saved_interface;;
type_invention_error := mg_e_jzero3_saved_tie;;
