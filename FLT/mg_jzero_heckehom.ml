(* ========================================================================= *)
(* The Hecke algebra of the cusp forms of weight 2 of Gamma_0(N) acts on     *)
(* J_0(N).                                                                   *)
(*                                                                           *)
(*   CJ1_HREL: for k algebraically closed and algebraic over Q and N <> 0,   *)
(*     an element t of hecke_alg (the polynomial ring over the integers in   *)
(*     the variables X_l, l prime) with gamma0_hecke_proj N t = 0 (it is 0   *)
(*     in the Hecke algebra of the cusp forms of weight 2 of Gamma_0(N),     *)
(*     X_l going to T_l for l not dividing N and to U_l for l dividing N)    *)
(*     is 0 on J_0(N) over k.                                                *)
(*   EXISTS_RINGHOM_HECKE_ALGEBRA_HECKE_OPERATOR_BAR: J_0(N) over k is a     *)
(*     module over gamma0_hecke_algebra N {} in which T_l (l not dividing    *)
(*     N) and U_l (l dividing N) act as the Hecke operator along l.          *)
(*                                                                           *)
(* Proofs. A relation times the sum of the diamond generators is 0 on        *)
(* J_1(N) (GAMMA0_HECKE_RELATION_KILLS_JONE of                               *)
(* FLT/mg_jzero_heckerel.ml), and then the relation is 0 on J_0(N)           *)
(* (CJ1_KILL of FLT/mg_jzero_descent.ml: the descent of the classes          *)
(* along the norm and the conorm). The module: the action of                 *)
(* hecke_alg on J_0(N) (MODULE_HECKE_MODULE_BAR) is killed by the kernel of  *)
(* the ring epimorphism gamma0_hecke_proj N, so it is an action of the       *)
(* image (MODULE_RING_EPIMORPHISM_KILLED_DESCENT of                          *)
(* FLT/omodulefreebase2.ml); the variable X_l acts as the Hecke              *)
(* operator along l (HECKE_MODULE_BAR_HECKE_GEN of                           *)
(* FLT/eiskernelkills.ml, as the Hecke operators commute: CB1_J0_COMM        *)
(* of FLT/mg_bridge_hecke.ml).                                               *)
(*                                                                           *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_heckehom_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_heckerel.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/twochartfibre.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/finitefreemodule.ml";;
needs "FLT/dvrstackedbasis.ml";;
needs "FLT/module_scalars_lemmas.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "Library/dedekind_sums.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_jzero_descent.ml";;

let mg_jzero_heckehom_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A variant of prove: the theorem may carry premises, every one of them a   *)
(* closed term (none does: CJ1_KILL of FLT/mg_jzero_descent.ml is a          *)
(* theorem).                                                                 *)
(* ------------------------------------------------------------------------- *)

let mg_jzero_heckehom_prove (tm,tac) =
  let th = TAC_PROOF(([],tm),tac) in
  if exists (fun h -> not(frees h = [])) (hyp th)
  then failwith "mg_jzero_heckehom_prove: a premise that is not closed" else
  let t' = concl th in
  if t' = tm then th else
  try EQ_MP (ALPHA t' tm) th
  with Failure _ -> failwith "mg_jzero_heckehom_prove: wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* The relations of the cusp forms of Gamma_0(N) hold on J_0(N).             *)
(* ------------------------------------------------------------------------- *)

let CJ1_HREL = mg_jzero_heckehom_prove
 (`!(k:B ring) (h:real->B) (N:num) (t:(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
    t IN ring_carrier hecke_alg /\
    gamma0_hecke_proj N t = ring_0(gamma0_hecke_algebra N {})
    ==> !x. x IN group_carrier(jzero k h N)
            ==> hecke_module_bar k h N t x = group_id(jzero k h N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CJ1_KILL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GAMMA0_HECKE_RELATION_KILLS_JONE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* J_0(N) is a module over the Hecke algebra of the cusp forms of weight 2   *)
(* of Gamma_0(N), and T_l, U_l act as the Hecke operators along l.           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_RINGHOM_HECKE_ALGEBRA_HECKE_OPERATOR_BAR = mg_jzero_heckehom_prove
 (`!(k:B ring) (h:real->B) (N:num).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0)
    ==> ?ph. module (gamma0_hecke_algebra N {}) (jzero k h N,ph) /\
             (!l x. prime l /\ ~(l divides N) /\
                    x IN group_carrier(jzero k h N)
                    ==> ph (heckerest N (hecke l 2)) x =
                        hecke_operator_along k h N l x) /\
             (!l x. prime l /\ l divides N /\
                    x IN group_carrier(jzero k h N)
                    ==> ph (heckerest N (uop l 2)) x =
                        hecke_operator_along k h N l x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) (h:real->B) N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `gamma0_hecke_algebra N {}`; `gamma0_hecke_proj N`;
    `jzero (k:B ring) (h:real->B) N`;
    `hecke_module_bar (k:B ring) (h:real->B) N`]
   MODULE_RING_EPIMORPHISM_KILLED_DESCENT) THEN
  ASM_SIMP_TAC[ring_epimorphism; GAMMA0_HECKE_PROJ_HOMOMORPHISM;
               GAMMA0_HECKE_PROJ_IMAGE; MODULE_HECKE_MODULE_BAR] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:(num->num)->int` THEN GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `a:(num->num)->int`]
      CJ1_HREL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lift") (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC
   `\b. hecke_module_bar (k:B ring) (h:real->B) N
          (@a. a IN ring_carrier hecke_alg /\ gamma0_hecke_proj N a = b)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!l. prime l
        ==> !x. x IN group_carrier(jzero (k:B ring) (h:real->B) N)
                ==> hecke_module_bar k h N
                      (@a. a IN ring_carrier hecke_alg /\
                           gamma0_hecke_proj N a =
                           gamma0_hecke_proj_gen N l) x =
                    hecke_operator_along k h N l x`
  (LABEL_TAC "gen") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GAMMA0_HECKE_PROJ_HECKE_GEN] THEN
    ASM_SIMP_TAC[HECKE_MODULE_BAR_HECKE_GEN];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `l:num` THEN GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `l:num`) THEN
  ASM_REWRITE_TAC[gamma0_hecke_proj_gen] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag are restored.                                  *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_jzero_heckehom_saved_interface;;
type_invention_error := mg_jzero_heckehom_saved_tie;;
