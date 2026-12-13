(* ========================================================================= *)
(* Lemmas for corners under intertwining maps. The file needs                *)
(* FLT/iharacorner.ml and Algebra/completion.ml.                             *)
(*                                                                           *)
(*   IHARA_TOWER_SMUL_IN_MODULE_IDEAL_POW: a tool.                           *)
(* ========================================================================= *)

needs "FLT/iharacorner.ml";;
needs "Algebra/completion.ml";;

(* ------------------------------------------------------------------------- *)
(* A tool. For B acting on an O-module compatibly with O, every element of B *)
(* maps j^k times the module into itself                                     *)
(* (IHARA_TOWER_SMUL_IN_MODULE_IDEAL_POW): its action is an O-module map.    *)
(* ------------------------------------------------------------------------- *)

let IHARA_TOWER_SMUL_IN_MODULE_IDEAL_POW = prove
 (`!(r:R ring) (B:A ring) h (G:M group) so sb j k c x.
        ring_homomorphism(r,B) h /\ module r (G,so) /\ module B (G,sb) /\
        (!c x. c IN ring_carrier r /\ x IN group_carrier G
               ==> sb (h c) x = so c x) /\
        ring_ideal r j /\ c IN ring_carrier B /\
        x IN module_ideal_pow r (G,so) j k
        ==> sb c x IN module_ideal_pow r (G,so) j k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `(G:M group,so:R->M->M)`;
                 `(G:M group,so:R->M->M)`; `j:R->bool`; `(sb:A->M->M) c`;
                 `k:num`]
    MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `B:A ring` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:R`; `y:M`] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC IHARA_TOWER_SMUL_COMMUTE THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `B:A ring`; `h:R->A`; `G:M group`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;
