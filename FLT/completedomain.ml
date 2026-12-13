(* ========================================================================= *)
(* Finite domains over complete local rings.                                 *)
(* If r is a Noetherian ring that is complete for the adic topology of a     *)
(* maximal ideal m, then every finite r-algebra s that is an integral        *)
(* domain is a local ring (FINITE_ALGEBRA_COMPLETE_DOMAIN_LOCAL_RING). The   *)
(* complete set of orthogonal idempotents of s indexed by its maximal        *)
(* ideals (FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS) consists of 0 and 1    *)
(* in a domain, so two distinct maximal ideals are impossible.               *)
(* ========================================================================= *)

needs "Algebra/completelocal.ml";;

let FINITE_ALGEBRA_COMPLETE_DOMAIN_LOCAL_RING = prove
 (`!r s (h:A->B) m.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        integral_domain s /\ finite_algebra (r,s) h
        ==> local_ring s`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(B->bool)->B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[MAXIMAL_IDEAL_EXISTS; TRIVIAL_RING_10] THEN
    ASM_SMT_TAC[integral_domain];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:B->bool`; `n':B->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((f:(B->bool)->B) n IN n) /\ f n IN n'` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(B->bool)->B) n IN ring_carrier s /\ ring_mul s (f n) (f n) = f n`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((f:(B->bool)->B) n = ring_0 s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:(B->bool)->B) n = ring_1 s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `(f:(B->bool)->B) n`; `(f:(B->bool)->B) n`;
      `ring_1 s:B`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  UNDISCH_TAC `(f:(B->bool)->B) n IN n'` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL]);;
