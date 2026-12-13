(* ========================================================================= *)
(* Lemmas on inequalities between sums of integers that the proofs of this   *)
(* repository use beside Library/isum.ml.                                    *)
(* ========================================================================= *)

needs "Library/isum.ml";;

let ISUM_LE_SUBSET_AGREE = prove
 (`!u v (f:A->int) g.
        FINITE v /\ u SUBSET v /\ (!x. x IN u ==> f x = g x) /\
        (!x. x IN v DIFF u ==> &0 <= g x)
        ==> isum u f <= isum v g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `isum u (g:A->int)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_EQ_IMP_LE THEN MATCH_MP_TAC ISUM_EQ THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ISUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[]]);;

let ISUM_LE_GROUPED = prove
 (`!(sp:P->bool) (tq:Q->bool) (rel:P->Q->bool) (fp:P->int) (gq:Q->int).
        FINITE sp /\ FINITE tq /\
        (!p q1 q2. p IN sp /\ q1 IN tq /\ q2 IN tq /\ rel p q1 /\ rel p q2
                   ==> q1 = q2) /\
        (!p. p IN sp ==> &0 <= fp p) /\
        (!q. q IN tq ==> gq q <= isum {p | p IN sp /\ rel p q} fp)
        ==> isum tq gq <= isum sp fp`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `isum tq (\q:Q. isum {p:P | p IN sp /\ rel p q} fp)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC ISUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?rho:P->Q. !p. (?q. q IN tq /\ rel p q) ==> rho p IN tq /\ rel p (rho p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rho:P->Q`; `fp:P->int`;
                 `{p:P | p IN sp /\ ?q:Q. q IN tq /\ rel p q}`; `tq:Q->bool`]
    ISUM_GROUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `sp:P->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum tq (\q:Q. isum {p:P | p IN sp /\ rel p q} fp) =
    isum tq (\y. isum {x | x IN {p:P | p IN sp /\ ?q. q IN tq /\ rel p q} /\
                           rho x = y} fp)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:Q` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:P` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[IN_DIFF]]);;
