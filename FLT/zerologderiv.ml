(* ========================================================================= *)
(* Zeros of holomorphic functions.                                           *)
(* On an open connected set a holomorphic function that is not zero at one   *)
(* point is not eventually zero at any point.                                *)
(*                                                                           *)
(* No new constants.                                                         *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/complexaux.ml";;
needs "FLT/complexorders.ml";;

(* Counterpart in entireorder.ml: ENTIRE_NOT_EVENTUALLY_ZERO.                *)
let HOLOMORPHIC_CONNECTED_NOT_EVENTUALLY_ZERO = prove
 (`!(f:complex->complex) (s:complex->bool) (c:complex) (b:complex).
        f holomorphic_on s /\ open s /\ connected s /\ c IN s /\
        ~(f c = Cx(&0)) /\ b IN s
        ==> ~(eventually (\w. f w = Cx(&0)) (at b))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[] o GEN_REWRITE_RULE I [EVENTUALLY_AT])
      THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:complex` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `s:complex->bool`;
                 `{w:complex | &0 < dist(w,b) /\ dist(w,b) < min d e0}`;
                 `b:complex`] ANALYTIC_CONTINUATION) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; REAL_LT_MIN] THEN
    ASM_MESON_TAC[DIST_SYM];
    REWRITE_TAC[LIMPT_APPROACHABLE; IN_ELIM_THM] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    EXISTS_TAC `b + Cx(min (min d e0) e / &2)` THEN REWRITE_TAC[DIST_NZ] THEN
    SUBGOAL_THEN
     `dist(b + Cx(min (min d e0) e / &2),b) = min (min d e0) e / &2`
    SUBST1_TAC THENL
     [REWRITE_TAC[NORM_ARITH `dist(b + x:complex,b) = norm x`;
                  COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_LT_MIN] THEN ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `c:complex`) THEN ASM_REWRITE_TAC[]]);;
