(* ========================================================================= *)
(* The automorphisms of a Weierstrass curve that keep a subgroup of its      *)
(* points: the identity and the negation always do, and when no other one    *)
(* does there are exactly two of them.                                       *)
(*                                                                           *)
(* Let E be a nonsingular Weierstrass curve over a field k, with the         *)
(* automorphisms ec_aut E (changes of variables that fix the equation)       *)
(* acting on the points by ec_cov_point, and H a subgroup of the group of    *)
(* points. Here:                                                             *)
(*  - EC_AUT_SUBGROUP_STABILIZER_ID_NEG: the identity (1,0,0,0) and the      *)
(*    negation (-1,0,-a1,-a3) map H onto H;                                  *)
(*  - EC_AUT_SUBGROUP_STABILIZER_HAS_SIZE_2: if every automorphism that      *)
(*    maps H onto H is one of these two, then the set of the automorphisms   *)
(*    that map H onto H has exactly two elements (the two differ, in         *)
(*    characteristic 2 as well, because the curve is nonsingular).           *)
(* The first is the action of the two changes of variables on points         *)
(* (EC_COV_POINT_ONE, EC_COV_POINT_NEG_ONE of FLT/ecautstab.ml) and          *)
(* the fact that a subgroup is its own set of inverses; the second adds      *)
(* EC_AUT_ID_NEG of Elliptic/ecjinv.ml.                                      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ec_aut_stabsub_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := true;;

let mg_ec_aut_stabsub_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The identity and the negation keep every subgroup of the points.          *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_SUBGROUP_STABILIZER_ID_NEG = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 H.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        H subgroup_of ec_group(k,a1,a2,a3,a4,a6)
        ==> IMAGE (ec_cov_point k (ring_1 k,ring_0 k,ring_0 k,ring_0 k)) H =
            H /\
            IMAGE (ec_cov_point k
                    (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,
                     ring_neg k a3)) H = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(H:(A#A)option->bool) SUBSET ec_points(k,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x:B. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:(A#A)option`]
     EC_COV_POINT_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    TRANS_TAC EQ_TRANS
     `IMAGE (group_inv(ec_group(k:A ring,a1,a2,a3,a4,a6))) H` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:B. x IN s ==> (f:B->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
      MATCH_MP_TAC EC_COV_POINT_NEG_ONE THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      REWRITE_TAC[GSYM GROUP_SETINV_AS_IMAGE] THEN
      MATCH_MP_TAC GROUP_SETINV_SUBGROUP THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* If only the identity and the negation keep the subgroup, then exactly     *)
(* two automorphisms keep it.                                                *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_SUBGROUP_STABILIZER_HAS_SIZE_2 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 H.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        H subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\
        (!c. c IN ec_aut(k,a1,a2,a3,a4,a6) /\
             IMAGE (ec_cov_point k c) H = H
             ==> c = (ring_1 k,ring_0 k,ring_0 k,ring_0 k) \/
                 c = (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,
                      ring_neg k a3))
        ==> {c | c IN ec_aut(k,a1,a2,a3,a4,a6) /\
                 IMAGE (ec_cov_point k c) H = H} HAS_SIZE 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_AUT_ID_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `H:(A#A)option->bool`]
        EC_AUT_SUBGROUP_STABILIZER_ID_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{c | c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
         IMAGE (ec_cov_point k c) H = (H:(A#A)option->bool)} =
    {(ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,ring_neg k a3),
     (ring_1 k,ring_0 k,ring_0 k,ring_0 k)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `c:A#A#A#A` THEN EQ_TAC THENL
     [DISCH_TAC THEN ONCE_REWRITE_TAC[DISJ_SYM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES;
             IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ec_aut_stabsub_saved_interface;;
type_invention_error := mg_ec_aut_stabsub_saved_tie;;
