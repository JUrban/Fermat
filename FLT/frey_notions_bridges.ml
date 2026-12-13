(* ========================================================================= *)
(* Bridges between the elliptic-curve notions of FLT/ecnotions.ml and the    *)
(* Elliptic library and FLT/ecswitch.ml, EC_SWITCH_AP_THREE, and the         *)
(* narrowing lemmas. FLT/fermat_reduction_sqf.ml uses them; they cite        *)
(* EC_TRACE_ABS_LE of Elliptic/ecgalq.ml, FREY_TRACE_THREE of                *)
(* Elliptic/freypkg.ml, FREY_TRACE_FIVE and EC_THREE_FIVE_SWITCH_CURVE_MULT  *)
(* of FLT/ecswitch.ml.                                                       *)
(*                                                                           *)
(* EC_GOOD_PRIME_FOR_DISC and EC_AP_ABS_LE restate ec_good_prime_for and the *)
(* Hasse bound |a_q| <= q at any tuple. FREY_AP_THREE and FREY_AP_FIVE: the  *)
(* Frey curve has a_3 = 0 when it is good at 3 and a_5 = +/-2 when it is     *)
(* good at 5. EC_THREE_FIVE_SWITCH_SEMISTABLE (the 3-5 switch curve,         *)
(* EC_THREE_FIVE_SWITCH_CURVE_MULT in the vocabulary of FLT/ecnotions.ml):   *)
(* a semistable model w with an irreducible mod 5 representation has a       *)
(* semistable model w' with an irreducible mod 3 representation, bad         *)
(* wherever w is and congruent to w mod 5 at the primes q <> 5 good for      *)
(* both. EC_SWITCH_AP_THREE: if w has a_3 = 0 when good at 3, so has such a  *)
(* w' when good at 3; FREY_SWITCH_TRACE_THREE is the same in the vocabulary  *)
(* of the Elliptic library. EC_AP_THREE_NOT_PLUS_MINUS_ONE and               *)
(* EC_AP_FIVE_NOT_PLUS_MINUS_ONE give the narrowing hypothesis of            *)
(* ML_H_ML3_SQF and ML_H_ML_SQF of FLT/ml_frame_top2.ml for curves with      *)
(* a_3 = 0 at a good 3 and a_5 = +/-2 at a good 5.                           *)
(* EC_GOOD_PRIME_FOR_IMP_GOOD_AT: an integral model good at p in the sense   *)
(* of FLT/ecnotions.ml is good at p in the sense of the Elliptic library     *)
(* (ec_good_at, Elliptic/minimal.ml), at the model itself.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

needs "Elliptic/freypkg.ml";;
needs "FLT/ecnotions.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/ecswitch.ml";;

(* ------------------------------------------------------------------------- *)
(* The notions of FLT/ecnotions.ml at any tuple.                             *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_PRIME_FOR_DISC = prove
 (`!(w:int#int#int#int#int) (p:num).
        ec_good_prime_for w p <=> ~((&p:int) divides ec_disc(integer_ring,w))`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_good_prime_for]);;

let EC_AP_ABS_LE = prove
 (`!(w:int#int#int#int#int) (q:num). prime q ==> abs(ec_ap w q) <= &q`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_ap] THEN MATCH_ACCEPT_TAC EC_TRACE_ABS_LE);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve at 3 and 5, the switch curve, and EC_SWITCH_AP_THREE.     *)
(* ------------------------------------------------------------------------- *)

let FREY_AP_THREE = prove
 (`!(a:int) (b:int) (c:int) (p:num).
        frey_package (a,b,c,p) /\
        ec_good_prime_for (frey_curve_int(a,b,c,p)) 3
        ==> ec_ap (frey_curve_int(a,b,c,p)) 3 = &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?(A1:int) (A2:int) (A3:int) (A4:int) (A6:int).
      frey_curve_int(a,b,c,p) = (A1,A2,A3,A4,A6)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_good_prime_for; ec_ap] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_TRACE_THREE) THEN
  ASM_REWRITE_TAC[]);;

let FREY_AP_FIVE = prove
 (`!(a:int) (b:int) (c:int) (p:num).
        frey_package (a,b,c,p) /\
        ec_good_prime_for (frey_curve_int(a,b,c,p)) 5
        ==> ec_ap (frey_curve_int(a,b,c,p)) 5 = &2 \/
            ec_ap (frey_curve_int(a,b,c,p)) 5 = --(&2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?(A1:int) (A2:int) (A3:int) (A4:int) (A6:int).
      frey_curve_int(a,b,c,p) = (A1,A2,A3,A4,A6)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_good_prime_for; ec_ap] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_TRACE_FIVE) THEN
  ASM_REWRITE_TAC[]);;

let EC_THREE_FIVE_SWITCH_SEMISTABLE = prove
 (`!(k:A ring) (w:int#int#int#int#int).
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 5
        ==> ?w':int#int#int#int#int.
                ~(ec_disc(integer_ring,w') = &0) /\
                ec_semistable_model w' /\
                (!q. prime q /\ ~ec_good_prime_for w q
                     ==> ~ec_good_prime_for w' q) /\
                ec_mod_rep_irreducible k w' 3 /\
                (!q. prime q /\ ~(q = 5) /\
                     ec_good_prime_for w q /\ ec_good_prime_for w' q
                     ==> (&5:int) divides (ec_ap w' q - ec_ap w q))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  REWRITE_TAC[qbar_setting; ec_semistable_model; ec_mod_rep_irreducible] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                `A6:int`] EC_THREE_FIVE_SWITCH_CURVE_MULT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`] THEN
  STRIP_TAC THEN EXISTS_TAC `(C1,C2,C3,C4,C6):int#int#int#int#int` THEN
  ASM_REWRITE_TAC[ec_semistable_model; ec_mod_rep_irreducible;
                  ec_good_prime_for; ec_ap] THEN
  ASM_MESON_TAC[]);;

let EC_SWITCH_AP_THREE = prove
 (`!(w:int#int#int#int#int) (w':int#int#int#int#int).
        (ec_good_prime_for w 3 ==> ec_ap w 3 = &0) /\
        (!q. prime q /\ ~ec_good_prime_for w q ==> ~ec_good_prime_for w' q) /\
        (!q. prime q /\ ~(q = 5) /\
             ec_good_prime_for w q /\ ec_good_prime_for w' q
             ==> (&5:int) divides (ec_ap w' q - ec_ap w q))
        ==> ec_good_prime_for w' 3 ==> ec_ap w' 3 = &0`,
  let lem = prove
   (`!d x:int. d divides x /\ abs x < abs d ==> x = &0`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP INT_DIVIDES_LE) MP_TAC) THEN
    INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w3")
    (CONJUNCTS_THEN2 (LABEL_TAC "mult") (LABEL_TAC "cong"))) THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `ec_good_prime_for (w:int#int#int#int#int) 3` THENL
   [ALL_TAC;
    USE_THEN "mult" (MP_TAC o SPEC `3`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_3]; ASM_REWRITE_TAC[]]] THEN
  SUBGOAL_THEN `ec_ap (w:int#int#int#int#int) 3 = &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  USE_THEN "cong" (MP_TAC o SPEC `3`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_3; ARITH_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN DISCH_TAC THEN
  MATCH_MP_TAC lem THEN EXISTS_TAC `&5:int` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`w':int#int#int#int#int`; `3`] EC_AP_ABS_LE) THEN
  REWRITE_TAC[PRIME_3] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The narrowing hypotheses of ML_H_ML3_SQF and ML_H_ML_SQF.                 *)
(* ------------------------------------------------------------------------- *)

let EC_AP_THREE_NOT_PLUS_MINUS_ONE = prove
 (`!(w:int#int#int#int#int) (M:num).
        (ec_good_prime_for w 3 ==> ec_ap w 3 = &0)
        ==> ~(ec_good_prime_for w 3 /\
              ((&3:int) divides (ec_ap w 3 - &1) \/
               (&3:int) divides (ec_ap w 3 + &1)) /\
              3 divides M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ec_good_prime_for (w:int#int#int#int#int) 3` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN INT_ARITH_TAC);;

let EC_AP_FIVE_NOT_PLUS_MINUS_ONE = prove
 (`!(w:int#int#int#int#int) (M:num).
        (ec_good_prime_for w 5 ==> ec_ap w 5 = &2 \/ ec_ap w 5 = --(&2))
        ==> ~(ec_good_prime_for w 5 /\
              ((&5:int) divides (ec_ap w 5 - &1) \/
               (&5:int) divides (ec_ap w 5 + &1)) /\
              5 divides M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ec_good_prime_for (w:int#int#int#int#int) 5` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN INT_ARITH_TAC);;
