(* ========================================================================= *)
(* Fermat's Last Theorem.                                                    *)
(*                                                                           *)
(*   FERMAT_LAST_THEOREM                                                     *)
(*     |- !n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)               *)
(*                  ==> ~(x EXP n + y EXP n = z EXP n)                       *)
(*                                                                           *)
(* for natural numbers n, x, y, z: the theorem has no hypothesis and no      *)
(* antecedent beyond those of its statement.                                 *)
(*                                                                           *)
(* The proof. Every n >= 3 is divisible by 4, by 3 or by a prime p >= 5      *)
(* (DIVIDES_FOUR_THREE_OR_PRIME_GE_FIVE), and the statement for a divisor of *)
(* n gives the statement for n (FERMAT_EXPONENT_DIVISOR; both in             *)
(* FLT/fermat_reduction.ml). The exponent 4 is Fermat's descent              *)
(* (FLT4_INT, Library/pythagorean.ml); the exponent 3 is Kummer's            *)
(* theorem for the regular prime 3 (FLT_3_REGULAR,                           *)
(* FLT/flt_regular_three.ml). For a prime exponent p >= 5                    *)
(* (FERMAT_PRIME_EXPONENT_SQF, FLT/fermat_reduction_sqf.ml) a solution       *)
(* in nonzero integers gives a Frey curve frey_curve_int (a,b,c,p), which is *)
(* semistable, with a_3 = 0 where 3 is good and a_5 = 2 or -2 where 5 is.    *)
(* Such a curve is modular. Its 3-torsion or its 5-torsion is irreducible.   *)
(* If the 3-torsion is, the curve is residually modular at 3 of a level      *)
(* without squares away from 3, by the theorem of Langlands and Tunnell      *)
(* (ML_H_LT_SQF_JOIN, FLT/ml_q_rmtype.ml), and modular by modularity         *)
(* lifting at 3 (ML_H_ML3_SQF, FLT/ml_frame_top2.ml). If not, a curve        *)
(* with the same 5-torsion is modular by the first case, of a squarefree     *)
(* level, the given curve is residually modular at 5 of that level, and      *)
(* modularity lifting at 5 applies (ML_H_ML_SQF, the same file). The         *)
(* p-torsion of the Frey curve is irreducible: for p <= 13 by                *)
(* MAZUR_FREY_SMALL (FLT/mazur_frey_small.ml), for 13 < p by                 *)
(* MAZUR_FREY_OF_STEP_THREE (FLT/mg_mazur_of_step_three.ml: for a            *)
(* field k on the type real#num with qbar_setting k, an algebraic closure    *)
(* of the rationals), which rests on the third step of Mazur's argument on   *)
(* the rational points of X_0(p) (ST3_STEP_THREE,                            *)
(* FLT/mg_step_three.ml). So level lowering (MG_H_RIBET,                     *)
(* FLT/mg_ribet_join.ml) gives a nonzero cusp form of weight 2 on            *)
(* gamma0 2, and there is none (S2_GAMMA0_2, FLT/mf_gamma0.ml).              *)
(*                                                                           *)
(* The needs line. FLT/fermat_reduction_sqf.ml brings every file of the      *)
(* proof; its head orders them and sets the numeral priorities between       *)
(* them. Nothing is defined.                                                 *)
(* ========================================================================= *)

let fermat_last_theorem_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The file of FERMAT_PRIME_EXPONENT_SQF; its lines read the files of        *)
(* FLT_3_REGULAR, FLT4_INT, FERMAT_EXPONENT_DIVISOR and                      *)
(* DIVIDES_FOUR_THREE_OR_PRIME_GE_FIVE.                                      *)
needs "FLT/fermat_reduction_sqf.ml";;
type_invention_error := fermat_last_theorem_saved_tie;;

let fermat_last_theorem_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* FERMAT'S LAST THEOREM. Every exponent n >= 3 is divisible by 4, by 3 or   *)
(* by a prime p >= 5, and the statement for a divisor of n gives it for n.   *)
(* ------------------------------------------------------------------------- *)

let FERMAT_LAST_THEOREM = prove
 (`!n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
             ==> ~(x EXP n + y EXP n = z EXP n)`,
  LABEL_TAC "flt3" FLT_3_REGULAR THEN LABEL_TAC "flt4" FLT4_INT THEN
  LABEL_TAC "fltp" FERMAT_PRIME_EXPONENT_SQF THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_FOUR_THREE_OR_PRIME_GE_FIVE) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC FERMAT_EXPONENT_DIVISOR THEN EXISTS_TAC `4` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "flt4" (fun th -> MESON_TAC[th]);
    MATCH_MP_TAC FERMAT_EXPONENT_DIVISOR THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "flt3" (fun th -> MESON_TAC[th]);
    MATCH_MP_TAC FERMAT_EXPONENT_DIVISOR THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fltp" (fun th -> ASM_MESON_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := fermat_last_theorem_saved_interface;;
type_invention_error := fermat_last_theorem_saved_tie;;
