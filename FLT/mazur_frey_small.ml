(* ========================================================================= *)
(* The small-p half of the irreducibility of the p-torsion of the Frey       *)
(* curve: the mod p representation of the Frey curve of a Frey package with  *)
(* p <= 13 is irreducible (MAZUR_FREY_SMALL). It holds vacuously: a prime p  *)
(* with 5 <= p <= 13 is 5, 7, 11 or 13, and FLT for these exponents (FLT_5,  *)
(* FLT_7, FLT_11, FLT_13 of FLT/flt_regular.ml) leaves no Frey package.      *)
(* No new constant.                                                          *)
(*                                                                           *)
(* Statement: the irreducibility of the p-torsion of the Frey curve with the *)
(* extra hypothesis p <= 13, on the constants qbar_setting, frey_package and *)
(* frey_curve_int (Elliptic/freypkg.ml) and ec_mod_rep_irreducible, each     *)
(* file with its own needs line.                                             *)
(* ========================================================================= *)

needs "FLT/flt_regular.ml";;
needs "FLT/qbarclosure.ml";;
needs "Elliptic/freypkg.ml";;
needs "FLT/ecnotions.ml";;

(* A prime p with 5 <= p <= 13 is 5, 7, 11 or 13, and FLT for p contradicts  *)
(* the equation a^p + b^p = c^p of the Frey package (a, b, c nonzero).       *)
let MAZUR_FREY_SMALL = prove
 (`!(k:A ring) a b c p.
        qbar_setting k /\ frey_package(a,b,c,p) /\ p <= 13
        ==> ec_mod_rep_irreducible k (frey_curve_int(a,b,c,p)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[frey_package] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:num) = 5 \/ p = 7 \/ p = 11 \/ p = 13` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`prime p`; `5 <= (p:num)`; `(p:num) <= 13`] THEN
    SPEC_TAC(`p:num`,`p:num`) THEN
    REWRITE_TAC[ARITH_RULE `(p:num) <= 13 <=> p < 14`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SMT_TAC[FLT_5; FLT_7; FLT_11; FLT_13]]);;
