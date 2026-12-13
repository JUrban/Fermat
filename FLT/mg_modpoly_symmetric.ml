(* ========================================================================= *)
(* The modular polynomial of a level N greater than 1 is symmetric.          *)
(*                                                                           *)
(* X0F_MODULAR_POLYNOMIAL_SYMMETRIC: let N be a natural number greater than  *)
(* 1 and let c, mm be modular polynomial data of level N: integers c a b     *)
(* that vanish unless a <= mm and b <= mm, with c (psi N) b = 1 for b = 0    *)
(* and = 0 for the other b, with c a b = 0 for psi N < a (psi the Dedekind   *)
(* psi function), and such that the polynomial Phi(X,Y) = sum c a b X^b Y^a  *)
(* vanishes at X = j(q), Y = j(q^N) in the field of Laurent series over the  *)
(* rationals. Then Phi(x,y) = Phi(y,x) for all Laurent series x and y over   *)
(* the rationals.                                                            *)
(*                                                                           *)
(* This is the theorem MODULAR_POLYNOMIAL_DATA_EVAL_SYMM_OF_ONE_LT of        *)
(* FLT/modcurve_jqnminpolyslots.ml with the bound of the data under the      *)
(* name mm, under which the files on the model of X_0(N q) read it (the two  *)
(* theorems say the same).                                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_modpoly_symmetric_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_jqnminpolyslots.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := true;;

let mg_modpoly_symmetric_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The symmetry on the field of Laurent series over the rationals            *)
(* ------------------------------------------------------------------------- *)

let X0F_MODULAR_POLYNOMIAL_SYMMETRIC = prove
 (`!N (c:num->num->int) mm.
   1 < N /\ (!a b. mm < a \/ mm < b ==> c a b = &0) /\ (!b. c (dedekind_psi
       N) b = if b = 0 then &1 else &0) /\ (!a b. dedekind_psi N < a ==> c a
       b = &0) /\ laurent_zpoly2 rational_field c mm (modular_jq
       rational_field) (laurent_qexpand rational_field N (modular_jq
       rational_field)) = ring_0 (laurent_field rational_field)
   ==> (!x y. x IN ring_carrier(laurent_field rational_field) /\ y IN
       ring_carrier(laurent_field rational_field) ==> laurent_zpoly2
       rational_field c mm x y = laurent_zpoly2 rational_field c mm y x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `c:num->num->int`; `mm:num`]
   MODULAR_POLYNOMIAL_DATA_EVAL_SYMM_OF_ONE_LT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 < N ==> ~(N = 0)`]; DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_modpoly_symmetric_saved_interface;;
type_invention_error := mg_modpoly_symmetric_saved_tie;;
