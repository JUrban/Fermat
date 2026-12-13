(* ========================================================================= *)
(* The modular polynomial of level N is irreducible over the field of        *)
(* rational functions k(X), for a field k in which N is not zero.            *)
(*                                                                           *)
(* MODULAR_POLYNOMIAL_DATA_IRREDUCIBLE_MAP_RATFUNC: let k be a field and N a *)
(* natural number that is not zero and not zero in k, and let c, m be        *)
(* modular polynomial data of level N: integers c a b that vanish unless     *)
(* a <= m and b <= m, with c (psi N) b = 1 for b = 0 and = 0 for the other   *)
(* b, with c a b = 0 for psi N < a (psi the Dedekind psi function), and such *)
(* that the polynomial Phi(X,Y) = sum c a b Y^a X^b vanishes at X = j(q),    *)
(* Y = j(q^N) in the field of Laurent series over the rationals. Then Phi,   *)
(* read over k as a polynomial in Y whose coefficient of Y^a is the          *)
(* polynomial sum_b c a b X^b of k[X], is irreducible over the field of      *)
(* fractions k(X) of k[X].                                                   *)
(*                                                                           *)
(* This is the theorem                                                       *)
(* MODULAR_POLYNOMIAL_DATA_RATFUNC_IRREDUCIBLE_OF_NATCAST_NONZERO of         *)
(* FLT/modcurve_phiirred.ml in the form that also names the antecedent       *)
(* "N is not zero as a natural number" (it follows from "N is not zero in    *)
(* k", so the two theorems say the same).                                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_modpoly_irreducible_ratfunc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_phiirred.ml";;
type_invention_error := true;;

let mg_modpoly_irreducible_ratfunc_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Irreducibility over the field of rational functions                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_IRREDUCIBLE_MAP_RATFUNC = prove
 (`!(k:A ring) N (c:num->num->int) m.
     field k /\ ~(N = 0) /\ ~(ring_of_num k N = ring_0 k) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
       (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> ring_irreducible
          (poly_ring (fraction_ring (poly_ring k (:1))) (:1))
          (\v:1->num.
              ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}
                (\u:1->num. ring_of_int k (c (v one) (u one))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_RATFUNC_IRREDUCIBLE_OF_NATCAST_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_modpoly_irreducible_ratfunc_saved_interface;;
type_invention_error := mg_modpoly_irreducible_ratfunc_saved_tie;;
