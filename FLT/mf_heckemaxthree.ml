(* ========================================================================= *)
(* The Eisenstein series E1(chi_-3) and maximal ideals of the Hecke          *)
(* algebra containing 3: if the product a * E1(chi_-3) of the q-series       *)
(* of an integer sequence a (a 1 = 1) is, mod 3, an eigenvector of each      *)
(* Hecke operator T_l (l prime, not dividing N, not in S) with eigenvalue    *)
(* a l, and red maps integer q-series into a module over the Hecke           *)
(* algebra with the kernel conditions of the statement, then some maximal    *)
(* ideal of the Hecke algebra contains 3 and every T_l - a l.                *)
(*                                                                           *)
(*   sigma_chi3, e1_chi3 (1 + 6 sum sigma q^n)                               *)
(*   e1_chi3_bridge_product (coefficients of a * E1)                         *)
(*   powser_hecke_t (on coefficient sequences)                               *)
(*   E1_CHI3_0, E1_CHI3_1, E1_CHI3_BRIDGE_PRODUCT_1                          *)
(*   GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_THREE                                *)
(*     (the module is a pair (G,e) and red maps into its carrier).           *)
(*                                                                           *)
(* Proof: x = red(a * E1); coefficient 1 of a * E1 is 6 a(0) + 1, so x       *)
(* is not 0; the annihilator of x is a proper ideal holding 3 and each       *)
(* T_l - a l; a maximal ideal contains it (MAXIMAL_SUPERIDEAL_EXISTS).       *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/ringtheory.ml";;
needs "Library/modules.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/mf_heckealgebra.ml";;

let sigma_chi3 = new_definition
 `sigma_chi3 n =
        if n = 0 then (&0:int) else isum {d | d divides n} chi_neg_three`;;

let e1_chi3 = new_definition
 `e1_chi3 n = if n = 0 then (&1:int) else &6 * sigma_chi3 n`;;

let E1_CHI3_0 = prove
 (`e1_chi3 0 = &1`,
  REWRITE_TAC[e1_chi3]);;

let E1_CHI3_1 = prove
 (`e1_chi3 1 = &6`,
  REWRITE_TAC[e1_chi3; sigma_chi3; ARITH_EQ; DIVIDES_ONE; SING_GSPEC;
              ISUM_SING; CHI_NEG_THREE_VALUES] THEN
  CONV_TAC INT_REDUCE_CONV);;
