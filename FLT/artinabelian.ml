(* ========================================================================= *)
(* Abelian Artin characters as narrow ray class characters: for an abelian   *)
(* Galois extension l/k of number fields, k without real places, and a       *)
(* character psi of Gal(l/k), a narrow ray class character chi of a modulus  *)
(* f exactly divisible by the primes where psi is ramified, with chi equal   *)
(* to the local values of psi off f, chi trivial iff psi is, chi trivial on  *)
(* the principal ideals (a) with a = 1 mod f, primitive, and tame (P^2 does  *)
(* not divide f when the inertia order at P is prime to the residue          *)
(* characteristic). Proved from the idelic Artin map and its conductor.      *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "FLT/cft_local_odd.ml";;
needs "FLT/torusfe.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "FLT/linepoisson.ml";;
needs "FLT/hermite_class.ml";;
needs "ANT/power_basis_extension.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Data: artin_unramified_at, artin_local_value, artin_ideal_value,          *)
(* artin_abelian_coeff and artin_abelian_lseries; the inertia group and      *)
(* Frobenius at P are taken at the chosen prime above P, as in               *)
(* DIVISOR_SYMBOL_ARTIN_RECIPROCITY.                                         *)
(* ------------------------------------------------------------------------- *)

let artin_unramified_at = new_definition
 `artin_unramified_at (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                      (P:A->bool) <=>
    !s. s IN group_carrier(inertia_group(k,l) h (ring_of_integers l)
                            (@Q. prime_ideal (ring_of_integers l) Q /\
                                 IMAGE h P SUBSET Q))
        ==> psi s = Cx(&1)`;;

let artin_local_value = new_definition
 `artin_local_value (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                    (P:A->bool) =
    if artin_unramified_at (k,l) h psi P
    then psi(frobenius_element (k,l) h (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
    else Cx(&0)`;;

let artin_ideal_value = new_definition
 `artin_ideal_value (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                    (J:A->bool) =
    cproduct {P | prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\ J SUBSET P}
             (\P. artin_local_value (k,l) h psi P pow
                  ideal_valuation (ring_of_integers k) P J)`;;

let artin_abelian_coeff = new_definition
 `artin_abelian_coeff (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                      (n:num) =
    if n = 0 then Cx(&0)
    else vsum {J | ring_ideal (ring_of_integers k) J /\
                   ~(J = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) J = n}
              (artin_ideal_value (k,l) h psi)`;;

let artin_abelian_lseries = new_definition
 `artin_abelian_lseries (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                        (s:complex) =
    infsum (from 1) (\n. artin_abelian_coeff (k,l) h psi n / Cx(&n) cpow s)`;;
