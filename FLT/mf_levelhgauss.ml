(* ========================================================================= *)
(* The function field of X_H(M) as a subfield of Laurent series and the      *)
(* Gauss valuation rings of the level-H field at full level. The file needs  *)
(* the real Multivariate stack (transcendentals), fieldtheory and the ANT    *)
(* valuation and prime splitting files first, then FLT/mf_levelaut.ml,       *)
(* FLT/mf_gammahcusps.ml, FLT/modcurve_gausscoeffmap.ml and                  *)
(* FLT/twochartaffine.ml.                                                    *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/mf_levelaut.ml";;
needs "FLT/cohlevel.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_laurentindep.ml";;
needs "FLT/twochart.ml";;

(* ------------------------------------------------------------------------- *)
(* The function field of X_H(M).                                             *)
(* ------------------------------------------------------------------------- *)

(* The q-expansion function field of Gamma_H(M) over k inside k((q)). H is a *)
(* set of integers, read as residues modulo M as in cohcarrier_gamma_h, so   *)
(* the group is gammaH M {n | &n IN H}.                                      *)
let xh_function_field_c = new_definition
 `xh_function_field_c (k:A ring) (M:num) (H:int->bool) =
    qexp_function_field_c k (gammaH M {n | &n IN H})`;;

(* The same field over the rationals.                                        *)
let xh_function_field = new_definition
 `xh_function_field (M:num) (H:int->bool) =
    xh_function_field_c rational_field M H`;;

