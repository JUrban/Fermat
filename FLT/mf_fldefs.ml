(* ========================================================================= *)
(* Definitions of the full-level layer over an algebraic closure of Q:       *)
(* supersingular places of X_0(n), the function field of X_H(M) over the     *)
(* algebraic closure, the index set of primitive q-th roots of unity, level  *)
(* automorphisms, reduction mod q, the line at infinity of P^1(F_q), and     *)
(* residue automorphisms and translated discs of a regular prolongation.     *)
(* The file needs the real Multivariate stack (transcendentals),             *)
(* fieldtheory, the ANT valuation and prime splitting files and the Elliptic *)
(* isogeny and j-invariant files first, then FLT/mf_levelhgauss.ml and       *)
(* FLT/ecsupersingj.ml.                                                      *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/prime_split.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/ecjinv.ml";;
needs "FLT/mf_levelhgauss.ml";;
needs "FLT/ecsupersingj.ml";;

(* ------------------------------------------------------------------------- *)
(* Places of X_0(n) over k: affine places and supersingular places.          *)
(* ------------------------------------------------------------------------- *)

(* A place w of the function field x0_function_field k n of X_0(n) over k (w *)
(* is its valuation subring, as in curve_place) is affine when it holds both *)
(* generators of the field, modular_jq k (j(q)) and laurent_qexpand k n      *)
(* (modular_jq k) (j(q^n)). That w is a place is the hypothesis curve_place  *)
(* (k,x0_function_field k n) (laurent_const k) w of the theorems.            *)
let IS_AFFINE_GEOM_PLACE = new_definition
 `is_affine_geom_place (k:A ring) (n:num) w <=>
    modular_jq k IN w /\ laurent_qexpand k n (modular_jq k) IN w`;;

(* w is rational (curve_place_degree ... = 1, as in FLT/curveresidue.ml),    *)
(* affine, and the value of j at w (curve_eval) is a supersingular           *)
(* j-invariant in characteristic q (ec_ssjset q k, FLT/ecsupersingj.ml).     *)
let IS_SUPERSINGULAR_PLACE = new_definition
 `is_supersingular_place q (n:num) (k:A ring) w <=>
    curve_place_degree (k,x0_function_field k n) (laurent_const k) w = 1 /\
    is_affine_geom_place k n w /\
    curve_eval (k,x0_function_field k n) (laurent_const k) w (modular_jq k)
    IN ec_ssjset q k`;;

(* The set of supersingular places of X_0(n) over k.                         *)
let SS_PLACES = new_definition
 `ss_places q (n:num) (k:A ring) =
    {w | curve_place (k,x0_function_field k n) (laurent_const k) w /\
         is_supersingular_place q n k w}`;;
