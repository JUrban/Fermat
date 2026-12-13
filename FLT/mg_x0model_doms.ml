(* ========================================================================= *)
(* The chart domains of X_0(N q) at a prime q not dividing N over the places *)
(* of the residue curve that the square of Frobenius fixes: two definitions. *)
(*                                                                           *)
(* The charts of a model have the places of strict type as their domains.    *)
(* Over a place of the residue curve that is fixed by the square of          *)
(* Frobenius and is not supersingular the two reductions of a place do not   *)
(* tell its chart: over an affine one the places where the modular unit      *)
(* Delta(z)/Delta(q z) has a value that is a unit of v belong to the first   *)
(* chart and the others to the second; over a cusp the places of the         *)
(* infinity side belong to the first chart and those of the zero side to     *)
(* the second.                                                               *)
(*                                                                           *)
(*  x0nq_fixed_dom_fst k k0 hq N q v red sp Ws                               *)
(*  x0nq_fixed_dom_snd k k0 hq N q v red sp Ws                               *)
(*     the places of level N q that are added to the first (second) chart,   *)
(*     for a place specialization sp and the set Ws of the nodes.            *)
(*                                                                           *)
(* The needs lines: FLT/mg_x0model_defs.ml (prolong_tuple_is_infty_side      *)
(* and prolong_tuple_is_zero_side; it brings place_spec_reduce_fst, _snd,    *)
(* is_affine_geom_place, frob_on_places_geom_level) and                      *)
(* FLT/modcurve_unitseries.ml (modular_unit_series), which is read           *)
(* under the numeral priorities of its own fresh load (the four calls before *)
(* its line). The two definitions are read with the natural numbers first.   *)
(* At its end the file gives back the interface that it finds after its      *)
(* first needs line and the type invention flag as it finds it.              *)
(* ========================================================================= *)

let mg_x0model_doms_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
let mg_x0model_doms_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;

prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The new parts of the two domains.                                         *)
(* ------------------------------------------------------------------------- *)

(* The places W of level N q that are added to the first chart: the first    *)
(* reduction of W is fixed by the square of Frobenius and not in Ws, and     *)
(* either it is affine and the modular unit has at W a value that is a unit  *)
(* of v, or it is a cusp and W is on the infinity side.                      *)
let x0nq_fixed_dom_fst = new_definition
 `x0nq_fixed_dom_fst (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    sp Ws =
    {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         curve_place (k,x0_function_field k N) (laurent_const k)
                     (place_spec_reduce_fst k0 hq N q sp W) /\
         frob_on_places_geom_level k q N
          (frob_on_places_geom_level k q N
            (place_spec_reduce_fst k0 hq N q sp W)) =
         place_spec_reduce_fst k0 hq N q sp W /\
         ~(place_spec_reduce_fst k0 hq N q sp W IN Ws) /\
         (if is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)
          then ring_inv k0
                (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) W
                   (laurent_coeffmap (rational_field,k0) hq
                      (modular_unit_series q))) IN v
          else prolong_tuple_is_infty_side k k0 hq N q v red W)}`;;

(* The places that are added to the second chart: the same with the second   *)
(* reduction; over an affine place the value of the modular unit is not a    *)
(* unit of v, over a cusp W is on the zero side.                             *)
let x0nq_fixed_dom_snd = new_definition
 `x0nq_fixed_dom_snd (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    sp Ws =
    {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         curve_place (k,x0_function_field k N) (laurent_const k)
                     (place_spec_reduce_snd k0 hq N q sp W) /\
         frob_on_places_geom_level k q N
          (frob_on_places_geom_level k q N
            (place_spec_reduce_snd k0 hq N q sp W)) =
         place_spec_reduce_snd k0 hq N q sp W /\
         ~(place_spec_reduce_snd k0 hq N q sp W IN Ws) /\
         (if is_affine_geom_place k N (place_spec_reduce_snd k0 hq N q sp W)
          then ~(ring_inv k0
                  (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W
                     (laurent_coeffmap (rational_field,k0) hq
                        (modular_unit_series q))) IN v)
          else prolong_tuple_is_zero_side k k0 hq N q v red W)}`;;

type_invention_error := mg_x0model_doms_saved_tie;;
the_interface := mg_x0model_doms_saved_interface;;
