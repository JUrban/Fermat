(* ========================================================================= *)
(* THE MODULAR CURVE X_0(N q) AT A PRIME q NOT DIVIDING N AS A COVERING BY   *)
(* TWO CHARTS.                                                               *)
(*                                                                           *)
(* Over an algebraically closed field k0 algebraic over the rationals, with  *)
(* a valuation ring v over q, residue field (k,red) and an absolute value    *)
(* abv with unit ball v, the function field of X_0(N q) over k0 has a        *)
(* covering by two component charts and annuli in the sense of               *)
(* curve_two_component_covering (FLT/mg_cover_defs.ml):                      *)
(*  - the residue curve of both charts is the function field of X_0(N) over  *)
(*    k, with constants through red;                                         *)
(*  - the charts are the two prolongations (w1,iota o r1), (w2,iota o r2) of *)
(*    a prolongation tuple that is a model with its laws;                    *)
(*  - the nodes of both charts are the supersingular places of X_0(N) over   *)
(*    k; they are enumerated by xs, and the crossing e joins xs e on the     *)
(*    first chart with its image under Frobenius on the second;              *)
(*  - the annulus e is the set of the places whose first reduction is xs e,  *)
(*    and its width in units of q is place_width_char k q N (xs e);          *)
(*  - the unit of measure is pv = q.                                         *)
(* X0NQ_COVERING_EXPLICIT has the domains of the two charts written out     *)
(* (the places of strict first or second kind together with the sets         *)
(* x0nq_fixed_dom_fst, _snd of FLT/mg_x0model_fullcharts.ml) and the         *)
(* two reductions as place maps on the whole domains: what a statement on    *)
(* inertia, on Frobenius or on a Hecke correspondence has to speak of.       *)
(* X0NQ_TWO_COMPONENT_COVERING asserts the domains and place maps by         *)
(* existence. Both are proved from the model (X0NQ_EXISTS_MODEL of           *)
(* FLT/mg_x0model_end.ml), the pair of annuli over a supersingular           *)
(* place (X0NQ_COVER_ANNULUS_OF_CROSSING of                                  *)
(* FLT/mg_x0node_crossing_cover.ml), the charts at every place with          *)
(* these domains (X0NQ_FULL_CHARTS_EXPLICIT of                               *)
(* FLT/mg_x0model_cusps.ml), Frobenius twice on a supersingular place        *)
(* (X0_SS_PLACES_FROB_SQ_FIXED of FLT/mg_x0ss_cards.ml), the                 *)
(* supersingular places are not empty (SS_PLACES_NONEMPTY of                 *)
(* FLT/mg_genus_ssplaces.ml) and the genus equation                          *)
(* (GENUS_MODULAR_FUNCTION_FIELD_BAR_MUL_ADD_ONE_EQ_OF_SS_PLACES of          *)
(* FLT/mg_genus_equation.ml).                                                *)
(*                                                                           *)
(* How the proof goes. The residue field k is algebraically closed of        *)
(* characteristic q, and the residue curve is a curve over the image of its  *)
(* constants whose genus there is the genus over k (X0NQ_COVER_RESIDUE_FIELD *)
(* and X0NQ_COVER_RESIDUE_CURVE of FLT/mg_x0model_cover_base.ml). Over       *)
(* a supersingular place w the places of neither strict kind are an annulus  *)
(* for two parameters, with a modulus that is a unit times q^n, n the width  *)
(* of w, attached to the first chart at w and to the second at the Frobenius *)
(* image of w for every set of nodes that holds the node                     *)
(* (X0NQ_COVER_ANNULUS_OF_CROSSING). The supersingular places are            *)
(* enumerated, Frobenius permutes them, and the clauses of the covering are  *)
(* put together.                                                             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let mg_x0model_cover_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of        *)
(* glued curves use the name places as a variable and must be read before    *)
(* ANT/number_field_places.ml, which the files of the model bring.           *)
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_end.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_fullcharts.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
(* Priorities and flag as mg_x0model_heightone_unit.ml set them here. *)
let mg_x0model_cover_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "Library/agm.ml";;
(* Priorities and flag as mg_x0model_heightone_unit.ml set them here. *)
type_invention_error := mg_x0model_cover_saved_tie_1;;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_heightone_gauss.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_crossing_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_ssplaces.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_equation.ml";;
(* The homes of the theorems of the tree that the proofs cite, each file     *)
(* read under the numeral priorities of its own fresh load.                  *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvegoodred.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "100/green.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/curveannulusabv.ml";;
type_invention_error := false;;
needs "FLT/ssplacesfinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := true;;

let mg_x0model_cover_saved_interface = !the_interface;;
prioritize_num();;

(* Instantiation by the names of the variables of the goal: an argument is   *)
(* a variable of the goal or of its assumptions, given by its name, a        *)
(* constant applied to such arguments, or a term given as it is.             *)

type mg_x8_arg = Xv of string | Xf of string * mg_x8_arg list | Xt of term;;

let mg_x8_term ((asl,w):goal) =
  let fvs = freesl (w::map (concl o snd) asl) in
  let var s = try find (fun x -> fst(dest_var x) = s) fvs
              with Failure _ -> failwith("mg_x8_term: no variable " ^ s) in
  let rec tm a =
    match a with
      Xv s -> var s
    | Xf(c,l) -> list_mk_icomb c (map tm l)
    | Xt t -> t in
  tm;;

let (MG_X8_SPECL_TAC:mg_x8_arg list -> thm -> tactic) =
  fun l th gl -> MP_TAC(ISPECL (map (mg_x8_term gl) l) th) gl;;

(* ------------------------------------------------------------------------- *)
(* The same with the domains and the place maps asserted to exist: every     *)
(* place of strict first (second) kind lies in the first (second) domain,    *)
(* where the place map is the first (second) reduction.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_cover_saved_interface;;
type_invention_error := mg_x0model_cover_saved_tie;;
