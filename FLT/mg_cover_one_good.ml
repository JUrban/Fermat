(* ========================================================================= *)
(* A GOOD REDUCTION IS A COVERING WITH ONE COMPONENT.                        *)
(*                                                                           *)
(* A regular prolongation (w,r) of a valuation ring v of an algebraically    *)
(* closed field k (with an absolute value abv whose unit ball is v) to the   *)
(* function field l of a curve, with residue curve fb of the same genus, and *)
(* a map pm from the places of l to the places of fb                         *)
(*  - that reduces divisors: for f in w with r f not 0 the image of the      *)
(*    divisor of f is the divisor of r f, and                                *)
(*  - that has a coordinate over every place y of fb: a function z of w,     *)
(*    regular at the places over y, whose residue has order 1 at y,          *)
(* is a covering with one component (curve_one_component_covering of         *)
(* FLT/mg_cover_one.ml) on all places of l: GOOD_REDUCTION_COVERING_ONE.     *)
(*                                                                           *)
(* This is CURVE_ONE_COMPONENT_COVERING_OF_DEGREE_LAW (FLT/                  *)
(* mg_cover_one_laws.ml) with the law on the fibres in the form of a map of  *)
(* divisors (REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM of FLT/                *)
(* curvegoodplace.ml). The map and its coordinates exist for a good          *)
(* reduction (GOOD_REDUCTION_PLACE_MAP), and every map that reduces divisors *)
(* has the coordinates when the classes of degree 0 are divisible            *)
(* (GOOD_REDUCTION_PLACE_MAP_LAWS).                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_one_good_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one_laws.ml";;
type_invention_error := false;;
needs "FLT/curvegoodplace.ml";;

let mg_cover_one_good_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_num();;
type_invention_error := true;;

let GOOD_REDUCTION_COVERING_ONE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r pm.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        finitely_generated_extension
         (subfield_generated fb (IMAGE s v),fb) I /\
        curve_genus (subfield_generated fb (IMAGE s v),fb) I =
        curve_genus (k,l) h /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm P)) /\
        (!f d y. f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag d P = curve_ord l P f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I y
                 ==> dest_frag (frag_extend (frag_of o pm) d) y =
                     curve_ord fb y (r f)) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> ?z. z IN w /\ curve_ord fb y (r z) = &1 /\
                     (!P. curve_place (k,l) h P /\ pm P = y ==> z IN P))
        ==> curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r)
              ({P | curve_place (k,l) h P},pm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_ONE_COMPONENT_COVERING_OF_DEGREE_LAW THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_one_good_saved_interface;;
type_invention_error := mg_cover_one_good_saved_tie;;
