(* ========================================================================= *)
(* The base of the Elliptic development.                                     *)
(*                                                                           *)
(* Each file's first code line loads this file, with the needs lines         *)
(* Library/fieldtheory.ml, EC/misc.ml, EC/weierstrass.ml, Library/floor.ml,  *)
(* ANT/make.ml and FLT/galrep.ml, loaded with type_invention_error off and   *)
(* the flag restored. It also loads Library/rational_field.ml                *)
(* (rational_field and its six theorems, the alias                           *)
(* FINITE_FIELD_POW_CARD_EXP_ELEMENT, and the bridges                        *)
(* NUMBER_FIELD_RATIONAL_FIELD_COMPAT and                                    *)
(* RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT), and, as explicit needs lines,    *)
(* files which the closure above already holds: Library/group_cohomology.ml, *)
(* Multivariate/transcendentals.ml, Library/integer.ml,                      *)
(* Library/primitive.ml, Library/multiplicative.ml, ANT/classgroup_group.ml, *)
(* ANT/infinite_places.ml, ANT/minkowski_theory.ml and                       *)
(* ANT/valuation_rank_one.ml.                                                *)
(*                                                                           *)
(* Each file's body runs under prioritize_real() and type_invention_error := *)
(* true, set after the file's top block of loads and restored at its end     *)
(* with the caller's interface and flag saved before, with prioritize_num()  *)
(* just before prioritize_real(), so that symbols without a real instance    *)
(* (divides, coprime, gcd) take num whatever the caller's priority.          *)
(*                                                                           *)
(* LAYERING. Elliptic/ is a tree directory that depends on work files: this  *)
(* file and 14 others load work files by absolute path (ecaddaffine.ml       *)
(* (ellpoints), ecaddlocal.ml (fibreproducts), ecdensity.ml                  *)
(* (discriminant_bound, galrepfrob), ecdivisor.ml (laurentfield),            *)
(* ecflatadic.ml (galrepflatcond), ecflatgood.ml (flatcoords), ecgalcond.ml  *)
(* (galrepcond), ecgalrep.ml (galrep), ecindextwo.ml (galrepindex2),         *)
(* eclocalglobal.ml (localfield_l2g), ecoddtame.ml (complexconj),            *)
(* ectateeval.ml (localfield_tate), ectateexpl.ml (ectateshape), hasse.ml    *)
(* (laurentfield)).                                                          *)
(* ========================================================================= *)

let elliptic_base_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/make.ml";;
needs "FLT/galrep.ml";;
needs "Library/rational_field.ml";;
needs "Library/group_cohomology.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;
needs "Library/multiplicative.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := elliptic_base_tie;;
