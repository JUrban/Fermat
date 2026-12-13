(* ========================================================================= *)
(* The reduction modulo l of the Jacobian of the modular curve of level N,   *)
(* l a prime that does not divide N: the one definition and its needs lines. *)
(*                                                                           *)
(* jzero_reduction_modl k h N l (v,m) red: red is a reduction map of the     *)
(* Jacobian J_0(N) at the place (v,m) of k over the prime l, a predicate     *)
(* with its laws (the manner of jzero_good_reduction_specialization,         *)
(* FLT/mazurdoor.ml). k is an algebraic closure of the rationals             *)
(* through h, jzero k h N the Jacobian (FLT/jzerohecke.ml), the target       *)
(* is jzero_c of the residue field of the place (FLT/jzerofrobmodl.ml).      *)
(* The laws, one conjunct each:                                              *)
(*   a homomorphism of groups                                                *)
(*   surjective                                                              *)
(*   the same on x and on tau x, tau in the inertia group of the place       *)
(*   a Frobenius element at the place goes to the Frobenius pushforward      *)
(*   the Hecke operator at l goes to F_* + F^* (hecke_operator_modl)         *)
(*   injective on the points of an order prime to l                          *)
(*                                                                           *)
(* The tree has no constant for a reduction map. The laws do not determine a *)
(* map, so the statements that speak of a reduction together with other data *)
(* assert that there is a map red with jzero_reduction_modl .. red and the   *)
(* rest. The existence of such a map at every place over a prime l that does *)
(* not divide N is a statement of its own, which is not proved in this file. *)
(*                                                                           *)
(* Nothing is proved in this file.                                           *)
(*                                                                           *)
(* Loading. The needs lines bring the constants of all the statements that   *)
(* read it: FLT/ml_inputs_transport.ml (the transport lemmas MLTT_..         *)
(* along an injection of types, and through them the                         *)
(* notions of Galois representations and of newforms), jzerohecke.ml and     *)
(* jzerofrobmodl.ml (jzero, hecke_operator_along, jzero_c and the operators  *)
(* in characteristic l), flatrep.ml (flat_galois_module, galois_rep_flat_at, *)
(* rat_localized_at), curvetatepair.ml (tate_module), mf_heckealgebra.ml     *)
(* (gamma0_hecke_algebra), relgrouplaw.ml, schememorphisms.ml and            *)
(* smoothmorphisms.ml (the notions of the relative Jacobian).                *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file, which is read under prioritize_num; the interface and the flag *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_pa_defs_saved_tie = !type_invention_error;;
(* The order of the needs lines and the calls of prioritize between them are *)
(* chosen so that in a fresh load every file starts under the order of the   *)
(* numeral priorities under which a fresh load of the first of these lines   *)
(* that reads it starts it (the complex numbers last where that load has     *)
(* none yet): FLT/jzerofrobmodl.ml comes first (FLT/jzerohecke.ml            *)
(* and mf_heckealgebra.ml are among the files that it reads), then           *)
(* ml_inputs_transport.ml, flatrep.ml, curvetatepair.ml, relgrouplaw.ml      *)
(* (schememorphisms.ml among its files) and smoothmorphisms.ml.              *)
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs_transport.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/flatrep.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/fibreproducts.ml";;
needs "FLT/exterior.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := mg_pa_defs_saved_tie;;

let mg_pa_defs_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The reduction of J_0(N) at a place over l as a predicate, with the laws   *)
(* listed in the header. The Galois action on the classes is the image under *)
(* frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)), as in          *)
(* FLT/jzerohecke.ml; the residue field of the place is quotient_ring        *)
(* (subring_generated k v) m.                                                *)
(* ------------------------------------------------------------------------- *)

let jzero_reduction_modl = new_definition
 `jzero_reduction_modl (k:B ring) (h:real->B) N l (v,m) red <=>
    group_homomorphism
     (jzero k h N,
      jzero_c (quotient_ring (subring_generated k v) m) N) red /\
    (!y. y IN group_carrier
               (jzero_c (quotient_ring (subring_generated k v) m) N)
         ==> ?x. x IN group_carrier(jzero k h N) /\ red x = y) /\
    (!sg x. sg IN group_carrier
                   (inertia_group(rational_field,k) h
                      (subring_generated k v) m) /\
            x IN group_carrier(jzero k h N)
            ==> red (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                red x) /\
    (!sg x. is_frobenius_at (rational_field,k) h (v,m) l sg /\
            x IN group_carrier(jzero k h N)
            ==> red (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                frobenius_pushforward_modl
                 (quotient_ring (subring_generated k v) m) N l (red x)) /\
    (!x. x IN group_carrier(jzero k h N)
         ==> red (hecke_operator_along k h N l x) =
             hecke_operator_modl
              (quotient_ring (subring_generated k v) m) N l (red x)) /\
    (!n x. ~(l divides n) /\ x IN group_carrier(jzero k h N) /\
           group_pow (jzero k h N) x n = group_id(jzero k h N) /\
           red x =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> x = group_id(jzero k h N))`;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_pa_defs_saved_interface;;
type_invention_error := mg_pa_defs_saved_tie;;
