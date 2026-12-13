(* ========================================================================= *)
(* Archimedean occurrence in a class: a genuine smooth cuspidal realization  *)
(* (a smooth cuspidal realization whose function is continuous on GL2 of     *)
(* the adeles), and the predicate that some complex Hecke eigensystem        *)
(* agreeing with (N,a,b) away from a finite set of primes has a genuine      *)
(* smooth cuspidal realization at the production pins whose function has a   *)
(* given property P.                                                         *)
(*                                                                           *)
(* Two new definitions: is_genuine_cusp_realization_at and                   *)
(* arch_occurs_in_class_of (its box basis is picked by the HOL choice        *)
(* operator @, see its box). No theorems.                                    *)
(* No overloads, no infix or priority changes.                               *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/productionpins.ml";;

(* ------------------------------------------------------------------------- *)
(* A genuine smooth cuspidal realization: a smooth cuspidal realization      *)
(* (f,xi,s) at the pins whose function f is continuous on GL2 of the adeles. *)
(* ------------------------------------------------------------------------- *)

let is_genuine_cusp_realization_at = new_definition
 `is_genuine_cusp_realization_at (k:A ring) pins theta (f,xi,s) <=>
        smooth_cusp_realization_at k pins theta (f,xi,s) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f`;;

(* ------------------------------------------------------------------------- *)
(* The class of (N,a,b) archimedean-realizes P: some complex eigensystem     *)
(* agreeing with (N,a,b) away from a finite set of primes has a genuine      *)
(* smooth cuspidal realization f of its raw central normalization at the     *)
(* production pins of d (level one meet the finite-adelic part, the Hecke    *)
(* generators, the adelic box of a Z-basis of the integers picked by choice) *)
(* with P f.                                                                 *)
(* ------------------------------------------------------------------------- *)

let arch_occurs_in_class_of = new_definition
 `arch_occurs_in_class_of (k:A ring) d
        (N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex) P <=>
        ?N' a' b'.
          hecke_eigensystem k complex_ring (N',a',b') /\
          agrees_away_from_finite k (N',a',b') (N,a,b) /\
          ?f xi s.
            is_genuine_cusp_realization_at k
              (production_pins_of k d
                 (\J. adelic_level_one k J INTER finite_adelic_gl_subgroup k)
                 (hecke_generator k)
                 (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree
                              (subfield_generated k {},k) I) w)))
              (to_raw_central k (N',a',b')) (f,xi,s) /\
            P f`;;
