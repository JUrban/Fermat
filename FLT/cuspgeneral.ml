(* ========================================================================= *)
(* The general cuspidality notion for Z[sqrt -2]-valued Hecke eigensystems:  *)
(* the Iwasawa section of GL2(R) over the upper half plane, holomorphy at    *)
(* an infinite place, the holomorphic weight-one genuine cuspidal            *)
(* realization of a complex eigensystem at EVERY general production pins     *)
(* (as in cusprealization.ml), the general cusp notion (that realization     *)
(* for the image under lt_iota, and the chi_neg_three Hecke values away      *)
(* from a finite set of primes), and its arithmetic genuine cuspidal         *)
(* realizability. Four definitions and one corollary.                        *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/cusprealization.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/ltgalois.ml";;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa section z |-> [Im z, Re z; 0, 1] of GL2(R), meant for z in    *)
(* the upper half plane.                                                     *)
(* ------------------------------------------------------------------------- *)

let iwasawa_section_gl = new_definition
 `iwasawa_section_gl (z:complex) =
        (ring_mat2 (Im z) (Re z) (&0) (&1):real^2^2)`;;
