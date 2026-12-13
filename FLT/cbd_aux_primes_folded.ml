(* ========================================================================= *)
(* Langlands-Tunnell at 3: THE AUXILIARY PRIME IN THE VOCABULARY OF          *)
(* FLT/cbd_defs.ml. The statement AUX_SPLIT_PRIME: for a cyclic extension    *)
(* l/k of number fields (cbd_cyclic_extension of FLT/cbd_defs.ml) and a      *)
(* finite set s of primes of k there is a nonzero prime u of k outside s     *)
(* whose fibre in l has as many elements as the degree (u splits             *)
(* completely).                                                              *)
(*                                                                           *)
(* It is AUX_SPLIT_PRIME_GEN of FLT/cbd_aux_primes.ml, which is stated for   *)
(* number fields k, l and a homomorphism h and does not load                 *)
(* FLT/cbd_defs.ml, with the bundle cbd_cyclic_extension unfolded (the       *)
(* derivation that the header of that file gives).                           *)
(*                                                                           *)
(* Loading: FLT/cbd_defs.ml and FLT/cbd_aux_primes.ml. Numeral priorities    *)
(* are pinned for the text and the interface is restored at the end;         *)
(* type_invention_error is on for the text.                                  *)
(* ========================================================================= *)

let cbd_aux_primes_folded_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_aux_primes.ml";;
type_invention_error := true;;

let cbd_aux_primes_folded_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let AUX_SPLIT_PRIME = prove
 (`!(k:A ring) (l:B ring) h sg s.
        cbd_cyclic_extension (k,l) h sg /\ FINITE s
        ==> ?u. prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
                ~(u IN s) /\
                prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h`,
  REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC AUX_SPLIT_PRIME_GEN THEN ASM_REWRITE_TAC[]);;

the_interface := cbd_aux_primes_folded_saved_interface;;
type_invention_error := cbd_aux_primes_folded_saved_tie;;
