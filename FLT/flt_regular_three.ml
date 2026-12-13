(* ========================================================================= *)
(* Fermat's Last Theorem for the exponent 3, from Kummer's theorem on        *)
(* regular primes.                                                           *)
(*                                                                           *)
(*   CYCLOTOMIC_FIELD_PID_3                                                  *)
(*     the ring of integers of Q(z), z of order 3 (the Eisenstein integers), *)
(*     is a principal ideal domain: in every model (k,z) of that field.      *)
(*   FLT_3_REGULAR                                                           *)
(*     x^3 + y^3 = z^3 in integers implies x = 0 or y = 0 or z = 0.          *)
(*                                                                           *)
(* The class number is one by the rule of FLT/cyclotomic_class.ml: for       *)
(* p = 3 the degree is 2 and the discriminant is -3, so the Hermite          *)
(* inequality 2^4 N^4 <= (4/3)^2 3^2 forces N <= 1 for the norm N of an      *)
(* ideal that represents a class, and no prime ideal is left to be examined. *)
(* So 3 is a regular prime, and FLT_CYCLOTOMIC_PID of                        *)
(* FLT/flt_regular.ml (Kummer's theorem for an odd prime p such that         *)
(* the integers of Q(zeta_p) are a principal ideal domain) applies, as it    *)
(* does there for 5, 7, 11 and 13.                                           *)
(* ========================================================================= *)

needs "FLT/cyclotomic_class.ml";;
needs "FLT/flt_regular.ml";;

let flt_regular_three_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Class number one for the cube roots of unity: Hermite bound 1, no prime   *)
(* to certify.                                                               *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_PID_3 = CYCLOTOMIC_PID_RULE 3 1 [];;

(* ------------------------------------------------------------------------- *)
(* Fermat's Last Theorem for the exponent 3.                                 *)
(* ------------------------------------------------------------------------- *)

let FLT_3_REGULAR = prove
 (`!x y z:int. x pow 3 + y pow 3 = z pow 3 ==> x = &0 \/ y = &0 \/ z = &0`,
  MATCH_MP_TAC FLT_CYCLOTOMIC_PID THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC PRIME_CONV; CONV_TAC NUM_REDUCE_CONV;
    MATCH_ACCEPT_TAC CYCLOTOMIC_FIELD_PID_3]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser.                                      *)
(* ------------------------------------------------------------------------- *)

the_interface := flt_regular_three_saved_interface;;
