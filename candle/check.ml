(* ========================================================================= *)
(* Fermat's Last Theorem on Candle: load the proof and print the theorem,    *)
(* its hypotheses and the axioms that the session holds (check.ml of the     *)
(* root directory, for Candle, which has no Printf).                         *)
(*                                                                           *)
(* After candle/setup.sh CANDLE_ROOT, start Candle in CANDLE_ROOT and say    *)
(*                                                                           *)
(*   loads "fm/candle/check.ml";;                                            *)
(* ========================================================================= *)

loads "fm/candle/make.ml";;

loads "fm/candle/check_results.ml";;
