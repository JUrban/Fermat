(* ========================================================================= *)
(* Modularity lifting, the primes q = 1 mod p: THE SLICE MAP INTO THE TRACE  *)
(* ALGEBRA OF THE psi-QUOTIENT.                                              *)
(*                                                                           *)
(*   ML_IAX_SLICE   xv v = psi at sgv v is a p-th root of unity other than   *)
(*                  1, and the ring of slices over Tp without free variables *)
(*                  maps to the trace algebra by a homomorphism kap whose    *)
(*                  image holds the entries of rhoA at the tame generators   *)
(*                  sgv v and the Frobenius elements frv v, with the         *)
(*                  discriminant of the slice at v going to psi(w) times the *)
(*                  discriminant of rhoA(frv v)                              *)
(*                                                                           *)
(* It is MLXC_SLICE_COND of FLT/ml_q_psislice.ml with its two                *)
(* hypotheses on the Hecke ring TP of the psi-quotient taken from            *)
(* ML_IAX_TPRING of FLT/ml_q_psitrace.ml: the constants of TP are a          *)
(* ring homomorphism, and the diamonds at Tp are the scalars psi.            *)
(* NEEDS: the two files named, FLT/ml_q_psitrace.ml first (the files         *)
(* of its closure are then read under the numeral priorities of a load of    *)
(* that file alone, and FLT/ml_q_psislice.ml with the two files that         *)
(* it adds, FLT/tamepowers.ml and FLT/dsgalimage.ml, under those             *)
(* of a load of it alone).                                                   *)
(* ========================================================================= *)

let ml_q_psislice_top_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_q_psitrace.ml";;
type_invention_error := false;;
needs "FLT/ml_q_psislice.ml";;
type_invention_error := true;;

let ml_q_psislice_top_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

let ML_IAX_SLICE = prove
 (parse_term
   ("!" ^ mlxc_slice_binders ^ ". " ^ mlxc_slice_ant ^ " ==> " ^
    mlxc_slice_concl),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL MLXC_SLICE_COND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC_ALL ML_IAX_TPRING) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

the_interface := ml_q_psislice_top_saved_interface;;
type_invention_error := ml_q_psislice_top_saved_tie;;
