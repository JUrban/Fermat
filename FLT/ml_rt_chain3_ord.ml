(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE HECKE SIDE OF THE R = T        *)
(* THEOREM WITH TWO KINDS OF RUNGS FOR A CURVE MULTIPLICATIVE AT p, the      *)
(* ordinary case, in the folded vocabulary and with the Taylor-Wiles datum   *)
(* in Hecke form.                                                            *)
(*                                                                           *)
(* THE FRAME (mlc5_ord_frame of FLT/ml_rt_chain2_ord.ml): a semistable       *)
(* curve bad at p with irreducible p-torsion and its squarefree minimal      *)
(* level N0 prime to p, the residual representation r, ordinary at p, the    *)
(* set Smin, the chains qi and tl of the bad primes with unramified          *)
(* p-torsion, the scalars zl j of the lines of r at the tl j, the            *)
(* coefficient ring l; and ONE CLAUSE MORE: p^2 does not divide the order of *)
(* the image of r.                                                           *)
(*                                                                           *)
(* MAIN STATEMENT. ML_LIFT3_HECKE_OLD: under the frame there are the Hecke   *)
(* objects of the two chains, the objects Tho, hTo, pTo, rTo, Fro, piTo,     *)
(* Moo, eTo, Bo, im, jm, dl, P0, alpha, sg of the level at p, scalars zlp on *)
(* the primes with zlp (tl j) = zl j and a number rr such that the clauses   *)
(* of the two chains hold as for a curve good at p (ML_LIFT3_GOOD_HECKE of   *)
(* FLT/ml_rt_chain3_flat.ml: the generators for test rings of two            *)
(* types, the Taylor-Wiles datum, the levels and rungs of the two chains at  *)
(* the condition "flat" at p, the junction), and above the top of the second *)
(* chain: its point with its pairing in the weak sense; the level at p is a  *)
(* Hecke datum of the type (Smin,{qi j | j < ni},{tl j | j < nl},zlp,2)      *)
(* ("ordinary" at p) with a point and its pairing; the link of the two       *)
(* levels with the constant alpha ^ 2 - 1; equal traces of the two points;   *)
(* the frame P0 of the point at the place M p, with sg in the decomposition  *)
(* group acting by alpha modulo the line; and the strong tie at the level at *)
(* p. These are the antecedents on the Hecke side of the R = T theorem on    *)
(* rings of traces with the rung at p, in its letters, and the tie.          *)
(*                                                                           *)
(* HOW THE PROOF GOES: as for a curve good at p. The chain of inserted       *)
(* primes with the Taylor-Wiles datum at its minimal level (CHAIN3_ORD: the  *)
(* data of CHAIN_DATA_ORD, the minimal level CHAIN3_MIN_ORD, the rungs       *)
(* CHAIN_RUNGS_ORD); on it the derivations of the two chains, of the level   *)
(* at p, of the rung at p and of the strong tie as they stand in             *)
(* FLT/ml_rt_chain2_data.ml and the files above it; then the clauses at      *)
(* the witnesses in their normal forms, the fifty-five clauses of the rung   *)
(* at p among them.                                                          *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain3_ord_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The derivations of the level at p, of the rung at p and of the tie        *)
(* (mlc6_levelp_derive, mlc6_rungp_derive, mlc6_tie_derive), the witnesses   *)
(* (mlc6_witnesses, mlc6_tie_tm), the frames (mljd_ord_frame, mlc5_ord_vars, *)
(* mlc5_ord_frame), CHAIN_DATA_ORD, CHAIN_RUNGS_ORD, mljr_ord_stm.           *)
needs "FLT/ml_rt_chain2_ord_top.ml";;
type_invention_error := false;;
(* mlc7_chain_derive, mlc7_chains_derive, mlc7_targets; in its closure       *)
(* CHAIN3_MIN_ORD, mlc7_min_ord_stm (FLT/ml_rt_chain3_min.ml), the           *)
(* rules and the clauses of FLT/ml_rt_chain3_fold.ml.                        *)
needs "FLT/ml_rt_chain3_flat.ml";;
type_invention_error := true;;

let ml_rt_chain3_ord_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. The chain of inserted primes with the Taylor-Wiles datum, the  *)
(* two chains on it, the level at p and the rung at p.                       *)
(* ========================================================================= *)

let CHAIN3_ORD =
  mlc7_chain_derive (snd mljr_ord_stm) (mlc7_targets mlc7_min_ord_stm)
    CHAIN_DATA_ORD CHAIN3_MIN_ORD CHAIN_RUNGS_ORD;;

let CHAIN3_DATA_ORD =
  mlc2_chain2_data CHAIN3_ORD mljd_ord_frame mlc5_ord_vars mlc5_ord_frame;;

let CHAIN3_LEVELS_ORD =
  mlc2_levels_derive CHAIN3_DATA_ORD mljd_ord_frame mlc5_ord_vars
                     mlc5_ord_frame;;

let CHAIN3_JUNCTION_ORD =
  mlc2_junction_derive CHAIN3_LEVELS_ORD mlc5_ord_vars mlc5_ord_frame;;

let CHAIN3_POINTS_ORD =
  mlc3_points_derive CHAIN3_JUNCTION_ORD mlc5_ord_vars mlc5_ord_frame;;

let CHAIN3_RUNGS_ORD =
  mlc3_rungs_derive CHAIN3_POINTS_ORD mljd_ord_frame mlc5_ord_vars
                    mlc5_ord_frame;;

let CHAIN3_LEVELP_ORD =
  mlc6_levelp_derive CHAIN3_RUNGS_ORD mljd_ord_frame mlc5_ord_vars
                     mlc5_ord_frame;;

let CHAIN3_RUNGP_ORD =
  mlc6_rungp_derive CHAIN3_LEVELP_ORD mljd_ord_frame mlc5_ord_vars
                    mlc5_ord_frame;;

let CHAIN3_TIE_ORD =
  mlc6_tie_derive CHAIN3_RUNGP_ORD mljd_ord_frame mlc5_ord_vars
                  mlc5_ord_frame;;

(* ========================================================================= *)
(* Section 2. The statement and its derivation. The theorem on the rung at p *)
(* with the strong tie has, before the tie, the fifty-five clauses of the    *)
(* rung at p; the witnesses of the level at p are read off them              *)
(* (mlc6_witnesses). The five clauses of the level at p in the folded        *)
(* vocabulary (mlc7_ord_clauses) are found among the fifty-five in their     *)
(* beta normal forms, the type of the level written on the indices           *)
(* (MLC7_TYPE_TOP).                                                          *)
(* ========================================================================= *)

(* The fifty-five clauses of the rung at p among the conjuncts of the        *)
(* theorem with the tie.                                                     *)

let mlc7_rungp_clauses (dths:thm list) =
  let n = length dths in
  map (fun i -> el i dths) ((n - 56)--(n - 2));;

(* The clauses of the level at p at the witnesses. *)

let mlc7_ord_proofs (fvs:term list) (dths:thm list) (f2:thm list)
                    (zth:thm) (tms:term list) =
  let fv = mlrsqt_var fvs in
  let tyT = MP (ISPECL
    [fv "qb"; fv "k"; fv "r"; fv "p"; fv "Smin"; fv "qi"; `ni:num`;
     fv "tl"; `nl:num`; fv "zl"; mlc7_zlp] MLC7_TYPE_TOP) zth in
  let nfT = mlc7_nf [tyT] mlc3_beta in
  let pool = map (CONV_RULE mlc3_beta) (mlc7_rungp_clauses dths) @ f2 in
  map (mlc7_via nfT (mlc7_from pool)) tms;;

(* ------------------------------------------------------------------------- *)
(* ML_LIFT3_HECKE_OLD. THE HECKE SIDE OF THE R = T THEOREM ON RINGS OF       *)
(* TRACES WITH TWO KINDS OF RUNGS AND THE RUNG AT p FOR A CURVE              *)
(* MULTIPLICATIVE AT p, with the strong tie at the level at p.               *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT3_HECKE_OLD =
  mlc7_chains_derive CHAIN3_TIE_ORD mlc5_ord_vars mlc5_ord_frame
    (fun evs dths -> mlc6_witnesses evs (mlc7_rungp_clauses dths)) 2
    mlc7_ord_clauses (mlc7_ord_proofs mlc5_ord_vars) mlc6_tie_tm
    (fun dths tm -> mlc3_via mlc3_beta mlc3_beta (last dths) tm);;

the_interface := ml_rt_chain3_ord_saved_interface;;
type_invention_error := ml_rt_chain3_ord_saved_tie;;
