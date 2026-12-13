(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE FRAME OF THE CHAIN WITH TWO *)
(* KINDS OF RUNGS FOR A CURVE MULTIPLICATIVE AT p, below the rung at p.      *)
(*                                                                           *)
(* The curve is semistable, bad at p, with irreducible p-torsion; its        *)
(* minimal level N0 is squarefree and prime to p. As for a curve good at p,  *)
(* the primes qi j (bad, with unramified p-torsion, 1 modulo p) are inserted *)
(* with their squares above N0 and then the primes tl j (bad, with           *)
(* unramified p-torsion, not 1 modulo p) once: the levels NI kk and NL jx of *)
(* FLT/ml_rt_chain2_data.ml. All these levels are prime to p; the rung       *)
(* at p stands above the top level NL 0 and is not in this file.             *)
(*                                                                           *)
(* THE FRAME (mlc5_ord_vars, mlc5_ord_frame): the antecedents 1 to 29, 31 to *)
(* 36, 38 to 43 and 64 to 67 of ML_RT_TOP2_ORD (the R = T theorem on         *)
(* universal deformation rings whose statement is the term                   *)
(* ml_rt_top2_ord_text of FLT/ml_rt_chain2_texts.ml), the curve, the         *)
(* link of the residual representation with the p-torsion, the set Smin, the *)
(* two chains and the coefficient ring.                                      *)
(*                                                                           *)
(* The derivations of FLT/ml_rt_chain2_data.ml, ml_rt_chain2_rungs.ml,       *)
(* ml_rt_chain2_point.ml and ml_rt_chain2_linerungs.ml take the theorem on   *)
(* the chain of inserted primes and its frame as arguments: at this frame    *)
(* they give the DATA of the two chains, the clauses on the levels of the    *)
(* line chain, the junction, the points of the image rings and the rungs of  *)
(* line type for a curve multiplicative at p (FLT/ml_rt_chain3_ord.ml).      *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_ord_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The terms of the line chain (mlc2_frame_of); in its closure               *)
(* mljr_curve_mult (FLT/ml_rt_chain_rungs.ml), the term                      *)
(* ml_rt_top2_ord_text (FLT/ml_rt_chain2_texts.ml) and the derivations       *)
(* named above.                                                              *)
needs "FLT/ml_rt_chain2_linerungs.ml";;
type_invention_error := false;;
(* For the order of loading only (the text cites no name of this file): the  *)
(* files of its closure are read here.                                       *)
needs "FLT/ml_p_sqsub.ml";;
needs "FLT/ml_p_refine_upper.ml";;
needs "FLT/ml_p_refine_occ.ml";;

let ml_rt_chain2_ord_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The variables and the frame of the two chains for a curve multiplicative  *)
(* at p.                                                                     *)

let mlc5_ord_vars,mlc5_ord_frame =
  mlc2_frame_of ml_rt_top2_ord_text
    ((1--29) @ (31--36) @ (38--43) @ (64--67)) mljr_curve_mult;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_ord_saved_interface;;
type_invention_error := ml_rt_chain2_ord_saved_tie;;
