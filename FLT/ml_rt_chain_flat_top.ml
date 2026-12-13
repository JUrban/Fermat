(* ========================================================================= *)
(* Modularity lifting: THE FLAT CHAIN of inserted primes on the side of the  *)
(* Hecke rings: three tools for the assembly of a chain from the theorems    *)
(* on its DATA, its minimal level, its rungs and its tie (witnesses for a    *)
(* list of existential quantifiers; a statement at given variables with its  *)
(* inputs assumed; the first occurrences of the terms of a list), and the    *)
(* files of the flat chain in one closure: the DATA (FLT/                    *)
(* ml_rt_chain_data.ml), the tie (FLT/ml_rt_chain_flat.ml, above the         *)
(* rungs of FLT/ml_rt_chain_rungs.ml) and the tools of the minimal           *)
(* level (FLT/ml_rt_chain_min.ml). The assembly, with the minimal level      *)
(* on rings of traces, is that of FLT/ml_rt_chain3_flat.ml.                  *)
(*                                                                           *)
(* No theorem and no constant in this file. It pins the numeral priorities   *)
(* after its needs lines and restores the interface at its end.              *)
(* ========================================================================= *)

(* Loading. The files do not pin their numeral priorities. The needs lines   *)
(* below stand in an order, and with calls of prioritize_<type> between      *)
(* them, such that a fresh load of this file reads every file of its closure *)
(* under the priorities of a fresh load of the needs line that brings it.    *)
(* The files that load this one read through it what is named at the lines.  *)

let ml_rt_chain_flat_top_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* CHAIN_DATA_FLAT.                                                          *)
needs "FLT/ml_rt_chain_data.ml";;
(* priorities for the next line: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
(* CHAIN_TIE_FLAT, mljf_flat_parts, mljf_tie_at, mljf_tie_tpl, mljf_chooses; *)
(* in its closure CHAIN_RUNGS_FLAT, mljr_rung_parts, mljr_data_vars,         *)
(* mljr_lams, mljr_frame_names (FLT/ml_rt_chain_rungs.ml),                   *)
(* ML_RUNG_SQ_TSIDE (FLT/ml_aut_rungsq_tside_step.ml), mlrsqt_var,           *)
(* mlrsqt_from_pool, mlrsqt_ty_th, mlrsqt_ty_x (FLT/                         *)
(* ml_aut_rungsq_tside.ml).                                                  *)
needs "FLT/ml_rt_chain_flat.ml";;
(* priorities for the next line: int, complex, real, num *)
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
(* The tools of the minimal level of a chain (mljm_weaken and others).       *)
needs "FLT/ml_rt_chain_min.ml";;

let ml_rt_chain_flat_top_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Tools: witnesses for a list of existential quantifiers; a statement at    *)
(* given variables with its inputs assumed; the first occurrences.           *)
(* ========================================================================= *)

(* |- ?vs. body from th = |- body at the witnesses ws. *)

let mljf_exists_list (vs:term list) (ws:term list) (body:term) (th:thm) =
  let rec go i th =
    if i < 0 then th else
    let pre = zip (fst(chop_list i ws)) (fst(chop_list i vs)) in
    let bi = vsubst pre (list_mk_exists(snd(chop_list (i + 1) vs),body)) in
    go (i - 1) (EXISTS (mk_exists(el i vs,bi),el i ws) th) in
  go (length vs - 1) th;;

(* th = |- c1 ==> .. ==> !vs. o1 ==> .. ==> stop ==> body: the closed        *)
(* antecedents c in front and the open ones o after the binders are assumed. *)
(* Result: |- stop ==> body at the variables vs, the list c, the list o.     *)

let mljf_enter (th:thm) (vs:term list) (stop:term) =
  let rec front th acc =
    if is_forall(concl th) then th,acc else
    let a = lhand(concl th) in
    front (MP th (ASSUME a)) (acc @ [a]) in
  let th1,cl = front th [] in
  let rec back th acc =
    let a = lhand(concl th) in
    if aconv a stop then th,acc
    else back (MP th (ASSUME a)) (acc @ [a]) in
  let th2,op = back (SPECL vs th1) [] in
  th2,cl,op;;

(* The first occurrences of the terms of a list, up to alpha. *)

let mljf_setify (l:term list) =
  rev(itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc)
             (rev l) []);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain_flat_top_saved_interface;;
type_invention_error := ml_rt_chain_flat_top_saved_tie;;
