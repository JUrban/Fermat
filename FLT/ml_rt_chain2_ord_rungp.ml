(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CHAIN WITH TWO KINDS OF     *)
(* RUNGS FOR A CURVE MULTIPLICATIVE AT p: THE LEVEL AT p AND THE RUNG AT p.  *)
(*                                                                           *)
(* The chain of FLT/ml_rt_chain2_ord.ml: above the minimal level N0          *)
(* (squarefree, prime to p) the primes qi j are inserted with their squares  *)
(* and the primes tl j once; its top level NL 0 is prime to p. Here the      *)
(* prime p is inserted once above NL 0: the level NL 0 * p with its data     *)
(* (the letters of the rung of line type with a prime: thetabar', theta',    *)
(* the corner realization eT', bT', n', es', ms', i0', pik', e', the         *)
(* representation rT', the image ring Ti' with sT', eI', pTi', its point     *)
(* piTi') and the elements tq, a of the local Hecke algebra of NL 0.         *)
(*                                                                           *)
(* THE STATEMENTS that the two rules of this file give, each the statement   *)
(* before it with letters and conjuncts added (the theorem on the rungs of   *)
(* line type is the first):                                                  *)
(*  mlc6_levelp_derive  the data of the level NL 0 * p (MLC6_LEVEL_P of      *)
(*                      FLT/ml_rt_chain2_ordp.ml at the letters of the       *)
(*                      level NL 0) and the point of its image ring with the *)
(*                      eigenvalues of the point piTL 0 (MLC6_POINT_P);      *)
(*  mlc6_rungp_derive   the fifty-five clauses of the rung at p between the  *)
(*                      levels NL 0 and NL 0 * p (ML_RUNG_LN_TSIDE_P_LINE of *)
(*                      FLT/ml_aut_rungln_pline.ml), with the maps ioP,      *)
(*                      joP, the matrix PlP and the element sgP of the       *)
(*                      decomposition group at p.                            *)
(*                                                                           *)
(* How the proofs go. By rules, from the conjuncts of the theorem on the     *)
(* rungs of line type. The hypotheses of the two theorems on the level N p   *)
(* at the letters of the index 0 are conjuncts of the DATA, the clauses on   *)
(* the level and on the point of the index 0, and facts of the frame; the    *)
(* traces of r and the residues of the eigenform are written at the system   *)
(* of NL 0, which is the system of the junction outside the set of primes.   *)
(* The hypotheses of the rung at p beyond the two levels: the frame (p is in *)
(* Smin, r is ordinary at p), the arithmetic of NL 0 (MLC3_LINE_FRAME_       *)
(* PRIMES, MLC3_LINE_FRAME_ONCE), the primes tl i at the level NL 0 * p.     *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_ord_rungp_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* mlc5_ord_vars, mlc5_ord_frame; in its closure the terms                   *)
(* and rules of the line chain, mljd_ord_frame (FLT/                         *)
(* ml_rt_chain_data.ml), MLC3_LINE_IN_LT, MLC3_LINE_FRAME_PRIMES,            *)
(* MLC3_LINE_FRAME_ONCE (FLT/ml_rt_chain2_linerungs.ml).                     *)
needs "FLT/ml_rt_chain2_ord.ml";;
type_invention_error := false;;
(* mlc5_top_levels.                                                          *)
needs "FLT/ml_rt_chain2_tie.ml";;
type_invention_error := false;;
(* MLC6_LEVEL_P, MLC6_POINT_P, the terms of the level N p.                   *)
needs "FLT/ml_rt_chain2_ordp.ml";;
type_invention_error := false;;
(* ML_RUNG_LN_TSIDE_P_LINE.                                                  *)
needs "FLT/ml_aut_rungln_pline.ml";;

let ml_rt_chain2_ord_rungp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The letters of the level NL 0; the rung theorem at p;          *)
(* one of its hypotheses in general letters.                                 *)
(* ========================================================================= *)

let mlc6_zero = `0`;;

(* The letters of the level NL 0 by name, with the eigenform of the context  *)
(* under the names M0, f0, e0; the primes of line type of NL 0 and of        *)
(* NL 0 * p.                                                                 *)

let mlc6_names0 (evs:term list) =
  let ev = mlrsqt_var evs in
  mlc3_names (mlc2_lv_pairs mlc6_zero) @
  ["M0",ev "M0J"; "f0",ev "f0J"; "e0",ev "e0J"];;

let mlc6_lt0 = mlc2_lt_at mlc6_zero;;
let mlc6_ltp0 = vsubst [mlc6_lt0,mlc2_ov "LT"] mlc6_ltp;;

(* The rung at p at the type of the image rings: the theorem                 *)
(* and its 122 hypotheses.                                                   *)

let mlc6_rungp_th,mlc6_rungp_hyps =
  let th1 = INST_TYPE [mlc2_tyz,`:Z`] ML_RUNG_LN_TSIDE_P_LINE in
  let hyps = conjuncts(lhand(snd(strip_forall(concl th1)))) in
  if length hyps <> 122
  then failwith "mlc6: the shape of ML_RUNG_LN_TSIDE_P_LINE" else
  th1,hyps;;

(* CHOOSE and its iteration over a list of variables, for LARGE theorems.    *)
(* The rule of the existential quantifier, (!x. P x ==> Q) ==> (?) P ==> Q,  *)
(* is taken with its bound variable named as the chosen variable, so that    *)
(* the two modus ponens steps compare terms that stand under binders of the  *)
(* same names (the derived rule CHOOSE compares, for every variable, two     *)
(* large terms up to alpha under binders of different names: with the sixty  *)
(* letters of the level at p that took minutes). Otherwise as CHOOSE and as  *)
(* mlc2_chooses of FLT/ml_rt_chain2_data.ml: exth = |- ?vs. P and            *)
(* th = .., P |- C with no variable of vs free in C or in the other          *)
(* hypotheses give |- C.                                                     *)

let mlc6_choose =
  let pth =
    let th1 = CONV_RULE (RAND_CONV BETA_CONV)
                        (AP_THM EXISTS_DEF `P:A->bool`) in
    let th2 = SPEC `Q:bool` (UNDISCH(fst(EQ_IMP_RULE th1))) in
    DISCH_ALL (DISCH `(?) (P:A->bool)` (UNDISCH th2)) in
  fun (v,th1) th2 ->
    let abs = rand(concl th1) in
    let bv,bod = dest_abs abs in
    let cmb = mk_comb(abs,v) in
    let pat = if v = bv then bod else vsubst [v,bv] bod in
    let th3 = CONV_RULE BETA_CONV (ASSUME cmb) in
    let th4 = GEN v (DISCH cmb (MP (DISCH pat th2) th3)) in
    let ty = type_of v in
    let pth' = CONV_RULE (LAND_CONV (GEN_ALPHA_CONV v))
                         (INST_TYPE [ty,`:A`] pth) in
    let th5 = INST [abs,mk_var("P",mk_fun_ty ty bool_ty);
                    concl th2,`Q:bool`] pth' in
    MP (MP th5 th4) th1;;

let rec mlc6_chooses (vs:term list) (exth:thm) (th:thm) =
  match vs with
    [] -> PROVE_HYP exth th
  | v::rest ->
      let x,b = dest_exists(concl exth) in
      let b' = if v = x then b else vsubst [v,x] b in
      mlc6_choose (v,exth) (mlc6_chooses rest (ASSUME b') th);;

(* ========================================================================= *)
(* Section 2. THE LEVEL NL 0 * p UNDER THE FRAME.                            *)
(* ========================================================================= *)

(* The facts of the level NL 0 that are no conjuncts of the DATA. landed =   *)
(* the frame of the chain of inserted primes, f2 and dths = the conjuncts of *)
(* the frame and of the DATA at the letters evs. Result: the clauses of the  *)
(* level 0 (the 48 of the DATA, the four on the level, the four of its       *)
(* point), the facts on the levels of mlc5_top_levels, the traces of r and   *)
(* the context facts of the eigenform at the system of NL 0, and a rule for  *)
(* the hypothesis "r is ramified at the primes other than p that divide NL 0 *)
(* once and are not of line type" (given as a term): such a prime divides    *)
(* the level of the junction once (MLC2_LINE_ONCE), so it is in Smin         *)
(* (MLJR_LEVELS_ONCE).                                                       *)

let mlc6_level0_facts (landed:term) (f2:thm list) (dths:thm list)
                      (evs:term list) =
  let v = mlc2_ov in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let zero = mlc6_zero and nl = `nl:num` in
  let at0 i = CONJUNCTS(MP (SPEC zero (el i dths)) (SPEC nl LE_0)) in
  let lvl0 = at0 38 and lev4 = at0 102 and pt0 = at0 104 in
  let (ml,lfn,lev0,pn0) = mlc5_top_levels landed f2 dths evs in
  (* the traces of r at the system of NL 0 (the bound variables of the      *)
  (* context statement at names that are not free in the DATA: its prime is  *)
  (* written p)                                                              *)
  let avs = variants (freesl(hyp(ctx "tr")))
                     (fst(strip_forall(concl(ctx "tr")))) in
  let thq = SPECL avs (ctx "tr") in
  let b = concl thq in
  let hq = ASSUME(lhand b) in
  let trq = MP thq hq in
  let e2 = MP (SPECL [zero; hd avs] (el 33 dths)) (el 1 (CONJUNCTS hq)) in
  let tr0 = GENL avs (DISCH (lhand b)
    (CONJ (TRANS (CONJUNCT1 trq) (SYM e2)) (CONJUNCT2 trq))) in
  (* the eigenform of the context at the level NL 0 *)
  let lv,lb = dest_forall(concl(ctx "nf3")) in
  let h3 = ASSUME(lhand lb) in
  let nf3 = GEN lv (DISCH (lhand lb)
    (TRANS (MP (SPEC lv (ctx "nf3")) h3)
           (SYM(MP (SPECL [zero; lv] (el 33 dths)) (CONJUNCT2 h3))))) in
  let nf0 = MATCH_MP DIVIDES_TRANS (CONJ (ctx "nf0") (el 1 lev0)) in
  (* r is ramified at the primes that divide NL 0 once, outside LT *)
  let rb4_of (tm:term) =
    let (_,_,nN,_,_,_,oncen) = mlc2_level_base landed f2 evs dths in
    let a25 = mlc2_all_rule f2
     `!q. q IN (Smin:num->bool) /\ ~(q = p)
          ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
                I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q` in
    let t,bd = dest_forall tm in
    let cs = CONJUNCTS(ASSUME(lhand bd)) in
    let once = mlrsqt_use [] (cs @ lev0)
      ["NL",ev "NL"; "tl",v "tl"; "nl",nl; "n0",nN; "jx",zero; "t",t]
      MLC2_LINE_ONCE in
    let tin = mlrsqt_mp (CONJUNCTS once @ cs) (SPEC t oncen) in
    GEN t (DISCH (lhand bd) (mlrsqt_mp (tin :: cs) (SPEC t a25))) in
  ((lvl0,lev4,pt0),(ml,lfn,lev0,pn0),(tr0,nf0,nf3),rb4_of);;

(* A term in the letters of one level (and M0, f0, e0) at the letters of the *)
(* level NL 0 (and the eigenform of the context).                            *)

let mlc6_at0 (evs:term list) =
  let vars = mlc2_outer @ mlc6_nvs in
  vsubst (map (fun (s,t) -> t,mlrsqt_var vars s)
              (filter (fun (s,_) -> not(s = "O")) (mlc6_names0 evs)));;

(* THE DERIVATION. rg_th = the theorem on the rungs of line type of the      *)
(* family, landed = the frame of its chain of inserted primes, fvs and       *)
(* frame2 = the variables and the frame of the two chains. Result: that      *)
(* theorem with the letters tq, a, thetabar', theta', the eight letters of   *)
(* the corner realization, rT', Ti', sT', eI', pTi', piTi' and with the      *)
(* clauses of MLC6_LEVEL_P and of MLC6_POINT_P at the letters of the level   *)
(* NL 0 added to its conclusion.                                             *)

let mlc6_levelp_derive (rg_th:thm) (landed:term) (fvs:term list)
                       (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter rg_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ((lvl0,lev4,pt0),(_,_,_,pn0),(tr0,nf0,nf3),rb4_of) =
    mlc6_level0_facts landed f2 dths evs in
  let names0 = mlc6_names0 evs in
  let pool0 = [tr0; nf0; nf3; pn0] @ lvl0 @ lev4 @ pt0 @ dths @ f2 in
  (* the data of the level NL 0 * p *)
  let inst1 = mlrsqt_spec mlc2_outer names0 MLC6_LEVEL_P in
  let rb4 = rb4_of (last(conjuncts(lhand(concl inst1)))) in
  let ex1 = mlrsqt_mp (rb4 :: pool0) inst1 in
  let uvs,ub = strip_exists(concl ex1) in
  let uw = map (fun x -> v (fst(dest_var x))) uvs in
  let ub1 = vsubst (zip uw uvs) ub in
  let uths = CONJUNCTS(ASSUME ub1) in
  (* the point of its image ring *)
  let ex2 = mlrsqt_mp (uths @ pool0)
    (mlrsqt_spec mlc2_outer
      (("piTi",mk_comb(mlc2_fn "piTL",mlc6_zero)) :: names0)
      MLC6_POINT_P) in
  let pv,pb = dest_exists(concl ex2) in
  let piP = v "piTi'" in
  let pb1 = vsubst [piP,pv] pb in
  (* the letters and the inputs again *)
  let res0 = itlist SIMPLE_EXISTS (evs @ uw @ [piP])
    (CONJ (ASSUME eb) (CONJ (ASSUME ub1) (ASSUME pb1))) in
  let res = mlc6_chooses evs exD
    (mlc6_chooses uw ex1 (mlc6_choose (piP,ex2) res0)) in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc6_levelp_derive: hypotheses or free variables";;

(* ========================================================================= *)
(* Section 3. THE RUNG AT p under the frame.                                 *)
(* ========================================================================= *)

(* THE DERIVATION. lp_th = the theorem on the level at p of the family,      *)
(* landed = the frame of its chain of inserted primes, fvs and frame2 = the  *)
(* variables and the frame of the two chains. Result: that theorem with the  *)
(* letters ioP, joP, PlP, sgP and the fifty-five clauses of the rung at p    *)
(* added.                                                                    *)

let mlc6_rungp_derive (lp_th:thm) (landed:term) (fvs:term list)
                      (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter lp_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let zero = mlc6_zero and nl = `nl:num` and p = v "p" in
  let ((lvl0,lev4,pt0),(_,lfn,lev0,_),_,_) =
    mlc6_level0_facts landed f2 dths evs in
  let pP = snd(chop_list 106 dths) in
  let ptP = snd(chop_list (length pP - 4) pP) in
  let at0 = mlc6_at0 evs in
  (* the two points agree at the T_l *)
  let lv,lb = dest_forall(concl(el 3 ptP)) in
  let h3 = ASSUME(lhand lb) in
  let compat = GEN lv (DISCH (lhand lb)
    (TRANS (MP (SPEC lv (el 3 ptP)) h3) (SYM(MP (SPEC lv (el 3 pt0)) h3)))) in
  (* the primes of NL 0; the primes of Smin *)
  let lsub = ["NL",ev "NL"; "tl",v "tl"; "nl",nl; "n0",mk_comb(ev "NI",nl);
              "p",p; "ni",`ni:num`; "qi",`qi:num->num`;
              "Smin",`Smin:num->bool`; "jx",zero] in
  let fr4 = mlrsqt_use [] (lfn @ lev0) lsub MLC3_LINE_FRAME_PRIMES
  and fr5 = mlrsqt_use [] (lfn @ lev0) lsub MLC3_LINE_FRAME_ONCE in
  (* p and the tl i are of line type at NL 0 * p *)
  let pin = prove
   (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,p),mlc6_ltp0),
    REWRITE_TAC[IN_INSERT]) in
  let iv = `i:num` in
  let hi = ASSUME `i < nl` in
  let hi0 = CONJ (SPEC iv LE_0) hi in
  let ti = mk_comb(v "tl",iv) in
  let chi = CONJUNCTS(MP (SPEC iv (ctx "ch")) hi)
  and lni = CONJUNCTS(MP (SPEC iv (ctx "ln")) hi) in
  let tin = EQ_MP (SYM(ISPECL [ti; p; mlc6_lt0] IN_INSERT))
    (DISJ2 (mk_eq(ti,p))
           (MP (SPECL [v "tl"; nl; zero; iv] MLC3_LINE_IN_LT) hi0)) in
  let dvi = MP (SPEC iv (el 3 lev0)) hi0 in
  let e1 = MP (SPEC ti (mlrsqt_from_pool pP (at0 (el 5 mlc6_link))))
              (CONJ (el 0 chi) dvi)
  and e2 = MP (SPECL [zero; iv] (el 31 dths)) hi0 in
  let s5 = GEN iv (DISCH (concl hi)
    (end_itlist CONJ [tin; el 1 chi; TRANS e1 e2; el 1 lni])) in
  (* the rung *)
  let exR = mlrsqt_mp
    ([compat; fr4; fr5; pin; s5] @ pt0 @ lev4 @ lvl0 @ dths @ f2)
    (mlrsqt_spec mlc2_outer
      (("piTi",mk_comb(mlc2_fn "piTL",zero)) :: ("LT'",mlc6_ltp0) ::
       mlc6_names0 evs) mlc6_rungp_th) in
  let rvs,rbd = strip_exists(concl exR) in
  let rw = map2 (fun s x -> mk_var(s,type_of x))
                ["ioP"; "joP"; "PlP"; "sgP"] rvs in
  let rb1 = vsubst (zip rw rvs) rbd in
  (* the letters and the inputs again *)
  let res0 = itlist SIMPLE_EXISTS (evs @ rw)
               (CONJ (ASSUME eb) (ASSUME rb1)) in
  let res = mlc6_chooses evs exD (mlc6_chooses rw exR res0) in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc6_rungp_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_ord_rungp_saved_interface;;
type_invention_error := ml_rt_chain2_ord_rungp_saved_tie;;
