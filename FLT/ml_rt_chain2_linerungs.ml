(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE RUNGS OF LINE TYPE OF A     *)
(* CHAIN OF LEVELS WITH TWO KINDS OF RUNGS.                                  *)
(*                                                                           *)
(* The chain of FLT/ml_rt_chain2_data.ml: above the top level of a           *)
(* chain of primes inserted with their squares, primes tl j are inserted     *)
(* once; the level of index jx of the line chain is NL jx = NL (SUC jx) *    *)
(* tl jx, with its image ring ThL jx and the point piTL jx of                *)
(* FLT/ml_rt_chain2_point.ml.                                                *)
(*                                                                           *)
(* THE STATEMENT that the rule mlc3_rungs_derive gives: under the frame of a *)
(* lift, as for a                                                            *)
(* curve good at p, at every index jx < nl the sixty clauses of the rung of  *)
(* line type (ML_RUNG_LN_TSIDE) hold between the Hecke data of the levels    *)
(* NL (SUC jx) and NL jx, with maps ioL jx, joL jx, an element dlL jx of the *)
(* lower image ring and a root alL jx: the theorem on the points of the      *)
(* image rings with these four letters and one conjunct more.                *)
(*                                                                           *)
(* How the proof goes. ML_RUNG_LN_TSIDE_LINES (the rung theorem with its     *)
(* clause on the lines over the upper image ring discharged) is applied at   *)
(* the letters of the two levels. Its hypotheses are conjuncts of the DATA   *)
(* (the level NL jx written NL (SUC jx) * tl jx), the clauses on the levels  *)
(* and the clauses on the points; the clauses that tie the level to the two  *)
(* chains come from the arithmetic of the levels (MLC2_LINE_LEVELS) and from *)
(* the frame of the chain of inserted primes at the combined chain           *)
(* (MLJR_LEVELS_FRAME at the index nl). Choice makes the four witnesses      *)
(* functions of the index.                                                   *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_linerungs_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* mlc3_points_derive, mlc3_level, mlc3_names, the terms and rules of the    *)
(* line chain (FLT/ml_rt_chain2_data.ml, ml_rt_chain2_rungs.ml in its        *)
(* closure), MLJR_LEVELS_FRAME, MLJR_MIN_LEVEL (FLT/                         *)
(* ml_rt_chain_rungs.ml).                                                    *)
needs "FLT/ml_rt_chain2_point.ml";;
type_invention_error := false;;
(* ML_RUNG_LN_TSIDE_LINES.                                                   *)
needs "FLT/ml_aut_rungln_lines.ml";;

let ml_rt_chain2_linerungs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1.                                                                *)
(* The clauses that tie a level NL jx of the line chain to the two chains.   *)
(* ========================================================================= *)

(* tl j is a prime of line type of the level of index jx <= j.               *)

let MLC3_LINE_IN_LT = prove
 (`!(tl:num->num) nl jx j.
        jx <= j /\ j < nl ==> tl j IN {tl j | j | jx <= j /\ j < nl}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

(* The primes of NL jx: in Smin, or a qi j, or a tl j with jx <= j. The      *)
(* primes of n0 are in Smin or terms of index at least nl of the combined    *)
(* chain.                                                                    *)

let MLC3_LINE_FRAME_PRIMES = prove
 (`!(NL:num->num) (tl:num->num) nl ni n0 (qi:num->num) (Smin:num->bool) jx.
        (!q. prime q /\ q divides NL jx
             ==> q divides n0 \/ (?j. jx <= j /\ j < nl /\ q = tl j)) /\
        (!q. prime q /\ q divides n0
             ==> q IN Smin \/
                 (?j. nl <= j /\ j < nl + ni /\
                      q = (\j. if j < nl then tl j else qi (j - nl)) j))
        ==> !q. prime q /\ q divides NL jx
                ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                    (?j. jx <= j /\ j < nl /\ q = tl j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "dq")) THEN
  USE_THEN "p1" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; USE_THEN "dq" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "d0")
    (fun th -> DISJ2_TAC THEN DISJ2_TAC THEN ACCEPT_TAC th)) THEN
  USE_THEN "p2" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; USE_THEN "d0" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (fun th -> DISJ1_TAC THEN ACCEPT_TAC th) MP_TAC) THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "j1")
    (CONJUNCTS_THEN2 (LABEL_TAC "j2") MP_TAC))) THEN
  SUBGOAL_THEN `~(j < nl)` (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "j1" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "qe") THEN DISJ2_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC `j - nl:num` THEN CONJ_TAC THENL
   [USE_THEN "j1" MP_TAC THEN USE_THEN "j2" MP_TAC THEN ARITH_TAC;
    USE_THEN "qe" ACCEPT_TAC]);;

(* A prime of Smin other than p divides NL jx exactly once, as it does n0.   *)

let MLC3_LINE_FRAME_ONCE = prove
 (`!(NL:num->num) n0 (Smin:num->bool) p jx.
        n0 divides NL jx /\
        (!t. t * t divides NL jx ==> t * t divides n0) /\
        (!q. q IN Smin /\ ~(q = p)
             ==> prime q /\ q divides n0 /\ ~(q EXP 2 divides n0))
        ==> !q. q IN Smin /\ ~(q = p)
                ==> prime q /\ q divides NL jx /\ ~(q EXP 2 divides NL jx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dv")
    (CONJUNCTS_THEN2 (LABEL_TAC "sq") (LABEL_TAC "sm"))) THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(fun th -> USE_THEN "sm" (fun sm ->
    let cs = CONJUNCTS(MATCH_MP sm th) in
    LABEL_TAC "q1" (el 0 cs) THEN LABEL_TAC "q2" (el 1 cs) THEN
    LABEL_TAC "q3" (el 2 cs))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "q1" ACCEPT_TAC;
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `n0:num` THEN CONJ_TAC THENL
     [USE_THEN "q2" ACCEPT_TAC; USE_THEN "dv" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "q4") THEN USE_THEN "q3" MP_TAC THEN
    REWRITE_TAC[EXP_2] THEN USE_THEN "sq" MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM EXP_2] THEN USE_THEN "q4" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 2. THE RUNGS OF LINE TYPE under the frame of the lift.            *)
(* ========================================================================= *)

(* th = |- !jx. c jx ==> ?x. b jx x: the witness as a function of the index, *)
(* under the name s: the theorem |- ?f. !jx. c jx ==> b jx (f jx), the       *)
(* variable s of the type of f, and the body at s (to be assumed).           *)

let mlc3_skolem (s:string) (th:thm) =
  let sk = mljd_skolem1 th in
  let fv,fb = dest_exists(concl sk) in
  let lv = mk_var(s,type_of fv) in
  sk,lv,vsubst [lv,fv] fb;;

(* THE DERIVATION. pts_th = the theorem on the points of the image rings of  *)
(* the two chains of the family, landed = the frame of its chain of inserted *)
(* primes, fvs and frame2 = the variables and the frame of the two chains.   *)
(* Result: that theorem with the letters ioL, joL, dlL, alL and one conjunct *)
(* more: at every jx < nl the sixty clauses of the rung of line type between *)
(* the levels NL (SUC jx) and NL jx.                                         *)

let mlc3_rungs_derive (pts_th:thm) (landed:term) (fvs:term list)
                      (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter pts_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let nl = `nl:num` and jx = mlc2_jx in
  let sj = mlc2_suc jx and sp2 = mlc2_sp2 in
  let nN = mk_comb(ev "NI",nl) in
  (* the level of index nl of the combined chain: its primes, the primes of  *)
  (* Smin                                                                    *)
  let le0 = SPECL [nl; `ni:num`] LE_ADD in
  let lf_cj = CONJUNCTS(mlc2_landed_frame landed f2) in
  let ml = mlrsqt_mp
    (mlc2_all_rule f2 `!q. q IN (Smin:num->bool) ==> prime q` :: f2)
    (mlc2_beta_at [mljr_unr] (mlrsqt_spec []
      ["N0",`N0:num`; "p",v "p"; "Smin",`Smin:num->bool`; "unr",mljr_unr]
      MLJR_MIN_LEVEL)) in
  let lfr = mlrsqt_use [] (CONJUNCTS ml @ lf_cj @ dths @ f2)
    ["NI",ev "NI"; "qi",mlc2_qc; "ni",`nl + ni`; "n0",`N0:num`;
     "Smin",`Smin:num->bool`; "p",v "p"] MLJR_LEVELS_FRAME in
  let lfn = CONJUNCTS(MP (SPEC nl lfr) le0) in
  (* the arithmetic of the levels of the line chain *)
  let tls = mlc2_all_rule [ctx "ch"] (vsubst [nN,`n0:num`]
    `!j. j < nl ==> prime ((tl:num->num) j) /\ ~(tl j divides n0)`)
  and tnp = mlc2_all_rule [ctx "ch"] `!j. j < nl ==> ~((tl:num->num) j = p)`
  in
  let lsub = ["NL",ev "NL"; "tl",v "tl"; "nl",nl; "n0",nN; "p",v "p";
              "ni",`ni:num`; "qi",`qi:num->num`; "Smin",`Smin:num->bool`] in
  let lev_all = mlrsqt_use [] (tls :: dths) lsub MLC2_LINE_LEVELS in
  (* THE RUNG of the index jx < nl: the two levels, the level jx written     *)
  (* NL (SUC jx) * tl jx                                                     *)
  let hlt = ASSUME `jx < nl` in
  let hle = MP (SPECL [jx; nl] LT_IMP_LE) hlt in
  let sle = EQ_MP (SYM(SPECL [jx; nl] LE_SUC_LT)) hlt in
  let eqJ = MP (SPEC jx (el 30 dths)) hlt in
  let up = map (SUBS [eqJ]) in
  let atS i = CONJUNCTS(MP (SPEC sj (el i dths)) sle)
  and atU i = up (CONJUNCTS(MP (SPEC jx (el i dths)) hle)) in
  let lvlS = atS 38 and lev4S = atS 102 and ptS = atS 104
  and lvlU = atU 38 and lev4U = atU 102 and ptU = atU 104 in
  let levS = CONJUNCTS(MP (SPEC sj lev_all) sle) in
  let lkJ = CONJUNCTS(MP (SPEC jx (el 39 dths)) hlt) in
  let chJ = CONJUNCTS(MP (SPEC jx (ctx "ch")) hlt)
  and lnJ = CONJUNCTS(MP (SPEC jx (ctx "ln")) hlt) in
  (* the equal values of the two points *)
  let l1 = `l1:num` in
  let h3 = ASSUME(lhand(concl(SPEC l1 (el 3 ptU)))) in
  let compat = GEN l1 (DISCH (concl h3)
    (TRANS (MP (SPEC l1 (el 3 ptU)) h3)
           (SYM(MP (SPEC l1 (el 3 ptS)) h3)))) in
  (* the clauses that tie the level NL (SUC jx) to the two chains *)
  let ssub = lsub @ ["jx",sj] in
  let pnS = mlrsqt_use [] (tnp :: ctx "pn" :: levS @ f2) ssub
              MLC2_LINE_NOT_P
  and fr4 = mlrsqt_use [] (lfn @ levS) ssub MLC3_LINE_FRAME_PRIMES
  and fr5 = mlrsqt_use [] (lfn @ levS) ssub MLC3_LINE_FRAME_ONCE in
  (* the primes of line type of the level jx with their scalars and lines *)
  let tlv = v "tl" in
  let jj0 = CONJ (SPEC jx LE_REFL) hlt in
  let in0 = MP (SPECL [tlv; nl; jx; jx] MLC3_LINE_IN_LT) jj0
  and t1 = MP (SPECL [jx; jx] (el 31 dths)) jj0 in
  let j = `j:num` in
  let hj = ASSUME `jx <= j /\ j < nl` in
  let chj = CONJUNCTS(MP (SPEC j (ctx "ch")) (CONJUNCT2 hj))
  and lnj = CONJUNCTS(MP (SPEC j (ctx "ln")) (CONJUNCT2 hj)) in
  let fam = GEN j (DISCH (concl hj) (end_itlist CONJ
    [MP (SPECL [tlv; nl; jx; j] MLC3_LINE_IN_LT) hj; el 1 chj;
     MP (SPECL [jx; j] (el 31 dths)) hj; el 1 lnj])) in
  (* the rung theorem at the letters *)
  let pool = [hlt; compat; pnS; fr4; fr5; in0; t1; fam] @ ptS @ ptU @
             lev4S @ lev4U @ lvlS @ lvlU @ chJ @ lnJ @ lkJ @ dths @ f2 in
  let rl = INST_TYPE [mlc2_tyz,`:Z`] ML_RUNG_LN_TSIDE_LINES in
  let names = map (fun (t,x) -> fst(dest_var x),t) (mlc2_rung_pairs jx) @
              ["sp",sp2] in
  let st = mlrsqt_spec mlc2_outer names rl in
  let all0 = GEN jx (DISCH (concl hlt)
    (SUBS [SYM eqJ] (mlrsqt_mp pool st))) in
  (* the four witnesses as functions of the index; the letters again *)
  let sk1,ioL,b1 = mlc3_skolem "ioL" all0 in
  let sk2,joL,b2 = mlc3_skolem "joL" (ASSUME b1) in
  let sk3,dlL,b3 = mlc3_skolem "dlL" (ASSUME b2) in
  let sk4,alL,b4 = mlc3_skolem "alL" (ASSUME b3) in
  let r0 = itlist SIMPLE_EXISTS (evs @ [ioL; joL; dlL; alL])
             (CONJ (ASSUME eb) (ASSUME b4)) in
  let r4 = CHOOSE (ioL,sk1) (CHOOSE (joL,sk2)
             (CHOOSE (dlL,sk3) (CHOOSE (alL,sk4) r0))) in
  let res = mlc2_chooses evs exD r4 in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc3_rungs_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_linerungs_saved_interface;;
type_invention_error := ml_rt_chain2_linerungs_saved_tie;;
