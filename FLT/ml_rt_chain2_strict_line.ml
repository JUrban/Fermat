(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, fifth part: THE LEVELS OF    *)
(* THE CHAIN OF THE PRIMES INSERTED ONCE, above the top level of the chain   *)
(* of the primes inserted with their squares, without the points of the      *)
(* image rings.                                                              *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  MLSD_LINE_LEVELS_SCALE   two chains of levels that insert the same       *)
(*    primes differ by a constant factor.                                    *)
(*  MLSD_LINE_CORE   the line chain above a level N that p divides exactly   *)
(*    once: levels NL jx, systems tbL jx and characters thL jx (jx <= nl)    *)
(*    such that every level has the common antecedent of the theorems on one *)
(*    level, with the links of consecutive levels. The twin of MLC2_LINE_    *)
(*    DATA (FLT/ml_rt_chain2_data.ml) for a level that p divides.            *)
(*  CHAIN2_LINE_LEVELS_STRICT   under the frame of the lift: the letters of  *)
(*    both chains with all the clauses of the statement of the data but      *)
(*    those on the points of the image rings of the second chain and the     *)
(*    lines.                                                                 *)
(*                                                                           *)
(* HOW THE PROOF GOES. MLSD_LINE_CORE: the levels, the systems and the       *)
(* characters are those of MLC2_LINE_DATA, by its tactics; the modular level *)
(* of every index by induction downwards: the level of index SUC jx has a    *)
(* corner realization (ML_T1_CORNER) and a representation over its local     *)
(* Hecke algebra (MLSD_RHO_DATUM_LEVEL, the datum of a level that p divides  *)
(* once), and MLC2_MODLEVEL_STEP gives the level NL (SUC jx) * tl jx.        *)
(* CHAIN2_LINE_LEVELS_STRICT: by rules, in the context of the first chain    *)
(* with its points (FLT/ml_rt_chain2_strict_point.ml). MLSD_LINE_CORE        *)
(* at the top level NI 0 of the first chain gives NL, tbL, thL; NZ is the    *)
(* chain above N0 * p. For every jx <= nl there are a corner realization, an *)
(* image ring and a representation with the clauses of a level, and they are *)
(* the letters of the first chain at 0 when jx = nl: at jx = nl these are    *)
(* the clauses of the first chain; below, ML_T1_CORNER, MLC2_IMAGE_RING_     *)
(* EXISTS and MLSD_RHO_DATUM_LEVEL give the objects, MLC2_LINE_L1, MLC2_     *)
(* LINE_LT, ML_T1_LEVEL_L3_LT and MLT1_RHO_TRACES_GENERATE the clauses. The  *)
(* objects become functions of the index.                                    *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

(* CHAIN2_INSERT_POINTS_STRICT with its rules (mlsd_levels_ctx, mlsd_points_ *)
(* all, mlsd_point_newform, mlsd_min_divides, mlsd_e1sp, mlsd_trace_tac); in *)
(* its closure the statement of the data, the line chain of FLT/ml_rt_       *)
(* chain2_data.ml (MLC2_LINE_LEVELS_EXIST, MLC2_LINE_LEVELS, MLC2_SYSTEM_    *)
(* EXISTS, MLC2_MODLEVEL_STEP, the tactics mlc2_ld_tac_0, _3, _4, _5 and the *)
(* terms of MLC2_LINE_DATA), MLC2_LINE_L1, MLC2_LINE_LT, ML_T1_LEVEL_L3_LT,  *)
(* MLSD_RHO_DATUM_LEVEL, mljd_corner_th, MLJD_DOWN_INDUCT.                   *)

let ml_rt_chain2_strict_line_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_point.ml";;

let ml_rt_chain2_strict_line_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Two chains of levels that insert the same primes one by one    *)
(* differ by a constant factor.                                              *)
(* ========================================================================= *)

let MLSD_LINE_LEVELS_SCALE = prove
 (`!(NL:num->num) (NZ:num->num) (tl:num->num) nl c.
        NZ nl * c = NL nl /\
        (!jx. jx < nl ==> NL jx = NL (SUC jx) * tl jx) /\
        (!jx. jx < nl ==> NZ jx = NZ (SUC jx) * tl jx)
        ==> !jx. jx <= nl ==> NZ jx * c = NL jx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b"))) THEN
  MATCH_MP_TAC MLJD_DOWN_INDUCT THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `jx:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
  USE_THEN "a" (MP_TAC o SPEC `jx:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "b" (MP_TAC o SPEC `jx:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ih" (SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_AC]);;

(* ========================================================================= *)
(* Section 2. THE LINE CHAIN ABOVE A LEVEL THAT p DIVIDES EXACTLY ONCE, in   *)
(* the letters of MLC2_LINE_DATA: l the coefficient ring, N the level with   *)
(* its character theta, its system thetabar, a corner realization and a      *)
(* representation rT; the line primes tl j with the scalars zl j; an         *)
(* eigenform f0 of a level M0 that divides N with a homomorphism e0 of its   *)
(* coefficients.                                                             *)
(* ========================================================================= *)

(* The datum of a level that p divides once, in these letters (MLSD_RHO_     *)
(* DATUM_LEVEL); its six clauses at the letter rT (the first five are those  *)
(* of MLC2_LINE_DATA).                                                       *)

let mlsl_rho_th =
  mljd_in_letters MLSD_RHO_DATUM_LEVEL
   ["k",`qb:A ring`; "O",`l:L ring`; "kf",`k:K ring`;
    "rbar",`r:(A->A)->K^2^2`; "lam",`p:num`];;

let mlsl_rho6 =
  let rT,cb = dest_exists(rand(concl mlsl_rho_th)) in
  let cl = conjuncts(vsubst [mlc2_ov "rT",rT] cb) in
  if length cl = 6 &&
     forall2 aconv (fst(chop_list 5 cl)) (mlc2_slice 0 4 mlc2_rho)
  then cl else failwith "mlsl_rho6: the clauses of the datum";;

(* The context: that of MLC2_LINE_DATA with "p divides N" in the place of    *)
(* "p does not divide N", the six clauses of the datum in the place of the   *)
(* first six clauses of the representation, "p EXP 2 does not divide N" in   *)
(* the place of the seventh; the eighth is void.                             *)

let mlsl_ctx =
  let pos s = index s mlc2_ctx_labels in
  let ipn = pos "pn" and ih = pos "h0" in
  map2 (fun i c ->
    if i = ipn then `(p:num) divides N`
    else if ih <= i && i < ih + 6 then el (i - ih) mlsl_rho6
    else if i = ih + 6 then `~((p:num) EXP 2 divides N)`
    else if i = ih + 7 then `T` else c)
   (0--(length mlc2_ctx - 1)) mlc2_ctx;;

(* The conclusion: the levels (2 clauses), the systems (5), the character of *)
(* the index nl, the arithmetic of the levels, the common antecedent of      *)
(* every level, the ten clauses of every link, the traces of r as values of  *)
(* the characters, p divides every level exactly once, M0 divides every      *)
(* level, tl jx is not p, the system of the index jx at tl jx.               *)

let mlsl_core_data =
  let v = mlc2_ov and f = mlc2_fn and jx = mlc2_jx in
  let nl = `nl:num` in
  let lv = SPECL [v "N"; v "tl"; nl] MLC2_LINE_LEVELS_EXIST in
  let sys = ISPECL [v "k"; v "thetabar"; nl; v "tl"; v "zl"; v "sp"; v "N"]
                   MLC2_SYSTEM_EXISTS in
  let lev = rand(concl(SPECL [f "NL"; v "tl"; nl; v "N"] MLC2_LINE_LEVELS)) in
  conjuncts(snd(dest_exists(concl lv))) @
  conjuncts(snd(dest_exists(rand(concl sys)))) @
  [mk_eq(mk_comb(f "thL",nl),v "theta"); lev;
   mlc2_all (list_mk_conj mlc2_ant0);
   mk_forall(jx,mk_imp(`jx < nl`,list_mk_conj(mlc2_lkl jx)));
   mk_forall(jx,mk_imp(`jx <= nl`,mlc2_trace_at jx));
   `!jx. jx <= nl ==> (p:num) divides (NL:num->num) jx`;
   `!jx. jx <= nl ==> ~((p:num) EXP 2 divides (NL:num->num) jx)`;
   `!jx. jx <= nl ==> (M0:num) divides (NL:num->num) jx`;
   `!jx. jx < nl ==> ~((tl:num->num) jx = p)`;
   `!jx. jx < nl
         ==> (tbL:num->num+int->K) jx (INL ((tl:num->num) jx)) =
             (zl:num->K) jx`];;

let mlsl_core_vars = map mlc2_fn ["NL"; "tbL"; "thL"];;

(* The statement: its hypotheses are the context, as in MLC2_LINE_DATA.      *)

let mlsl_core_tm =
  let body = list_mk_exists(mlsl_core_vars,list_mk_conj mlsl_core_data) in
  let tm = mk_imp(list_mk_conj mlsl_ctx,body) in
  list_mk_forall(frees tm,tm);;

(* The proof, part 2 (after mlc2_ld_tac_0: the context under its labels, the *)
(* levels NL with their arithmetic "lev", the systems tbL "t1" to "t5"): the *)
(* facts of the levels that do not need the characters. NL jx is not 0       *)
(* ("fnz"), its primes are in sp ("fpr"), the clause on l0 ("fl0"), M0       *)
(* divides it ("fm0"), p divides it ("fpd") exactly once ("fp2").            *)

let mlsl_tac_2 : tactic =
  let jx = mlc2_jx in
  SUBGOAL_THEN (mlc2_all (el 0 mlc2_ant0)) (LABEL_TAC "fnz") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN
    MLC2_AT "lev" jx (fun th -> ACCEPT_TAC(el 0 (CONJUNCTS th)));
    ALL_TAC] THEN
  SUBGOAL_THEN (mlc2_all (el 1 mlc2_ant0)) (LABEL_TAC "fpr") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `r1:num` THEN STRIP_TAC THEN
    MLC2_AT "lev" jx (fun th ->
      MP_TAC(SPEC `r1:num` (el 2 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [USE_THEN "a2" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM SUBST1_TAC THEN
      USE_THEN "ch" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN (mlc2_all (el 11 mlc2_ant0)) (LABEL_TAC "fl0") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "a12" MATCH_MP_TAC THEN
    MLC2_AT "lev" jx (fun th -> MATCH_MP_TAC(el 5 (CONJUNCTS th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!jx. jx <= nl ==> M0 divides (NL:num->num) jx`
   (LABEL_TAC "fm0") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `N:num` THEN CONJ_TAC THENL
     [USE_THEN "nf0" ACCEPT_TAC;
      MLC2_AT "lev" jx (fun th -> ACCEPT_TAC(el 1 (CONJUNCTS th)))];
    ALL_TAC] THEN
  SUBGOAL_THEN `!jx. jx <= nl ==> (p:num) divides (NL:num->num) jx`
   (LABEL_TAC "fpd") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `N:num` THEN CONJ_TAC THENL
     [USE_THEN "pn" ACCEPT_TAC;
      MLC2_AT "lev" jx (fun th -> ACCEPT_TAC(el 1 (CONJUNCTS th)))];
    ALL_TAC] THEN
  SUBGOAL_THEN `!jx. jx <= nl ==> ~((p:num) EXP 2 divides (NL:num->num) jx)`
   (LABEL_TAC "fp2") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN REWRITE_TAC[EXP_2] THEN DISCH_TAC THEN
    USE_THEN "h6" MP_TAC THEN REWRITE_TAC[EXP_2] THEN
    MLC2_AT "lev" jx (fun th -> MATCH_MP_TAC(el 5 (CONJUNCTS th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* Part 6: EVERY LEVEL IS MODULAR ("ia"), by induction downwards from nl.    *)
(* The step, by rules from the assumptions, as in MLC2_LINE_DATA with the    *)
(* datum of a level that p divides once: at the index SUC jx the common      *)
(* antecedent holds, so the level has a corner realization (ML_T1_CORNER)    *)
(* and a representation (MLSD_RHO_DATUM_LEVEL); with the link at jx and the  *)
(* line of r at tl jx, MLC2_MODLEVEL_STEP gives the level NL (SUC jx) * tl   *)
(* jx.                                                                       *)

let mlsl_ia_step (asl:(string*thm) list) =
  let jx = mlc2_jx in
  let sj = mlc2_suc jx in
  let v = mlc2_ov and f = mlc2_fn in
  let pool = map snd asl in
  let lt = ASSUME `jx < nl` in
  let le = MP (SPECL [jx; `nl:num`] LT_IMP_LE) lt in
  let sle = EQ_MP (SYM(SPECL [jx; `nl:num`] LE_SUC_LT)) lt in
  let ias = ASSUME (mlc2_ia_at sj) in
  let poolS = ias :: mlc2_pool_at sj [sle] pool in
  let poolJ = mlc2_pool_at jx [lt; le] pool in
  let nS = mk_comb(f "NL",sj) in
  (* the corner of the level of index SUC jx *)
  let cex = mlrsqt_mp poolS (mlc2_corner_at sj) in
  let cvs = map (fun s -> v (s ^ "'")) mlc2_corner_names in
  let cx,cb = strip_exists(concl cex) in
  let cths = CONJUNCTS(ASSUME(vsubst (zip cvs cx) cb)) in
  (* its representation *)
  let rho = INST [nS,v "N"; mk_comb(f "thL",sj),v "theta"] mlsl_rho_th in
  let rex = mlrsqt_mp poolS rho in
  let r0,rb = dest_exists(concl rex) in
  let rths = CONJUNCTS(ASSUME(vsubst [v "rT'",r0] rb)) in
  (* the step *)
  let sub =
    ["N",nS; "theta",mk_comb(f "thL",sj); "thetabar",mk_comb(f "tbL",sj);
     "thetabar'",mk_comb(f "tbL",jx); "rT",v "rT'"] @
    map2 (fun s c -> s,c) mlc2_corner_names cvs in
  let st = mlrsqt_spec mlc2_outer sub MLC2_MODLEVEL_STEP in
  let res = mlrsqt_mp (cths @ rths @ poolJ @ poolS) st in
  let eq = MP (SPEC jx (assoc "n2" asl)) lt in
  mlc2_chooses cvs cex (CHOOSE (v "rT'",rex) (SUBS [SYM eq] res));;

let mlsl_tac_6 : tactic =
  let jx = mlc2_jx in
  SUBGOAL_THEN (mk_forall(jx,mk_imp(`jx <= nl`,mlc2_ia_at jx)))
   (LABEL_TAC "ia") THENL
   [MATCH_MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
      (ISPECL [mk_abs(jx,mlc2_ia_at jx); `nl:num`] MLJD_DOWN_INDUCT)) THEN
    CONJ_TAC THENL
     [USE_THEN "n1" SUBST1_TAC THEN USE_THEN "t5" SUBST1_TAC THEN
      USE_THEN "a14" ACCEPT_TAC;
      X_GEN_TAC jx THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      W(fun (asl,w) -> ACCEPT_TAC (mlsl_ia_step asl))];
    ALL_TAC];;

(* The end: the witnesses are the levels, the systems and the characters of  *)
(* the parts 1 and 3; every clause of the conclusion is one of the facts, or *)
(* a conjunction of facts under the binder of the index.                     *)

let mlsl_tac_7 : tactic =
  MAP_EVERY EXISTS_TAC mlsl_core_vars THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; MLC2_ALL_TAC];;

(* THE LINE CHAIN ABOVE A LEVEL THAT p DIVIDES EXACTLY ONCE: the levels, the *)
(* systems, the characters, the common antecedent of every level, the links. *)

let MLSD_LINE_CORE = prove
 (mlsl_core_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLJD_LABELS_TAC mlc2_ctx_labels) THEN
  mlc2_ld_tac_0 THEN mlsl_tac_2 THEN mlc2_ld_tac_3 THEN mlc2_ld_tac_4 THEN
  mlc2_ld_tac_5 THEN mlsl_tac_6 THEN mlsl_tac_7);;

(* ========================================================================= *)
(* Section 3. THE SECOND CHAIN UNDER THE FRAME OF THE LIFT, by rules, in the *)
(* context of the first chain with its points.                               *)
(* ========================================================================= *)

(* The scalars zl j of the lines of r at the line primes (lv0: the clauses   *)
(* of the first chain at 0, with the datum rHI 0 of the level NI 0): zl j is *)
(* not 0 (MLC2_LINE_SCALAR_NONZERO: the determinant of r at a Frobenius      *)
(* element at tl j is a unit of k) and its square is not tl j (MLC2_LINE_    *)
(* NOT_SQUARE, from the clause of the frame on the determinants of r at the  *)
(* Frobenius elements at tl j). Result: the clause of the context of the     *)
(* line chain on the scalars, and "zl j is not 0, its square is not tl j".   *)

let mlsl_zs (pool:thm list) (cvs:term list) (sks:term list) (lv0:thm list) =
  let zero = `0` and j = `j:num` in
  let names0 = mlsd_lev_names cvs zero in
  let hj = ASSUME `j < nl` in
  let tj = mk_comb(`tl:num->num`,j) and zj = mk_comb(`zl:num->K`,j) in
  let fr i = mlrsqt_from_pool pool (el i (conjuncts mlsd_frame)) in
  let tlj = CONJUNCTS(MP (SPEC j (mlrsqt_from_pool pool mlc2_tl_clause)) hj)
  and lnj = CONJUNCTS(MP (SPEC j (fr 57)) hj)
  and dtj = MP (SPEC j (fr 58)) hj in
  let ring = CONJUNCTS(mlrsqt_use [] (lv0 @ pool) names0 ML_T1_RING) in
  let (th,_,_,_) = mlsd_ring_parts ring in
  let rho i = mlrsqt_from_pool lv0
    (mlsd_pt_at cvs sks zero (el (53 + i) mlsd_level_clauses)) in
  let pt = rand(rator(lhs(rand(snd(dest_forall(concl(rho 1))))))) in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (rho 0) in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting]
    (mlrsqt_from_pool pool `qbar_setting (qb:A ring)`)) in
  let roots = mlrsqt_use [] (qbs @ pool) ["qb",`qb:A ring`; "p",`p:num`]
                MLRLNT_ROOTS_OF_UNITY in
  let place = MP (SPEC tj (mlrsqt_from_pool pool
     `!q. prime q
          ==> valuation_lies_over (qb:A ring)
                ((Vq:num->A->bool) q,(M:num->A->bool) q) q`)) (el 0 tlj) in
  let big = [place; roots; hom; rho 1; rho 4] @ ring @ tlj @ qbs @ pool
  and sub =
    ["qb",`qb:A ring`; "k",`k:K ring`; "a",th; "pa",pt;
     "rT",mk_comb(el 3 sks,zero); "r",`r:(A->A)->K^2^2`; "p",`p:num`;
     "t",tj; "v",mk_comb(`Vq:num->A->bool`,tj);
     "m",mk_comb(`M:num->A->bool`,tj); "z0",zj] in
  let nz = mlrsqt_mp (lnj @ pool)
             (mlrsqt_use [] big sub MLC2_LINE_SCALAR_NONZERO)
  and nsq = mlrsqt_mp (dtj :: lnj)
              (mlrsqt_use [] big sub MLC2_LINE_NOT_SQUARE) in
  GEN j (DISCH (concl hj) (CONJ (el 0 lnj) (CONJ (el 1 lnj) nsq))),
  GEN j (DISCH (concl hj) (CONJ nz nsq));;

(* The line chain above the top level NI 0 of the first chain: MLSD_LINE_    *)
(* CORE at the letters of that level (lv0: its clauses; frk: the facts on    *)
(* the level; sks: the image rings and the representations of the first      *)
(* chain as functions of the index). The context of the theorem: clauses of  *)
(* the level, clauses of the frame, and: the traces of r outside the set of  *)
(* primes are the values of the system; the line primes lie in the set and   *)
(* do not divide the level; the clause ln on their scalars; p divides the    *)
(* level exactly once; the newform f1                                        *)
(* with e1 outside the set. Result: the existence of NL, tbL, thL, the facts *)
(* "p divides NI 0", "p EXP 2 does not", "N0 * p divides NI 0", and the      *)
(* clauses of the context by their labels in MLC2_LINE_DATA.                 *)

let mlsl_twin_at (pool:thm list) (cvs:term list) (sks:term list)
      (bths:thm list) (cths:thm list) (ss:thm) (lv0:thm list)
      (frk:thm list) (ln:thm) =
  let zero = `0` in
  let le0 = SPEC `ni:num` LE_0 in
  let names = mlsd_lev_names cvs zero in
  let nI = assoc "N" names and thI = assoc "theta" names
  and tbI = assoc "thetabar" names in
  let prm = mlrsqt_from_pool pool `prime p` in
  let d1,d2 = mlsd_p_once prm (el 3 frk) (el 4 frk) in
  let dv0 = mlsd_min_divides cths zero le0 in
  let c11 = mlrsqt_from_pool lv0
    (mlsd_lev_sub cvs zero (mlsd_z (el 10 mlsd_level_clauses))) in
  (* the theorem at the letters *)
  let corner = filter (fun (s,_) ->
    mem s ["eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"; "l0"]) names in
  let tw4 = mlrsqt_spec []
    (["N",nI; "sp",mlsd_sp2; "theta",thI; "thetabar",tbI; "l",mlsd_o;
      "rT",mk_comb(el 3 sks,zero); "M0",mlsd_n0p;
      "f0",`f1:complex->complex`; "e0",mlsd_e1] @ corner) MLSD_LINE_CORE in
  let ctxs = conjuncts(lhand(concl tw4)) in
  let ctx s = el (index s mlc2_ctx_labels) ctxs in
  (* the traces of r outside the set of primes *)
  let rho0 = INST [nI,mlsd_fv "N"; mlsd_sp2,mlsd_fv "sp";
                   thI,mlsd_fv "theta"] mlsd_rho_level_th in
  let tr2 = mlsd_prove(last(conjuncts(lhand(concl rho0))),
    mlsd_trace_tac (SPEC zero (el 9 cths)) (el 4 bths) ss le0) in
  let tr = mlsd_prove(ctx "tr",
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] tr2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `q:num` c11) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN ACCEPT_TAC) in
  (* the line primes *)
  let f64 = mlrsqt_from_pool pool mlc2_tl_clause and primes = el 1 frk in
  let ch = mlsd_prove(ctx "ch",
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC(SPEC `j:num` f64) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MP_TAC(SPEC `(tl:num->num) j` primes) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]) in
  (* the newform outside the set of primes *)
  let nf2 = mlsd_e1sp (ctx "nf2") (el 3 bths) ss in
  let l1,vb = dest_forall(concl c11) in
  let hv = ASSUME(lhand vb) in
  let nf3 = GEN l1 (DISCH (concl hv)
    (TRANS (SYM (MP (SPECL [zero; l1] (el 9 cths)) (CONJ le0 hv)))
           (MP (SPEC l1 c11) hv))) in
  let extra = [tr; ch; ln; d1; d2; TRUTH; dv0; nf2; nf3] @ lv0 @ pool in
  let ctxth = mlrsqt_from_pool extra (lhand(concl tw4)) in
  MP tw4 ctxth,(d1,d2,dv0),(fun s -> mlrsqt_from_pool extra (ctx s));;

(* The chain NZ of the squarefree parts of the levels: NZ nl = N0 * p and NZ *)
(* jx = NZ (SUC jx) * tl jx (ch: the clause on the line primes of the        *)
(* context above; dv0: N0 * p divides NI 0; nz0: NI 0 is not 0; n1, n2: the  *)
(* two clauses on the levels NL; lev0: the level equation of the first chain *)
(* at 0). Result: the existence of NZ; under its two clauses z1, z2: the     *)
(* arithmetic of the NZ jx and "NZ jx times the square of the product of the *)
(* inserted primes is NL jx" at every jx <= nl.                              *)

let mlsl_nz (pool:thm list) (ch:thm) (dv0:thm) (nz0:thm) (n1:thm) (n2:thm)
      (lev0:thm) =
  let tlv = `tl:num->num` and nl = `nl:num` in
  let nzex = SPECL [mlsd_n0p; tlv; nl] MLC2_LINE_LEVELS_EXIST in
  let x,b = dest_exists(concl nzex) in
  let zb = vsubst [mlsd_NZ,x] b in
  let z1,z2 = CONJ_PAIR(ASSUME zb) in
  let tls = mlsd_prove
   (`!j. j < nl ==> prime ((tl:num->num) j) /\ ~(tl j divides N0 * p)`,
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC(SPEC `j:num` ch) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[DIVIDES_TRANS; dv0])
  and di = mlrsqt_from_pool pool
   `!i j. i < j /\ j < nl ==> ~((tl:num->num) i = tl j)`
  and nz = mlsd_prove(`~(N0 * p = 0)`,
    DISCH_TAC THEN MP_TAC dv0 THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ACCEPT_TAC nz0) in
  let zlev = mlrsqt_mp [z1; z2; tls; di; nz]
    (SPECL [mlsd_NZ; tlv; nl; mlsd_n0p] MLC2_LINE_LEVELS) in
  let c = rand(lhs(concl lev0)) in
  let top = TRANS (AP_THM (AP_TERM `( * ):num->num->num` z1) c)
                  (TRANS lev0 (SYM n1)) in
  let scale = MP (SPECL [mlsd_NL; mlsd_NZ; tlv; nl; c]
                        MLSD_LINE_LEVELS_SCALE)
                 (CONJ top (CONJ n2 z2)) in
  (nzex,zb),(z1,z2,zlev,scale);;

(* The squarefree part of the level of index ix (zk: the arithmetic of NZ    *)
(* ix; ml: the facts on the minimal level): it is squarefree and prime to    *)
(* the product of the inserted primes.                                       *)

let mlsl_nz_at (pool:thm list) (ml:thm list) (zk:thm list) (ix:term) =
  let nzk = mk_comb(mlsd_NZ,ix) in
  let sqf = mlsd_prove(mk_comb(`squarefree`,nzk),
    REWRITE_TAC[SQUAREFREE_PRIME] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    REWRITE_TAC[EXP_2] THEN DISCH_TAC THEN MP_TAC(SPEC `q:num` (el 2 ml)) THEN
    ASM_REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC (el 5 zk) THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let f42 = mlrsqt_from_pool pool
   `!j. j < ni
        ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\
            ~(qi j IN (Smin:num->bool))`
  and f64 = mlrsqt_from_pool pool mlc2_tl_clause and ml1 = el 1 ml in
  let copi = SPECL [`qi:num->num`; `ni:num`; nzk; `0`]
                   MLSD_INSERTED_COPRIME in
  let cop = MP copi (mlsd_prove(lhand(concl copi),
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN MP_TAC(SPEC `j:num` f42) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN MP_TAC(SPEC `(qi:num->num) j` (el 2 zk)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ml1; f64])) in
  sqf,cop;;

(* The letters of the level of index ix of the second chain by the names of  *)
(* the variables of the theorems on one level: the character and the system  *)
(* are the functions thL, tbL at ix; the objects of the level (corner, image *)
(* ring, representation) are the variables of a level. A term in the letters *)
(* of the front of the cut at this level: LT = p and the tl j from ix on,    *)
(* all the inserted primes, the front's N0 = NZ ix, the Frobenius set.       *)

let mlsl_corner_vars =
  map (mlsd_z o mlsd_fv) ["eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"];;
let mlsl_ring_vars = map (mlsd_z o mlsd_fv) ["Ti"; "sT"; "eI"];;
let mlsl_obj_vars = mlsl_corner_vars @ mlsl_ring_vars @ [mlcw_rt];;
let mlsl_thL = el 0 mlsd_ln_letters and mlsl_tbL = el 1 mlsd_ln_letters;;

let mlsl_names (l0:term) (ix:term) =
  ["N",mk_comb(mlsd_NL,ix); "sp",mlsd_sp2; "O",mlsd_o; "k",`k:K ring`;
   "pl",`pl:R->K`; "theta",mk_comb(mlsl_thL,ix);
   "thetabar",mk_comb(mlsl_tbL,ix); "l0",l0; "p",`p:num`];;

let mlsl_sub (l0:term) (ix:term) =
  vsubst (map (fun (s,t) -> t,mlsd_fv s) (mlsl_names l0 ix) @
          [mlsd_lt_at ix,mlsd_fv "LT"; mlsd_ins_at `0`,mlsd_fv "INs";
           mk_comb(mlsd_NZ,ix),mlsd_fv "N0"; mlsd_frob,mlcw_fr]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of the level of index ix < nl that need no object of the      *)
(* level (lt: ix < nl; tw: the clauses of the line chain; lv0: the clauses   *)
(* of the first chain at 0; zlev, scale: the facts on NZ; zs: the scalars zl *)
(* j are not 0 and their squares are not tl j; ch: the line primes; d1: p    *)
(* divides NI 0): squares (L1), diamonds (L2), the primes of line type, the  *)
(* inserted primes, the level equation, the four clauses on the level; then  *)
(* p divides the level exactly once. Also the arithmetic of the level and    *)
(* its common antecedent.                                                    *)
(* ------------------------------------------------------------------------- *)

let mlsl_level_facts (pool:thm list) (cvs:term list) (ml:thm list)
      (lv0:thm list) (tw:thm list) (zlev:thm) (scale:thm) (zs:thm)
      (ch:thm) (d1:thm) (ix:term) (lt:thm) =
  let nl = `nl:num` and zero = `0` in
  let le = MP (SPECL [ix; nl] LT_IMP_LE) lt in
  let l0 = mlrsqt_var cvs "l0" in
  let names0 = mlsd_lev_names cvs zero in
  let nI = assoc "N" names0 and tbI = assoc "thetabar" names0 in
  let f0 i = mlrsqt_from_pool lv0
    (mlsd_lev_sub cvs zero (mlsd_z (el i mlsd_level_clauses))) in
  let tgt i = mlsl_sub l0 ix (el i mlsd_level_clauses) in
  let levk = CONJUNCTS(MP (SPEC ix (el 8 tw)) le)
  and antk = CONJUNCTS(MP (SPEC ix (el 9 tw)) le) in
  let prm = mlrsqt_from_pool pool `prime p` in
  (* squares, diamonds *)
  let l1 = mlrsqt_mp [el 5 levk; el 6 levk; SPEC ix (el 3 tw); f0 19]
    (ISPECL [mlsd_NL; nI; `p:num`; `k:K ring`; mlsl_tbL; tbI; ix]
            MLC2_LINE_L1) in
  let d,db = dest_forall(tgt 20) in
  let l2 = GEN d (DISCH (lhand db) (MP (SPECL [ix; d] (el 5 tw)) lt)) in
  (* the primes of line type: the tl j from ix on, and p *)
  let j = `j:num` in
  let hj = ASSUME `j < nl` in
  let chj = CONJUNCTS(MP (SPEC j ch) hj) in
  let tls0 = GEN j (DISCH (concl hj) (CONJ (el 0 chj) (el 3 chj))) in
  let ltl = mlrsqt_mp [el 3 levk; el 5 levk; tls0; SPEC ix (el 2 tw); zs]
    (ISPECL [mlsd_NL; `tl:num->num`; nl; nI; `k:K ring`; mlsl_tbL;
             `zl:num->K`; `p:num`; ix] MLC2_LINE_LT) in
  let t2p = MP (SPECL [ix; `p:num`] (el 3 tw)) d1 in
  let nzp = el 3 (CONJUNCTS(MP (SPEC `p:num` (f0 22))
    (prove(`(p:num) IN {p}`,REWRITE_TAC[IN_SING])))) in
  let pdk = MP (SPEC ix (el 12 tw)) le and p2k = MP (SPEC ix (el 13 tw)) le in
  let ltc = mlsd_prove(tgt 22,
    X_GEN_TAC `t:num` THEN REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [REWRITE_TAC[t2p] THEN REPEAT CONJ_TAC THENL
       [ACCEPT_TAC prm; ACCEPT_TAC pdk; ACCEPT_TAC p2k; ACCEPT_TAC nzp];
      MATCH_MP_TAC ltl THEN FIRST_ASSUM ACCEPT_TAC]) in
  (* the inserted primes *)
  let insf = SPECL [`qi:num->num`; `ni:num`; zero] MLSD_INSERTED_FINITE in
  let insp0 = f0 43 in
  let insp = mlsd_prove(tgt 43,
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN MP_TAC(SPEC `q:num` insp0) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC nI THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC (el 1 levk)]) in
  (* the level equation and the four clauses on the level *)
  let leveq = MP (SPEC ix scale) le in
  let x63 = prove(tgt 61,REWRITE_TAC[IN_INSERT]) in
  let sqf,cop =
    mlsl_nz_at pool ml (CONJUNCTS(MP (SPEC ix zlev) le)) ix in
  let ec0 = f0 64 in
  let l1v,eb = dest_forall(concl ec0) in
  let he = ASSUME(lhand eb) in
  let ec = GEN l1v (DISCH (concl he)
    (TRANS (MP (SPECL [ix; l1v] (el 4 tw)) (CONJUNCT2 he))
           (MP (SPEC l1v ec0) he))) in
  [l1; l2; ltc; insf; insp; leveq; x63; sqf; cop; ec; pdk; p2k],levk,antk;;

(* ------------------------------------------------------------------------- *)
(* The objects of the level of index ix < nl (f1: the facts of the first     *)
(* group; levk, antk: the arithmetic and the common antecedent of the level; *)
(* frk0: the facts on the level NI 0; ftr: the traces of r are the values of *)
(* the character of the level): a corner realization (ML_T1_CORNER), the     *)
(* image ring of its module, the datum of the representation; then the       *)
(* clause on the primes that divide the level once outside the primes of     *)
(* line type (such a prime divides NI 0 once and is not p: it lies in Smin,  *)
(* where r is ramified), the Frobenius set and the generation of the local   *)
(* Hecke algebra. Result: the three existence theorems with their bodies in  *)
(* the variables of a level, and the pool of the level.                      *)
(* ------------------------------------------------------------------------- *)

let mlsl_level_objs (pool:thm list) (cvs:term list) (frk0:thm list)
      (f1:thm list) (levk:thm list) (antk:thm list) (ftr:thm) (ix:term) =
  let l0 = mlrsqt_var cvs "l0" in
  let names = mlsl_names l0 ix in
  let nk = assoc "N" names and thk = assoc "theta" names in
  (* the corner realization *)
  let cex = mlrsqt_use [] (antk @ pool) names ML_T1_CORNER in
  let cb = (let xs,b = strip_exists(concl cex) in
            vsubst (zip mlsl_corner_vars xs) b) in
  let cths = CONJUNCTS(ASSUME cb) in
  let pool1 = cths @ antk @ f1 @ pool in
  let cnames = names @ map (fun v -> fst(dest_var v),v) mlsl_corner_vars in
  (* the image ring of the module of the level *)
  let cmod = hd cths in
  let tha = rand(rator(concl cmod)) in
  let mok,etk = dest_pair(rand(concl cmod)) in
  let imex = MP (ISPECL [tha; mok; etk] MLC2_IMAGE_RING_EXISTS) cmod in
  let ib = (let xs,b = strip_exists(concl imex) in
            vsubst (zip mlsl_ring_vars xs) b) in
  (* the datum of the representation *)
  let rho = INST [nk,mlsd_fv "N"; mlsd_sp2,mlsd_fv "sp"; thk,mlsd_fv "theta"]
                 mlsd_rho_level_th in
  let rex = mlrsqt_mp (ftr :: pool1) rho in
  let rb = (let x,b = dest_exists(concl rex) in vsubst [mlcw_rt,x] b) in
  let rths = CONJUNCTS(ASSUME rb) in
  (* the Frobenius set and the generation *)
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (el 0 rths)
  and tr = mlrsqt_first_consequent (el 2 rths)
  and places = mlrsqt_use [] pool
    ["qb",`qb:A ring`; "pv",`Vq:num->A->bool`; "pm",`M:num->A->bool`;
     "sp",mlsd_sp2] MLRSQT_PLACES
  and coeff = CONJUNCTS(mlrsqt_use [] pool
    ["l",mlsd_o; "k",`k:K ring`; "pl",`pl:R->K`] MLRSQT_COEFF_FACTS) in
  let gen = CONJUNCTS(mlrsqt_use [] ([hom; tr; places] @ coeff @ pool1)
    (["k",`qb:A ring`; "kf",`k:K ring`; "rT",mlcw_rt] @ cnames)
    MLT1_RHO_TRACES_GENERATE) in
  (* the primes that divide the level once, outside the primes of line type *)
  let l3i =
    let th0 = INST_TYPE [`:A`,`:Q`] ML_T1_LEVEL_L3_LT in
    mlrsqt_spec []
      (cnames @ ["qb",`qb:A ring`; "rbar",`r:(A->A)->K^2^2`;
                 "LT",mlsd_lt_at ix]) th0 in
  let ants = conjuncts(lhand(concl l3i)) in
  let l3tp = prove(el 21 ants,REWRITE_TAC[IN_INSERT]) in
  let primes0 = el 1 frk0 and qsq0 = el 5 frk0 in
  let ram25 = mlrsqt_from_pool pool
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
               I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q` in
  let ram = mlsd_prove(el 44 ants,
    X_GEN_TAC `t:num` THEN
    REWRITE_TAC[IN_INSERT; IN_ELIM_THM; DE_MORGAN_THM; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC ram25 THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(SPEC `t:num` (el 2 levk)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
     [MP_TAC(SPEC `t:num` primes0) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
        (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPEC `j:num` qsq0) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      ASM_MESON_TAC[DIVIDES_TRANS; el 1 levk];
      ASM_MESON_TAC[]]) in
  let tr1 = mlsd_prove(el 43 ants,
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] ftr) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]) in
  let l3 = mlrsqt_mp ([l3tp; ram; tr1] @ pool1) l3i in
  (cex,cb),(imex,ib),(rex,rb),
  (gen @ [l3] @ CONJUNCTS(ASSUME ib) @ rths @ pool1);;

(* ------------------------------------------------------------------------- *)
(* THE LEVELS OF THE SECOND CHAIN. The statement of the level of index ix:   *)
(* there are objects (corner, image ring, representation) that are the       *)
(* letters ws0 of the first chain at 0 when ix = nl and have the clauses of  *)
(* a level other than the four on the point of the image ring.               *)
(* ------------------------------------------------------------------------- *)

let mlsl_junction_tm (ws0:term list) (ix:term) =
  mk_imp(mk_eq(ix,`nl:num`),
         list_mk_conj(map2 (fun v w -> mk_eq(v,w)) mlsl_obj_vars ws0));;

let mlsl_level_clauses_tm (l0:term) (ix:term) =
  list_mk_conj
   (map (fun i -> mlsl_sub l0 ix (el i mlsd_level_clauses)) mlsd_nopoint);;

let mlsl_level_tm (l0:term) (ws0:term list) (ix:term) =
  list_mk_exists(mlsl_obj_vars,
    mk_conj(mlsl_junction_tm ws0 ix,mlsl_level_clauses_tm l0 ix));;

(* Below the index nl (lt: ix < nl): the objects exist with the clauses; the *)
(* clause on the index nl is void.                                           *)

let mlsl_level_below (pool:thm list) (cvs:term list) (ml:thm list)
      (lv0:thm list) (frk0:thm list) (tw:thm list) (zlev:thm) (scale:thm)
      (zs:thm) (ch:thm) (d1:thm) (ws0:term list) (ix:term) (lt:thm) =
  let l0 = mlrsqt_var cvs "l0" in
  let le = MP (SPECL [ix; `nl:num`] LT_IMP_LE) lt in
  let f1,levk,antk =
    mlsl_level_facts pool cvs ml lv0 tw zlev scale zs ch d1 ix lt in
  let ftr = MP (SPEC ix (el 11 tw)) le in
  let (cex,cb),(imex,ib),(rex,rb),pool2 =
    mlsl_level_objs pool cvs frk0 f1 levk antk ftr ix in
  let all = mlrsqt_from_pool pool2 (mlsl_level_clauses_tm l0 ix) in
  let jn = mlsd_prove(mlsl_junction_tm ws0 ix,
    DISCH_THEN(fun th -> MP_TAC lt THEN REWRITE_TAC[th; LT_REFL])) in
  let th1 = itlist SIMPLE_EXISTS mlsl_obj_vars (CONJ jn all) in
  mlc2_chooses mlsl_corner_vars cex
    (mlc2_chooses mlsl_ring_vars imex (mlc2_chooses [mlcw_rt] rex th1));;

(* At the index nl: the clauses are those of the first chain at 0 (lv0),     *)
(* after NL nl = NI 0, NZ nl = N0 * p, thL nl = thI 0, tbL nl = tbI 0 (eqs)  *)
(* and "the primes of line type from nl on are p alone".                     *)

let mlsl_level_top (cvs:term list) (sks:term list) (lv0:thm list)
      (eqs:thm list) (ws0:term list) =
  let l0 = mlrsqt_var cvs "l0" and nl = `nl:num` in
  let top = SPECL [`tl:num->num`; nl; `p:num`] MLSD_LINE_SET_TOP in
  let wsub = vsubst (zip ws0 mlsl_obj_vars) in
  let clause i =
    let g = wsub (mlsl_sub l0 nl (el i mlsd_level_clauses)) in
    let eq = PURE_REWRITE_CONV (top :: eqs) g in
    EQ_MP (SYM eq) (mlrsqt_from_pool lv0 (rand(concl eq))) in
  let jn = prove(wsub (mlsl_junction_tm ws0 nl),REWRITE_TAC[]) in
  let body = mk_conj(mlsl_junction_tm ws0 nl,mlsl_level_clauses_tm l0 nl) in
  mljt_exists_list mlsl_obj_vars ws0 body
    (CONJ jn (end_itlist CONJ (map clause mlsd_nopoint)));;

(* Every index ix <= nl, by the two cases; the objects as functions of the   *)
(* index (the letters fs). Result: the theorem of the levels at the letters, *)
(* with the bodies of the choices as hypotheses, and the choices.            *)

let mlsl_levels_all (pool:thm list) (cvs:term list) (sks:term list)
      (ml:thm list) (lv0:thm list) (frk0:thm list) (tw:thm list) (zlev:thm)
      (scale:thm) (zs:thm) (ch:thm) (d1:thm) (eqs:thm list)
      (ws0:term list) (fs:term list) =
  let ix = mlsd_jx and nl = `nl:num` in
  let l0 = mlrsqt_var cvs "l0" in
  let lt = ASSUME (vsubst [ix,`ix:num`] `ix < nl`)
  and le = ASSUME (vsubst [ix,`ix:num`] `ix <= nl`)
  and eq = ASSUME (mk_eq(ix,nl)) in
  let below = mlsl_level_below pool cvs ml lv0 frk0 tw zlev scale zs ch d1
                               ws0 ix lt in
  let top = mlsl_level_top cvs sks lv0 eqs ws0 in
  let pabs = mk_abs(ix,mlsl_level_tm l0 ws0 ix) in
  let at_top = EQ_MP (SYM (mlc2_beta_at [pabs] (AP_TERM pabs eq))) top in
  let cases = EQ_MP (SPECL [ix; nl] LE_LT) le in
  let th = GEN ix (DISCH (concl le) (DISJ_CASES cases below at_top)) in
  mlsd_skolems fs th;;

(* ------------------------------------------------------------------------- *)
(* THE FIRST CHAIN, as in CHAIN2_INSERT_POINTS_STRICT: the context of the    *)
(* levels with the points piI of the image rings and the newform of the      *)
(* points. Result: the context; the letters of the statement with their      *)
(* witnesses (in front: NI and the letters of the first chain; at the end:   *)
(* l0, bs, thm); the clauses of the first chain as terms in the              *)
(* letters, and theorems from which they follow at the witnesses; the rule   *)
(* that discharges the choices of the context and the frame.                 *)
(* ------------------------------------------------------------------------- *)

let mlsl_first_chain () =
  let (bex,bvs,bb,cex,cvs,cb),(skex,bsv),(lth2,chs,sks),pool,bths,cths,ml,
      lfr,(k28,ss,q3) = mlsd_levels_ctx () in
  let cv s = mlrsqt_var cvs s and lv s = mlrsqt_var mlsd_ins_letters s in
  let kk = mlsd_kk and ni = `ni:num` in
  let sj = mk_comb(`SUC`,kk) in
  let allp,lvm = mlsd_points_all pool cvs bths cths ss lth2 sks in
  let piI = lv "piI" in
  let sk = mljd_skolem1 allp in
  let g2 = (let fv,fb = dest_exists(concl sk) in
            ASSUME(vsubst [piI,fv] fb)) in
  let newex,nws = mlsd_point_newform pool cths lvm in
  let nths = CONJUNCTS(ASSUME(snd(strip_exists(concl newex)))) in
  let le = ASSUME (vsubst [kk,`ix:num`] `ix <= ni`)
  and lt = ASSUME (vsubst [kk,`ix:num`] `ix < ni`) in
  let pk = CONJUNCTS(MP (SPEC kk g2) le) in
  let lvk = CONJUNCTS(MP (SPEC kk lth2) le) in
  let c51 = mlsd_point_newp cvs sks cths lvk nws nths (mk_comb(piI,kk))
              (el 3 pk) kk le in
  let hle = MP (SPECL [kk; ni] LT_IMP_LE) lt
  and sle = EQ_MP (SYM(SPECL [kk; ni] LE_SUC_LT)) lt in
  let vJ = el 3 (CONJUNCTS(MP (SPEC kk g2) hle))
  and vS = el 3 (CONJUNCTS(MP (SPEC sj g2) sle)) in
  let l1,vb = dest_forall(concl vJ) in
  let hv = ASSUME(lhand vb) in
  let r8 = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 vJ) hv) (SYM(MP (SPEC l1 vS) hv)))) in
  let lks = CONJUNCTS(MP (SPEC kk (el 8 cths)) lt) in
  let vsA = mlsd_NI :: mlsd_ins_letters
  and vsT = [mlsd_fv "l0"; bsv; mlsd_thm] in
  let wsA = map cv ["NI"; "thI"; "tbI"; "eTI"; "BI"; "nI"; "esI"; "msI";
                    "i0I"; "pikI"; "eI"] @
            [el 0 sks; el 1 sks; el 2 sks; piI; el 3 sks]
  and wsT = [cv "l0"; bsv; cv "thm"] in
  let wsub = vsubst (zip (wsA @ wsT) (vsA @ vsT)) in
  let lev_tm = list_mk_conj (map (mlsd_at_ins kk) mlsd_level_clauses)
  and rung_tm = list_mk_conj (map (mlsd_rung_ins kk) mlsd_sq_link) in
  let lev66 = GEN kk (DISCH (concl le)
    (mlrsqt_from_pool (c51 :: pk @ lvk) (wsub lev_tm)))
  and rg8 = GEN kk (DISCH (concl lt)
    (mlrsqt_from_pool (r8 :: lks) (wsub rung_tm))) in
  let mn = mlsd_min_facts pool cths ml lfr in
  let terms =
    [el 0 mlsd_levels; el 1 mlsd_levels;
     mlsd_all kk `ix <= ni` lev_tm; mlsd_all kk `ix < ni` rung_tm] @
    map (mlsd_at_ins ni) mlsd_min_extra in
  let close (th1:thm) =
    let th2 = CHOOSE (piI,sk) (mlc2_chooses nws newex th1) in
    let th3 = itlist (fun (f,ex) th -> CHOOSE (f,ex) th) chs th2 in
    let th4 = CHOOSE (bsv,skex) th3 in
    let th5 = mlc2_chooses bvs bex (mlc2_chooses cvs cex th4) in
    GENL mlsd_fvars (DISCH mlsd_frame th5) in
  (pool,cvs,sks,bths,cths,ml,lfr,ss,lth2,g2,nws,nths,piI),
  (vsA,wsA,vsT,wsT),(terms,[lev66; rg8] @ mn @ cths),close;;

(* A theorem of the chains: there are the letters vs (witnesses ws) with the *)
(* clauses terms, which follow from thms at the witnesses; inner discharges  *)
(* the choices of the second chain, close those of the first and the frame.  *)

let mlsl_theorem (name:string) (vs:term list) (ws:term list)
      (terms:term list) (thms:thm list) (inner:thm->thm) (close:thm->thm) =
  let body = list_mk_conj terms in
  let thb = mlrsqt_from_pool thms (vsubst (zip ws vs) body) in
  let th = close (inner (mljt_exists_list vs ws body thb)) in
  if frees(concl th) = [] && hyp th = [] then th
  else failwith (name ^ ": hypotheses or free variables");;


(* ------------------------------------------------------------------------- *)
(* THE SECOND CHAIN WITHOUT ITS POINTS, in the context of the first chain.   *)
(* Result: the facts (the clauses tw of the line chain; lv0, frk0 the level  *)
(* NI 0; the theorem lth of the levels at the letters); the letters of the   *)
(* statement; the clauses as terms with the theorems from which they follow  *)
(* (the levels NL, NZ; at every jx <= nl the clauses of a level without the  *)
(* point; at every jx < nl the clauses of a rung without the point; the      *)
(* letters at nl are those of the first chain at 0); the rule that           *)
(* discharges the choices.                                                   *)
(* ------------------------------------------------------------------------- *)

let mlsl_nopoint_letters =
  map (fun i -> el i mlsd_ln_letters) ((2--12) @ [14]);;

let mlsl_second_chain (pool:thm list) (cvs:term list) (sks:term list)
      (bths:thm list) (cths:thm list) (ml:thm list) (lfr:thm) (ss:thm)
      (lth2:thm) =
  let zero = `0` and nl = `nl:num` and jx = mlsd_jx in
  let le0 = SPEC `ni:num` LE_0 in
  let lv0 = CONJUNCTS(MP (SPEC zero lth2) le0)
  and frk0 = CONJUNCTS(MP (SPEC zero lfr) le0) in
  let f0 i = mlrsqt_from_pool lv0
    (mlsd_lev_sub cvs zero (mlsd_z (el i mlsd_level_clauses))) in
  let ln,zs = mlsl_zs pool cvs sks lv0 in
  let twex,(d1,d2,dv0),cx =
    mlsl_twin_at pool cvs sks bths cths ss lv0 frk0 ln in
  let tws = [mlsd_NL; mlsl_tbL; mlsl_thL] in
  let twb = (let xs,b = strip_exists(concl twex) in vsubst (zip tws xs) b) in
  let tw = CONJUNCTS(ASSUME twb) in
  let ch = cx "ch" in
  let (nzex,zb),(z1,z2,zlev,scale) =
    mlsl_nz pool ch dv0 (f0 2) (el 0 tw) (el 1 tw) (f0 51) in
  let names0 = mlsd_lev_names cvs zero in
  let ws0 = map (fun s -> assoc s names0)
                ["eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"] @
            map (fun f -> mk_comb(f,zero)) sks in
  let lth,chs = mlsl_levels_all pool cvs sks ml lv0 frk0 tw zlev scale zs ch
    d1 [el 0 tw; z1; el 7 tw; el 6 tw] ws0 mlsl_nopoint_letters in
  (* the clauses at the letters *)
  let le = ASSUME (vsubst [jx,`ix:num`] `ix <= nl`)
  and lt = ASSUME (vsubst [jx,`ix:num`] `ix < nl`) in
  let lev62 = GEN jx (DISCH (concl le) (CONJUNCT2 (MP (SPEC jx lth) le))) in
  let rung6 = map (fun i -> el i mlsd_ln_link) [0; 1; 2; 3; 4; 6] in
  let rung_tm = list_mk_conj (map (mlsd_rung_ln jx) rung6) in
  let rg6 = GEN jx (DISCH (concl lt) (mlrsqt_from_pool
    (MP (SPEC jx (el 16 tw)) lt :: CONJUNCTS(MP (SPEC jx (el 10 tw)) lt))
    rung_tm)) in
  let jn = MP (CONJUNCT1 (MP (SPEC nl lth) (SPEC nl LE_REFL))) (REFL nl) in
  let terms =
    map (fun i -> el i mlsd_levels) [2; 3; 4; 5] @
    [mlsd_all jx `ix <= nl` (list_mk_conj
       (map (fun i -> mlsd_at_ln jx (el i mlsd_level_clauses))
            mlsd_nopoint));
     mlsd_all jx `ix < nl` rung_tm] @
    map (fun i -> el i mlsd_junction) ((0--12) @ [14])
  and thms = [el 0 tw; el 1 tw; z1; z2; lev62; rg6; el 7 tw; el 6 tw] @
             CONJUNCTS jn in
  let inner (th:thm) =
    mlc2_chooses tws twex (CHOOSE (mlsd_NZ,nzex)
      (itlist (fun (f,ex) th -> CHOOSE (f,ex) th) chs th)) in
  (tw,lv0,frk0,lth,(z1,z2,zlev,scale),(d1,d2,dv0),cx),
  ([mlsd_NL; mlsd_NZ; mlsl_thL; mlsl_tbL] @ mlsl_nopoint_letters),
  (terms,thms),inner;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_line_saved_interface;;
type_invention_error := ml_rt_chain2_strict_line_saved_tie;;
