(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, fourth part: THE POINTS OF   *)
(* THE IMAGE RINGS OF THE CHAIN OF THE PRIMES INSERTED WITH THEIR SQUARES.   *)
(*                                                                           *)
(* STATEMENT.                                                                *)
(*  CHAIN2_INSERT_POINTS_STRICT   under the frame of the lift: the letters   *)
(*    of the first chain, with the points piI kk of the image rings, such    *)
(*    that at every level ALL the 65 clauses of the statement of the data    *)
(*    hold and consecutive levels are tied by the eight clauses of a rung;   *)
(*    the fourteen clauses of the minimal level; the newform of the chain.   *)
(*                                                                           *)
(* HOW THE PROOF GOES. By rules, in the context of CHAIN2_INSERT_LEVELS_     *)
(* STRICT (FLT/ml_rt_chain2_strict_levels.ml), whose image rings and         *)
(* representations are functions of the index. At every level the newform    *)
(* f1 with e1 gives a point piU of the local Hecke algebra over O (MLJD_     *)
(* LEVEL_POINT). It kills the annihilator of the module of the level: at the *)
(* minimal level N0 * p because the local Hecke algebra acts faithfully      *)
(* (ML_T1_CORNER_FAITHFUL; its clause on the primes that divide the level    *)
(* once holds at p by ML_T1_LEVEL_L3_AT_P, where "no congruent newform of a  *)
(* level prime to p" is ML_T1_NOLOW_OF_RM_SQF at the squarefree level N0 *   *)
(* p); at the other levels by induction downwards on the index: the point of *)
(* the image ring of the index SUC kk has a nonzero eigenspace (ML_T1_       *)
(* CORNER_RANK_LN), the rung gives an injective map of the modules that      *)
(* commutes with the T_l1 (MLRSQ_RUNG_MAPS_UP), and a point of the           *)
(* index kk with the same values kills the annihilator (MLC3_POINT_          *)
(* TRANSFER). So piU factors through the map to the image ring (MLC3_IMAGE_  *)
(* POINT_EXISTS): the factor is the point of the image ring; the clause on   *)
(* its annihilator is MLT1B_POINT_CLAUSES at the composition with MLRLNT_    *)
(* IMAGE_ANNIHILATOR. The newform of the points is that of the point of the  *)
(* minimal level (MLT1B_POINT_NEWFORM): its level divides N0 * p, so it is   *)
(* prime to the inserted primes, and its eigenvalues under its monomorphism  *)
(* are the values of the points of all the levels.                           *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* CHAIN2_INSERT_LEVELS_STRICT with its rules (mlsd_ctx, mlsd_lev_names,     *)
(* mlsd_lev_sub, mlsd_levels_frame, mlsd_rung_all, mlsd_level_thm, mlsd_     *)
(* skolems, mlsd_min_facts); in its closure the statement of the data, the   *)
(* lemmas MLJD_LEVEL_POINT, MLJD_DOWN_INDUCT, MLJD_LEVEL_DIVIDES, MLJD_HOM_  *)
(* CARRIER, ML_T1_RING, ML_T1_LEVEL_L3_AT_P, ML_T1_CORNER_FAITHFUL, ML_T1_   *)
(* CORNER_RANK_LN, MLT1B_POINT_CLAUSES, MLT1B_POINT_NEWFORM, MLRLNT_IMAGE_   *)
(* ANNIHILATOR, MLRSQ_HECKE_LOCAL_FACTS, MLT1_TTL, MLT1_TTL_CARRIER, ML_T1_  *)
(* NOLOW_OF_RM_SQF, the term mljt_bad_in_sp and the rules of the combined    *)
(* chain (mlc2_qc, mlc2_combined_clause, mlc2_chooses, mlc2_beta_at).        *)

let ml_rt_chain2_strict_point_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_levels.ml";;
(* MLC3_POINT_TRANSFER, MLC3_IMAGE_POINT_EXISTS.                             *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_point.ml";;
(* MLRSQ_RUNG_MAPS_UP.                                                       *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_rungsq_up.ml";;

let ml_rt_chain2_strict_point_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. THE CONTEXT OF THE LEVELS AND THE POINT OF ONE LEVEL, by       *)
(* rules.                                                                    *)
(* ========================================================================= *)

(* The context: that of the chain (frame, base, core), the integral domain   *)
(* O, the skew family, and the theorem of the levels with the image rings    *)
(* and the representations as functions of the index (the bodies of these    *)
(* choices are hypotheses; chs discharges them).                             *)

let mlsd_levels_ctx () =
  let (bex,bvs,bb,cex,cvs,cb),pool,bths,cths,ml = mlsd_ctx () in
  let lv s = mlrsqt_var mlsd_ins_letters s in
  let _,ss,q3 = mlsd_sp2_facts in
  let k28 = hd pool in
  let ring3 = ["l",mlsd_o; "k",`k:K ring`; "pl",`pl:R->K`; "p",`p:num`] in
  let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
              (mlrsqt_from_pool pool `PID (O:R ring)`)
  and coeff = CONJUNCTS(mlrsqt_use [] pool ring3 MLRSQT_COEFF_FACTS)
  and nonu = CONJUNCT2(mlrsqt_use [] pool ring3 MLJD_RESIDUE_CHAR_NONUNIT) in
  let skex = mlrsqt_use [] ([dom; nonu] @ coeff @ pool) ring3
               ML_TPAIR_Q1A_SKEW in
  let bsv = mlsd_fv "bs" in
  let skb = (let x,b = dest_exists(concl skex) in ASSUME (vsubst [bsv,x] b)) in
  let lfr = mlsd_levels_frame pool cvs in
  let rungs = mlsd_rung_all (el 8 cths) in
  let lth =
    mlsd_level_thm (skb :: pool) cvs bths cths ml lfr rungs k28 ss q3 in
  let sks = map lv ["TiI"; "sTI"; "eII"; "rHI"] in
  let lth2,chs = mlsd_skolems sks lth in
  (bex,bvs,bb,cex,cvs,cb),(skex,bsv),(lth2,chs,sks),
  ([dom] @ coeff @ [skb] @ pool),bths,cths,ml,lfr,(k28,ss,q3);;

(* The homomorphism e1 on the coefficients of the newform outside the set of *)
(* primes of the two chains (tm: the statement, read off the theorem on the  *)
(* point of a level; hsm: e1 on the coefficients outside Smin).              *)

let mlsd_e1sp (tm:term) (hsm:thm) (ss:thm) =
  let s0 = rand(fst(dest_pair(rand(rator(concl hsm))))) in
  let nin = mk_neg(mlsd_inq `q:num` mlsd_sp2) in
  mlsd_prove(tm,
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC s0 THEN CONJ_TAC THENL [ACCEPT_TAC hsm; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC nin THEN REWRITE_TAC[] THEN MATCH_MP_TAC ss THEN
    FIRST_ASSUM ACCEPT_TAC);;

(* N0 * p divides the level of index ix (le: ix <= ni).                      *)

let mlsd_min_divides (cths:thm list) (ix:term) (le:thm) =
  let dv = MP (SPEC ix
    (CONJUNCT1(MATCH_MP MLJD_LEVEL_DIVIDES (el 1 cths)))) le in
  EQ_MP (AP_THM (AP_TERM `(divides):num->num->bool` (el 0 cths))
                (rand(concl dv))) dv;;

(* The point of the local Hecke algebra of the level of index ix with the    *)
(* values of the newform (MLJD_LEVEL_POINT): lvp = the clauses of the level, *)
(* le: ix <= ni. Result: the existence theorem (four clauses: a homomorphism *)
(* to O, the identity on O, it reduces to the character, its values at the   *)
(* T_l1 are e1 of the eigenvalues).                                          *)

let mlsd_level_point (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ss:thm) (lvp:thm list) (ix:term) (le:thm) =
  let names = mlsd_lev_names cvs ix in
  let dvk = mlsd_min_divides cths ix le in
  let l1 = `l1:num` in
  let hv = mk_conj(`prime l1`,mk_neg(mlsd_inq l1 mlsd_sp2)) in
  let veq = GEN l1 (DISCH hv
    (SYM (MP (SPEC l1 (SPEC ix (el 9 cths))) (CONJ le (ASSUME hv))))) in
  let pi = mlrsqt_spec []
    (["M0",mlsd_n0p; "l",mlsd_o; "e1",mlsd_e1; "f1",`f1:complex->complex`] @
     names) MLJD_LEVEL_POINT in
  let e1sp = mlsd_e1sp (el 19 (conjuncts(lhand(concl pi)))) (el 3 bths) ss in
  mlrsqt_mp ([dvk; veq; e1sp] @ lvp @ pool) pi;;

(* ------------------------------------------------------------------------- *)
(* The bad primes of the curve lie in the set of primes of the two chains    *)
(* (the frame says it of the combined chain).                                *)
(* ------------------------------------------------------------------------- *)

let mlsd_bad_sp2 (pool:thm list) =
  let b0 = INST [`nl + ni`,`ni:num`; mlc2_qc,`qi:num->num`] mljt_bad_in_sp in
  let hyps = lhand(concl b0) in
  let b1 = MP b0 (mlrsqt_from_pool
    (map (mlc2_combined_clause pool) (conjuncts hyps)) hyps) in
  let q,b = dest_forall(concl b1) in
  let h = lhand b in
  let sub = PURE_REWRITE_RULE[SUBSET]
    (SPECL [`Smin:num->bool`; `qi:num->num`; `ni:num`; `tl:num->num`;
            `nl:num`] MLSD_COMBINED_SUBSET) in
  GEN q (DISCH h (MP (SPEC q sub) (MP (SPEC q b1) (ASSUME h))));;

(* The traces of r at the Frobenius elements outside the set of primes are   *)
(* the values of the character of a level (vals: the values of the character *)
(* at the T_q under le; k27: the residues of the eigenvalues of the newform  *)
(* are the traces of r).                                                     *)

let mlsd_trace_tac (vals:thm) (k27:thm) (ss:thm) (le:thm) : tactic =
  let nin = mk_neg(mlsd_inq `q:num` mlsd_sp2) in
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN MP_TAC(SPEC `q:num` vals) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC le; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC k27 THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN DISCH_TAC THEN
  UNDISCH_TAC nin THEN REWRITE_TAC[] THEN MATCH_MP_TAC ss THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* The minimal level (the index ni; lvp = its clauses): the clause on the    *)
(* primes that divide the level once holds at ALL of them. At t = p it is    *)
(* ML_T1_LEVEL_L3_AT_P, whose hypothesis "no congruent newform of a level    *)
(* prime to p" is ML_T1_NOLOW_OF_RM_SQF at the squarefree level N0 * p and   *)
(* the set of primes of the two chains. Result: the local Hecke algebra of   *)
(* the minimal level acts faithfully on its module (ML_T1_CORNER_FAITHFUL).  *)

let mlsd_min_faithful (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ss:thm) (lvp:thm list) =
  let ni = `ni:num` in
  let le = SPEC ni LE_REFL in
  let names = mlsd_lev_names cvs ni in
  let l3g = INST_TYPE [`:A`,`:Q`] ML_T1_LEVEL_L3_AT_P in
  let l3i = mlrsqt_spec []
    (names @ ["qb",`qb:A ring`; "rbar",`r:(A->A)->K^2^2`]) l3g in
  let hy = conjuncts(lhand(concl l3i)) in
  let tr = mlsd_prove(el 42 hy,
    mlsd_trace_tac (SPEC ni (el 9 cths)) (el 4 bths) ss le) in
  (* no congruent newform of a level prime to p *)
  let px = hd(snd(dest_type(type_of(fst(dest_forall(el 43 hy)))))) in
  let o4 = mlrsqt_spec []
      ["qb",`qb:A ring`; "Lv",assoc "N" names; "spv",mlsd_sp2; "l",mlsd_o;
       "k",`k:K ring`; "pl",`pl:R->K`; "thetabar",assoc "thetabar" names]
      (INST_TYPE [px,`:P`] ML_T1_NOLOW_OF_RM_SQF) in
  let sqf = SUBS [SYM (el 0 cths)]
    (mlrsqt_from_pool lvp `squarefree (N0 * p)`) in
  let nolow = mlrsqt_mp ([sqf; mlsd_bad_sp2 pool] @ lvp @ pool) o4 in
  let l3p = mlrsqt_mp ([tr; nolow] @ lvp @ pool) l3i in
  (* the clause at all the primes; the faithfulness *)
  let fi = mlrsqt_spec [] names ML_T1_CORNER_FAITHFUL in
  let l3lt = mlrsqt_from_pool lvp
    (mlsd_lev_sub cvs ni (mlsd_z (el 21 mlsd_level_clauses))) in
  let l3 = mlsd_prove(el 21 (conjuncts(lhand(concl fi))),
    X_GEN_TAC `t:num` THEN ASM_CASES_TAC `t:num = p` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN ACCEPT_TAC l3p;
      MP_TAC(SPEC `t:num` l3lt) THEN ASM_REWRITE_TAC[IN_SING]]) in
  mlrsqt_mp ([l3] @ lvp @ pool) fi;;

(* ========================================================================= *)
(* Section 2. THE POINTS OF THE IMAGE RINGS, by rules.                       *)
(* ========================================================================= *)

(* The clauses on the point of the image ring of the level of index ix, in   *)
(* the letters of the level with the letter piTi for the point: the image    *)
(* ring, its map, its action and the representation are the functions sks of *)
(* the index. A term of a level at these letters; the values of the point at *)
(* the T_l1 (the eigenvalues of the newform under e1); the statement "the    *)
(* image ring has a point": a homomorphism to O, the identity on O, the      *)
(* clause on its annihilator, the values.                                    *)

let mlsd_pt_vars = map (mlsd_z o mlsd_fv) ["Ti"; "sT"; "eI"] @ [mlcw_rt];;
let mlsd_pt_piti = mlsd_z (mlsd_fv "piTi");;

let mlsd_pt_at (cvs:term list) (sks:term list) (ix:term) (tm:term) =
  vsubst (map2 (fun f v -> mk_comb(f,ix),v) sks mlsd_pt_vars)
         (mlsd_lev_sub cvs ix (mlsd_z tm));;

let mlsd_pt_val =
  let l1,b = dest_forall(el 7 mlsd_sq_link) in
  mk_forall(l1,mk_imp(lhand b,mk_eq(rand(rand b),
    mk_comb(mlsd_e1,`qcoefficient (&1) (f1:complex->complex) l1`))));;

let mlsd_pt_clauses (cvs:term list) (sks:term list) (ix:term) =
  map (mlsd_pt_at cvs sks ix)
      (map (fun i -> el i mlsd_level_clauses) [47; 48; 49] @ [mlsd_pt_val]);;

let mlsd_point_tm (cvs:term list) (sks:term list) (ix:term) =
  mk_exists(mlsd_pt_piti,list_mk_conj(mlsd_pt_clauses cvs sks ix));;

(* The facts of the level of index ix under le = |- ix <= ni: its clauses    *)
(* (lth2: the theorem of the levels), the clauses of ML_T1_RING, the point   *)
(* piU of the local Hecke algebra with the eigenvalues of the newform (its   *)
(* existence, and its four clauses under their assumption).                  *)

let mlsd_point_level (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ss:thm) (lth2:thm) (ix:term) (le:thm) =
  let names = mlsd_lev_names cvs ix in
  let lvp = CONJUNCTS(MP (SPEC ix lth2) le) in
  let ring = CONJUNCTS(mlrsqt_use [] (lvp @ pool) names ML_T1_RING) in
  let pex = mlsd_level_point pool cvs bths cths ss lvp ix le in
  let p0,pb = dest_exists(concl pex) in
  let piu = mk_var("piU",type_of p0) in
  let pths = CONJUNCTS(ASSUME(vsubst [piu,p0] pb)) in
  (names,lvp,ring,pex,piu,pths);;

(* The local Hecke algebra of a level, its structure map, its projection and *)
(* the module, read off the clauses of ML_T1_RING.                           *)

let mlsd_ring_parts (ring:thm list) =
  snd(dest_pair(rand(rator(concl(el 1 ring))))),rand(concl(el 1 ring)),
  rand(concl(el 6 ring)),rand(lhand(rand(concl(el 8 ring))));;

(* The point of the image ring of the index ix: kill = |- "piU kills the     *)
(* annihilator of the module of the level" (under the assumption of the      *)
(* clauses of piU). The point of the local algebra factors through the map   *)
(* to the image ring (MLC3_IMAGE_POINT_EXISTS); the factor is the identity   *)
(* on O and has the values of piU; the clause on its annihilator is that of  *)
(* the composition (MLT1B_POINT_CLAUSES, MLRLNT_IMAGE_ANNIHILATOR).          *)

let mlsd_point_down (pool:thm list) (cvs:term list) (sks:term list)
      (ix:term) (names,lvp,ring,pex,piu,pths) (kill:thm) =
  let ti = mk_comb(el 0 sks,ix) and st = mk_comb(el 1 sks,ix) in
  let (th,ht,pj,mo) = mlsd_ring_parts ring in
  let nik = assoc "N" names in
  let fex = mlrsqt_use [] (kill :: pths @ lvp)
    ["a",th; "b",ti; "l",mlsd_o; "f",st; "pt",piu; "G",mo;
     "s",assoc "eT" names] MLC3_IMAGE_POINT_EXISTS in
  let q0,qb = dest_exists(concl fex) in
  let pbv = mk_var("piB",type_of q0) in
  let qths = CONJUNCTS(ASSUME(vsubst [pbv,q0] qb)) in
  let fac = el 1 qths in
  let car hom tm inth = MP (SPEC tm (MATCH_MP MLJD_HOM_CARRIER hom)) inth in
  (* the identity on O *)
  let c,cb = dest_forall(concl(el 1 pths)) in
  let hc = ASSUME(lhand cb) in
  let c49 = GEN c (DISCH (concl hc)
    (TRANS (MP (SPEC (mk_comb(ht,c)) fac) (car (el 1 ring) c hc))
           (MP (SPEC c (el 1 pths)) hc))) in
  (* the reduction to the character *)
  let t,rb = dest_forall(concl(el 2 pths)) in
  let ht1 = ASSUME(lhand rb) in
  let red = GEN t (DISCH (lhand rb)
    (TRANS (AP_TERM `pl:R->K`
              (MP (SPEC (mk_comb(pj,t)) fac) (car (el 6 ring) t ht1)))
           (MP (SPEC t (el 2 pths)) ht1))) in
  (* the values at the T_l1 *)
  let l1,vb = dest_forall(concl(el 3 pths)) in
  let h3 = ASSUME(lhand vb) in
  let teq = MP (SPECL [nik; mlsd_sp2; l1] MLT1_TTL) h3 in
  let tcar = SUBS [teq]
    (mlrsqt_mp lvp (SPECL [nik; mlsd_sp2; l1] MLT1_TTL_CARRIER)) in
  let tl1 = rand(rator(concl tcar)) in
  let vals = GEN l1 (DISCH (lhand vb)
    (TRANS (MP (SPEC (mk_comb(pj,tl1)) fac) (car (el 6 ring) tl1 tcar))
           (MP (SPEC l1 (el 3 pths)) h3))) in
  (* the clause on the annihilator *)
  let epi = mlrsqt_from_pool lvp
    (mlsd_pt_at cvs sks ix (el 44 mlsd_level_clauses)) in
  let sth = CONJUNCT1(GEN_REWRITE_RULE I [ring_epimorphism] epi) in
  let comp = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth (el 0 qths))) in
  let pc = CONJUNCTS(mlrsqt_use_beta [] ([comp; c49; red] @ lvp @ pool)
    (names @ ["piT",rand(concl comp)]) MLT1B_POINT_CLAUSES) in
  let c50 = mlrsqt_use [] [el 1 pc; epi; el 0 qths]
    ["a",th; "b",ti; "l",mlsd_o; "f",st; "pt",pbv]
    MLRLNT_IMAGE_ANNIHILATOR in
  let all = mlrsqt_from_pool [el 0 qths; c49; c50; vals]
    (vsubst [pbv,mlsd_pt_piti] (list_mk_conj(mlsd_pt_clauses cvs sks ix))) in
  CHOOSE (piu,pex)
    (CHOOSE (pbv,fex) (EXISTS (mlsd_point_tm cvs sks ix,pbv) all));;

(* At the minimal level the point piU kills the annihilator of the module:   *)
(* the local Hecke algebra acts faithfully (faith), so the annihilator is 0. *)

let mlsd_kill_min (faith:thm) (piu:term) (pths:thm list) =
  let t,b = dest_forall(concl faith) in
  let t0 = MP (SPEC t faith) (ASSUME(lhand b)) in
  GEN t (DISCH (lhand b)
    (TRANS (AP_TERM piu t0) (MATCH_MP RING_HOMOMORPHISM_0 (el 0 pths))));;

(* ------------------------------------------------------------------------- *)
(* THE STEP from the level of index SUC kk to the level of index kk (under   *)
(* kk < ni): the image ring of SUC kk has a point piTi with the four         *)
(* clauses. Its eigenspace in the module of its level is not zero            *)
(* (ML_T1_CORNER_RANK_LN); the rung gives an injective map im of the modules *)
(* that commutes with the T_l1 (MLRSQ_RUNG_MAPS_UP, read at the upper        *)
(* level written NI (SUC kk) * qi kk EXP 2); so the point piU of the local   *)
(* Hecke algebra of the level kk, which has the values of piTi, kills the    *)
(* annihilator of the module of its level (MLC3_POINT_TRANSFER), and the     *)
(* image ring of kk has a point. Result: the step of the induction.          *)
(* ------------------------------------------------------------------------- *)

let mlsd_point_step (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ss:thm) (lth2:thm) (sks:term list) =
  let kk = mlsd_kk and ni = `ni:num` in
  let sj = mk_comb(`SUC`,kk) in
  let hlt = ASSUME (vsubst [kk,`ix:num`] `ix < ni`) in
  let hle = MP (SPECL [kk; ni] LT_IMP_LE) hlt in
  let sle = EQ_MP (SYM(SPECL [kk; ni] LE_SUC_LT)) hlt in
  let level = mlsd_point_level pool cvs bths cths ss lth2 in
  let (namesS,lvpS,ringS,_,_,_) = level sj sle in
  let (namesJ,lvpJ,ringJ,pexJ,piu,pthsJ) as lvJ = level kk hle in
  let piti = mlsd_pt_piti in
  let at i ix = mk_comb(el i sks,ix) in
  (* the point of the image ring of SUC kk; its eigenspace *)
  let ihyp = ASSUME(mlsd_point_tm cvs sks sj) in
  let iths = CONJUNCTS(ASSUME(list_mk_conj(mlsd_pt_clauses cvs sks sj))) in
  let eig = CONJUNCT1(mlrsqt_use [] (iths @ lvpS @ pool)
    (namesS @ ["LT",`{p:num}`; "Ti",at 0 sj; "sT",at 1 sj; "eI",at 2 sj;
               "piTi",piti]) ML_T1_CORNER_RANK_LN) in
  (* the maps of the rung *)
  let eqJ = MP (SPEC kk (el 1 cths)) hlt in
  let lkJ = CONJUNCTS(MP (SPEC kk (el 8 cths)) hlt) in
  let primed = map (fun (s,t) -> s ^ "'",t)
    (filter (fun (s,_) -> not(mem s ["N"; "sp"; "O"; "k"; "pl"; "l0"; "p"]))
            namesJ) in
  let maps = mlrsqt_use [] (lkJ @ map (SUBS [eqJ]) lvpJ @ lvpS @ pool)
    (namesS @ ["q",mk_comb(`qi:num->num`,kk)] @ primed)
    MLRSQ_RUNG_MAPS_UP in
  let io0,mb1 = dest_exists(concl maps) in
  let jo0,mb2 = dest_exists mb1 in
  let iov = mk_var("imS",type_of io0) and jov = mk_var("jmS",type_of jo0) in
  let mths = map (SUBS [SYM eqJ])
    (CONJUNCTS(ASSUME(vsubst [iov,io0; jov,jo0] mb2))) in
  (* the local Hecke algebras of the two levels *)
  let nS = assoc "N" namesS and nJ = assoc "N" namesJ in
  let hlJ = CONJUNCTS(mlrsqt_use [] (lvpJ @ pool)
    ["O",mlsd_o; "k",`k:K ring`; "pl",`pl:R->K`; "L",nJ; "sp",mlsd_sp2;
     "theta",assoc "theta" namesJ] MLRSQ_HECKE_LOCAL_FACTS) in
  let (thS,htS,pjS,moS) = mlsd_ring_parts ringS
  and (thJ,htJ,pjJ,moJ) = mlsd_ring_parts ringJ in
  (* the T_l1 of the level SUC kk in its local algebra; im commutes *)
  let i = `i:num` in
  let pI = mk_conj(`prime i`,mk_neg(mlsd_inq i mlsd_sp2)) in
  let hk n = rand(rand(concl(SPECL [n; mlsd_sp2; i] MLT1_TTL))) in
  let teq = MP (SPECL [nS; mlsd_sp2; i] MLT1_TTL) (ASSUME pI) in
  let car = SUBS [teq]
    (mlrsqt_mp lvpS (SPECL [nS; mlsd_sp2; i] MLT1_TTL_CARRIER)) in
  let g1 = GEN i (DISCH pI (MP (SPEC (hk nS)
             (MATCH_MP MLJD_HOM_CARRIER (el 6 ringS))) car)) in
  let x = fst(dest_forall(snd(dest_forall(concl(el 3 mths))))) in
  let c3i = SPECL [i; x] (el 3 mths) in
  let h3 = mk_conj(pI,last(conjuncts(lhand(concl c3i)))) in
  let g3 = GENL [i; x]
    (DISCH h3 (mlrsqt_mp (CONJUNCTS(ASSUME h3)) c3i)) in
  (* the values of the two points *)
  let l1,vb = dest_forall(concl(el 3 pthsJ)) in
  let hv = ASSUME(lhand vb) in
  let pv = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 (el 3 pthsJ)) hv)
           (SYM(MP (SPEC l1 (el 3 iths)) hv)))) in
  (* the transfer of the point *)
  let sub =
   ["l",mlsd_o; "a",thS; "h",htS; "G",moS; "s",assoc "eT" namesS;
    "b",at 0 sj; "f",at 1 sj; "sI",at 2 sj; "pt",piti; "a'",thJ; "h'",htJ;
    "G'",moJ; "s'",assoc "eT" namesJ; "pj",pjJ; "tt",mk_abs(i,hk nJ);
    "P",mk_abs(i,pI); "gl",mk_abs(i,mk_comb(pjS,hk nS)); "pt'",piu;
    "io",iov] in
  let res = mlrsqt_mp
    ([el 1 ringS; el 1 ringJ; el 2 hlJ; el 0 mths; el 7 mths; g1; g3; pv;
      eig] @ pthsJ @ iths @ lvpJ @ lvpS @ pool)
    (BETA_RULE(mlrsqt_spec [] sub MLC3_POINT_TRANSFER)) in
  let kill = mlc2_chooses [iov; jov] maps res in
  let pj = mlsd_point_down pool cvs sks kk lvJ kill in
  let hc = ASSUME(mk_conj(concl hlt,mlsd_point_tm cvs sks sj)) in
  GEN kk (DISCH (concl hc)
    (PROVE_HYP (CONJUNCT1 hc)
      (PROVE_HYP (CONJUNCT2 hc) (CHOOSE (piti,ihyp) pj))));;

(* ------------------------------------------------------------------------- *)
(* THE POINTS OF THE IMAGE RINGS OF THE FIRST CHAIN. At the minimal level    *)
(* the local Hecke algebra is faithful on its module; the step; the          *)
(* induction downwards. Result: for every kk <= ni the image ring of the     *)
(* level kk has a point with the four clauses; and the facts of the minimal  *)
(* level.                                                                    *)
(* ------------------------------------------------------------------------- *)

let mlsd_points_all (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ss:thm) (lth2:thm) (sks:term list) =
  let ni = `ni:num` and kk = mlsd_kk in
  let (_,lvp,_,_,piu,pths) as lv =
    mlsd_point_level pool cvs bths cths ss lth2 ni (SPEC ni LE_REFL) in
  let faith = mlsd_min_faithful pool cvs bths cths ss lvp in
  let base = mlsd_point_down pool cvs sks ni lv
               (mlsd_kill_min faith piu pths) in
  let step = mlsd_point_step pool cvs bths cths ss lth2 sks in
  let pabs = mk_abs(kk,mlsd_point_tm cvs sks kk) in
  let ind = mlc2_beta_at [pabs] (ISPECL [pabs; ni] MLJD_DOWN_INDUCT) in
  MP ind (CONJ base step),lv;;

(* The newform of the points: the point piU of the local Hecke algebra of    *)
(* the minimal level is the system of a newform f0 of a level M0 that        *)
(* divides N0 * p, under a monomorphism e0 of its coefficients outside the   *)
(* set of primes (MLT1B_POINT_NEWFORM); so e0 (a_l1 f0) = e1 (a_l1 f1)       *)
(* outside the set. Result: the existence of M0, f0, e0 with these six       *)
(* clauses, and the letters for them.                                        *)

let mlsd_point_newform (pool:thm list) (cths:thm list)
      (names,lvp,ring,pex,piu,pths) =
  let nex = mlrsqt_use [] (pths @ lvp @ pool)
    (names @ ["rk",mlsd_o; "y",piu]) MLT1B_POINT_NEWFORM in
  let evs,eb = strip_exists(concl nex) in
  let ws = [`M0p:num`; `f0p:complex->complex`;
            mk_var("e0p",type_of(el 2 evs))] in
  let nths = CONJUNCTS(ASSUME(vsubst (zip ws evs) eb)) in
  let l1,vb = dest_forall(concl(el 5 nths)) in
  let hv = ASSUME(lhand vb) in
  let v6 = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 (el 5 nths)) hv) (MP (SPEC l1 (el 3 pths)) hv))) in
  let res = end_itlist CONJ
    ([SUBS [el 0 cths] (el 0 nths)] @
     map (fun i -> el i nths) [1; 2; 3; 4] @ [v6]) in
  CHOOSE (piu,pex) (mlc2_chooses ws nex (itlist SIMPLE_EXISTS ws res)),ws;;

(* The clause on the newform of the point of the image ring of the level of  *)
(* index ix (le: ix <= ni; lvp: the clauses of the level; nths: the six      *)
(* clauses of the letters ws; vl: the values of the point pit): M0 divides   *)
(* the level and is prime to the inserted primes, because it divides N0 * p. *)

let mlsd_point_newp (cvs:term list) (sks:term list) (cths:thm list)
      (lvp:thm list) (ws:term list) (nths:thm list) (pit:term) (vl:thm)
      (ix:term) (le:thm) =
  let tm = vsubst [pit,mlsd_pt_piti]
             (mlsd_pt_at cvs sks ix (el 50 mlsd_level_clauses)) in
  let evs,body = strip_exists tm in
  let dvx = MATCH_MP DIVIDES_TRANS
    (CONJ (el 0 nths) (mlsd_min_divides cths ix le)) in
  let cop = mlrsqt_from_pool lvp (mlsd_lev_sub cvs ix (el 2 mlsd_extra4)) in
  let copx = MATCH_MP
    (NUMBER_RULE `!a b c:num. a divides b /\ coprime(b,c) ==> coprime(a,c)`)
    (CONJ (el 0 nths) cop) in
  let l1,vb = dest_forall(concl(el 5 nths)) in
  let hv = ASSUME(lhand vb) in
  let valx = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 (el 5 nths)) hv) (SYM(MP (SPEC l1 vl) hv)))) in
  mljt_exists_list evs ws body
    (mlrsqt_from_pool ([dvx; copx; valx] @ nths)
                      (vsubst (zip ws evs) body));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_point_saved_interface;;
type_invention_error := ml_rt_chain2_strict_point_saved_tie;;
