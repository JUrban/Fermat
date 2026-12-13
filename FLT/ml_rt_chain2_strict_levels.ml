(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, third part: THE LEVELS OF    *)
(* THE CHAIN OF THE PRIMES INSERTED WITH THEIR SQUARES, in the letters of    *)
(* the front of the cut, without the points of the image rings.              *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  MLSD_INSERTED_FINITE, _FORALL, _LEVEL, _COPRIME   the set of the terms   *)
(*    of a finite sequence from an index on: it is finite; a property of the *)
(*    terms is one of its elements; the level of that index is the last      *)
(*    level times the square of its product; a number prime to the terms is  *)
(*    prime to the product.                                                  *)
(*  CHAIN2_INSERT_LEVELS_STRICT   under the frame of the lift: the letters   *)
(*    of the first chain with, at every level, 61 of the 65 clauses of the   *)
(*    statement of the data (all but the four on the point of the image      *)
(*    ring), the clauses that tie the systems of consecutive levels, the     *)
(*    fourteen clauses of the minimal level, and the newform of the chain.   *)
(*                                                                           *)
(* HOW THE PROOF GOES. By rules from CHAIN2_INSERT_CORE_STRICT (FLT/         *)
(* ml_rt_chain2_strict_insert.ml), which gives at every level the common     *)
(* antecedent and a corner realization: these are the hypotheses 3 to 20 and *)
(* 25 to 43 of the front of the cut. The others: the squares (MLJR_LEVEL_L1) *)
(* and the diamonds (MLJR_LEVEL_L2); the primes that divide the level once   *)
(* other than p (ML_T1_LEVEL_L3_LT with p of line type: such a prime lies in *)
(* Smin, where r is ramified); p is of line type (the system is 1 or -1 at   *)
(* the primes of Smin); the inserted primes and the level equation (Section  *)
(* 1); the image ring (MLC2_IMAGE_RING_EXISTS); the skew family (ML_TPAIR_   *)
(* Q1A_SKEW); the datum (MLSD_RHO_DATUM_LEVEL); the Frobenius set and the    *)
(* generation (MLT1_RHO_TRACES_GENERATE); the system of the curve outside    *)
(* the set of primes. The image rings and the representations of the levels  *)
(* become functions of the index.                                            *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

(* CHAIN2_INSERT_CORE_STRICT with its rules (mlsd_ins_ab, mlsd_sp2_facts,    *)
(* mlsd_k28, mlsd_olth, mlsd_e1, mlsd_inq); in its closure the statement of  *)
(* the data (mlsd_level_clauses, mlsd_at_ins, mlsd_rung_ins, mlsd_min_extra, *)
(* mlsd_rho_level_th), MLSD_INSERTED_STEP, MLSD_INSERTED_EMPTY, the lemmas   *)
(* of the chains (MLJR_LEVELS_FRAME, MLJR_LEVEL_L1, MLJR_LEVEL_L2, MLJD_     *)
(* DOWN_INDUCT, ML_T1_LEVEL_L3_LT, MLC2_IMAGE_RING_EXISTS, MLT1_RHO_TRACES_  *)
(* GENERATE, ML_TPAIR_Q1A_SKEW) and the tools mlrsqt_use, mlrsqt_from_pool,  *)
(* mljd_skolem1, mlc2_chooses, mljt_exists_list.                             *)

let ml_rt_chain2_strict_levels_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_insert.ml";;

let ml_rt_chain2_strict_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The set of the terms of a finite sequence from an index on,    *)
(* and a chain of levels that inserts the squares of these terms.            *)
(* ========================================================================= *)

let MLSD_INSERTED_FINITE = prove
 (`!(qi:num->num) ni i. FINITE {qi j | j | i <= j /\ j < ni}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (qi:num->num) {j | j < ni}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let MLSD_INSERTED_FORALL = prove
 (`!(qi:num->num) ni i (P:num->bool).
        (!j. i <= j /\ j < ni ==> P (qi j))
        ==> !q. q IN {qi j | j | i <= j /\ j < ni} ==> P q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The level of index i is the last level times the square of the product of *)
(* the terms from i on, when the terms are distinct.                         *)
(* ------------------------------------------------------------------------- *)

let MLSD_INSERTED_LEVEL = prove
 (`!(NI:num->num) (qi:num->num) ni n0.
        NI ni = n0 /\
        (!i. i < ni ==> NI i = NI (SUC i) * qi i EXP 2) /\
        (!i j. i < j /\ j < ni ==> ~(qi i = qi j))
        ==> !i. i <= ni
                ==> n0 * nproduct {qi j | j | i <= j /\ j < ni} (\r. r) EXP 2 =
                    NI i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n1")
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "ds"))) THEN
  MATCH_MP_TAC MLJD_DOWN_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[MLSD_INSERTED_EMPTY; NPRODUCT_CLAUSES; EXP_ONE;
                MULT_CLAUSES] THEN
    USE_THEN "n1" (ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
  MP_TAC(SPECL [`qi:num->num`; `ni:num`; `i:num`] MLSD_INSERTED_STEP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; MLSD_INSERTED_FINITE] THEN
  SUBGOAL_THEN `~((qi:num->num) i IN {qi j | j | SUC i <= j /\ j < ni})`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN USE_THEN "ds" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `SUC i <= j` THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "c1" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ih" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MULT_EXP; MULT_AC]);;

(* ------------------------------------------------------------------------- *)
(* A number prime to the terms from i on is prime to their product.          *)
(* ------------------------------------------------------------------------- *)

let MLSD_INSERTED_COPRIME = prove
 (`!(qi:num->num) ni n0 i.
        (!j. i <= j /\ j < ni ==> coprime(n0,qi j))
        ==> coprime(n0,nproduct {qi j | j | i <= j /\ j < ni} (\q. q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC COPRIME_NPRODUCT THEN
  REWRITE_TAC[MLSD_INSERTED_FINITE] THEN
  MATCH_MP_TAC MLSD_INSERTED_FORALL THEN BETA_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 2. THE CLAUSES OF A LEVEL OF THE FIRST CHAIN, by rules. The       *)
(* context: the conjuncts of the frame with their first halves, the seven    *)
(* clauses of the base (f1, e1), the seventeen of the core (the letters NI,  *)
(* tb, tbI, thI, l0, a corner realization of every level, thm), the facts on *)
(* the minimal level and on the set of primes of the two chains.             *)
(* ========================================================================= *)

let mlsd_ctx () =
  let bex,bvs,bb,cex = mlsd_ins_ab () in
  let cvs,cb = strip_exists(concl cex) in
  let f2 = CONJUNCTS(ASSUME mlsd_frame) in
  let pool0 = mljt_first_halves f2 @ f2 in
  let bths = CONJUNCTS(ASSUME bb) and cths = CONJUNCTS(ASSUME cb) in
  let ml = CONJUNCTS(mlrsqt_mp pool0 mljt_min_level_p) in
  let fin,ss,q3 = mlsd_sp2_facts in
  let finth = MP fin (mlrsqt_from_pool pool0 `FINITE (Smin:num->bool)`) in
  let psp = MP (SPEC `p:num` ss)
               (mlrsqt_from_pool pool0 `(p:num) IN (Smin:num->bool)`) in
  let k28 = mlsd_k28 (el 5 bths) in
  (bex,bvs,bb,cex,cvs,cb),
  ([k28; finth; ss; q3; psp] @ ml @ bths @ cths @ pool0),bths,cths,ml;;

(* The letters of the level of index ix by the names of the variables of the *)
(* theorems on one level; a term in the letters of the front of the cut at   *)
(* these letters (LT = {p}, the inserted primes from ix on, N0 * p, the      *)
(* Frobenius set; the image ring and the representation stay variables).     *)

let mlsd_lev_names (cvs:term list) (ix:term) =
  let cv s = mk_comb(mlrsqt_var cvs s,ix) in
  ["N",cv "NI"; "sp",mlsd_sp2; "O",mlsd_o; "k",`k:K ring`; "pl",`pl:R->K`;
   "theta",cv "thI"; "thetabar",cv "tbI"; "l0",mlrsqt_var cvs "l0";
   "p",`p:num`; "eT",cv "eTI"; "bT",cv "BI"; "n",cv "nI"; "es",cv "esI";
   "ms",cv "msI"; "i0",cv "i0I"; "pik",cv "pikI"; "e",cv "eI"];;

let mlsd_lev_sub (cvs:term list) (ix:term) =
  vsubst (map (fun (s,t) -> t,mlsd_fv s) (mlsd_lev_names cvs ix) @
          [`{p:num}`,mlsd_fv "LT"; mlsd_ins_at ix,mlsd_fv "INs";
           mlsd_n0p,mlsd_fv "N0"; mlsd_frob,mlcw_fr]);;

(* The facts on the levels: MLJR_LEVELS_FRAME; the clauses of a rung under   *)
(* the binder of the index, one theorem each.                                *)

let mlsd_levels_frame (pool:thm list) (cvs:term list) =
  mlrsqt_use [] pool
   ["NI",mlrsqt_var cvs "NI"; "qi",`qi:num->num`; "ni",`ni:num`;
    "n0",mlsd_n0p; "Smin",`Smin:num->bool`; "p",`p:num`] MLJR_LEVELS_FRAME;;

let mlsd_rung_all (rungs:thm) =
  let ix,b = dest_forall(concl rungs) in
  let h = lhand b in
  map (fun c -> GEN ix (DISCH h c))
      (CONJUNCTS(MP (SPEC ix rungs) (ASSUME h)));;

(* p divides every level exactly once (prm: p is prime; pdiv: p divides the  *)
(* level if and only if it divides N0 * p; squares: the clause of the levels *)
(* on the primes whose squares divide the level).                            *)

let mlsd_p_once (prm:thm) (pdiv:thm) (squares:thm) =
  let lev = rand(lhand(concl pdiv)) in
  let d1 = EQ_MP (SYM pdiv)
    (SPECL [`N0:num`; `p:num`] (NUMBER_RULE `!a b:num. b divides a * b`)) in
  let tm = mk_neg(mk_comb(mk_comb(`(divides):num->num->bool`,`p EXP 2`),
                          lev)) in
  let d2 = mlsd_prove(tm,
    DISCH_TAC THEN MP_TAC(SPEC `p:num` squares) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ACCEPT_TAC prm; FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[]]) in
  d1,d2;;

(* ------------------------------------------------------------------------- *)
(* The clauses of the level of index ix that need no object of the level     *)
(* (le: ix <= ni; lfr: the facts on the levels; rungs: the clauses of the    *)
(* rungs; k28, ss, q3: the a_q of the curve outside the set of the chains,   *)
(* which holds Smin and the qi j): squares (L1), diamonds (L2), p is of line *)
(* type, the inserted primes, the level equation, and the four clauses on    *)
(* the level; then p divides the level once and the six facts on the level.  *)
(* ------------------------------------------------------------------------- *)

let mlsd_level_facts1 (pool:thm list) (cvs:term list) (cths:thm list)
      (ml:thm list) (lfr:thm) (rungs:thm list) (k28:thm) (ss:thm) (q3:thm)
      (ix:term) (le:thm) =
  let cv s = mlrsqt_var cvs s in
  let frk = CONJUNCTS(MP (SPEC ix lfr) le) in
  let prm = mlrsqt_from_pool pool `prime p` in
  let d1,d2 = mlsd_p_once prm (el 3 frk) (el 4 frk) in
  let chain =
    ["NI",cv "NI"; "qi",`qi:num->num`; "ni",`ni:num`; "n0",mlsd_n0p;
     "p",`p:num`; "k",`k:K ring`; "tbI",cv "tbI"] in
  let l1 = MP (SPEC ix (mlrsqt_use [] (rungs @ pool) chain MLJR_LEVEL_L1)) le
  and l2 = MP (SPEC ix (mlrsqt_use [] (rungs @ pool) chain MLJR_LEVEL_L2)) le
  and lev = MP (SPEC ix (mlrsqt_use [] pool chain MLSD_INSERTED_LEVEL)) le in
  let tbf = el 6 cths and tbsm = el 4 cths and tb5 = el 5 cths in
  let f42 = mlrsqt_from_pool pool
   `!j. j < ni
        ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\
            ~(qi j IN (Smin:num->bool))`
  and ch1 = mlrsqt_from_pool pool (el 0 mlc2_chain_clauses)
  and pin = mlrsqt_from_pool pool `(p:num) IN (Smin:num->bool)`
  and fk = mlrsqt_from_pool pool `field (k:K ring)` in
  (* p is of line type: the system of the level is 1 or -1 at p *)
  let cond_p = vsubst [ix,`ix:num`]
   `?j. ix <= j /\ j < ni /\ (INL p:num+int) = INL ((qi:num->num) j)` in
  let lt = mlsd_prove(mlsd_lev_sub cvs ix (el 22 mlct_phyps),
    GEN_TAC THEN REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC prm; ACCEPT_TAC d1; ACCEPT_TAC d2;
      REWRITE_TAC[tbf] THEN
      SUBGOAL_THEN (mk_neg cond_p) (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[injectivity "sum"; NOT_EXISTS_THM] THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN MP_TAC(SPEC `j:num` f42) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      DISJ_CASES_THEN SUBST1_TAC (MP (SPEC `p:num` tbsm) pin) THEN
      MP_TAC fk THEN SIMP_TAC[field; RING_NEG_EQ_0; RING_1]]) in
  (* the inserted primes of the level *)
  let insf = SPECL [`qi:num->num`; `ni:num`; ix] MLSD_INSERTED_FINITE in
  let qsq = el 5 frk in
  let insp = mlsd_prove(mlsd_lev_sub cvs ix (el 43 mlct_phyps),
    MATCH_MP_TAC MLSD_INSERTED_FORALL THEN BETA_TAC THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `j:num` f42) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC qsq THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPEC `j:num` ch1) THEN ASM_SIMP_TAC[]]) in
  (* the four clauses on the level *)
  let x63 = prove(`(p:num) IN {p}`,REWRITE_TAC[IN_SING]) in
  let sqf = mlsd_prove(`squarefree (N0 * p)`,
    REWRITE_TAC[SQUAREFREE_PRIME] THEN ACCEPT_TAC (el 2 ml)) in
  let ml1 = el 1 ml in
  let copi = SPECL [`qi:num->num`; `ni:num`; mlsd_n0p; ix]
                   MLSD_INSERTED_COPRIME in
  let cop = MP copi (mlsd_prove(lhand(concl copi),
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN MP_TAC(SPEC `j:num` f42) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((qi:num->num) j IN (Smin:num->bool))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ml1 THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)) in
  let nin = mk_neg(mlsd_inq `l1:num` mlsd_sp2) in
  let ec = mlsd_prove(mlsd_lev_sub cvs ix (el 3 mlsd_extra4),
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN REWRITE_TAC[tbf] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` MP_TAC) THEN
      REWRITE_TAC[injectivity "sum"] THEN STRIP_TAC THEN
      UNDISCH_TAC nin THEN MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC q3 THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `l1:num` tb5) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
      UNDISCH_TAC nin THEN REWRITE_TAC[] THEN MATCH_MP_TAC ss THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC k28 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  [l1; l2; lt; insf; insp; lev; x63; sqf; cop; ec; d1; d2] @ frk;;

(* ------------------------------------------------------------------------- *)
(* The clauses of the level of index ix that read its objects (f1 = the      *)
(* facts of the first group, the last six of them the facts on the level):   *)
(* the clause on the primes that divide the level once outside {p}, the      *)
(* image ring of the module, the datum of the representation, the Frobenius  *)
(* set and the generation of the local Hecke algebra. Result: the existence  *)
(* of the image ring with its variables and its body, the existence of the   *)
(* representation with its body, and the pool of the level.                  *)
(* ------------------------------------------------------------------------- *)

let mlsd_level_facts2 (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ss:thm) (f1:thm list) (ix:term) (le:thm) =
  let names = mlsd_lev_names cvs ix in
  let lv = CONJUNCTS(MP (SPEC ix (el 7 cths)) le) in
  let frk = snd(chop_list 12 f1) in
  let pool1 = lv @ f1 @ pool in
  let vals = SPEC ix (el 9 cths) and k27 = el 4 bths in
  let nin = mk_neg(mlsd_inq `q:num` mlsd_sp2) in
  (* the traces of r at the Frobenius elements outside the set of primes *)
  let tr_tac : tactic =
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN MP_TAC(SPEC `q:num` vals) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC le; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC k27 THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN DISCH_TAC THEN
    UNDISCH_TAC nin THEN REWRITE_TAC[] THEN MATCH_MP_TAC ss THEN
    FIRST_ASSUM ACCEPT_TAC in
  (* the primes that divide the level once, other than p *)
  let l3i =
    let th0 = INST_TYPE [`:A`,`:Q`] ML_T1_LEVEL_L3_LT in
    mlrsqt_spec []
      (names @ ["qb",`qb:A ring`; "rbar",`r:(A->A)->K^2^2`;
                "LT",`{p:num}`]) th0 in
  let ants = conjuncts(lhand(concl l3i)) in
  let l3tp = prove(el 21 ants,REWRITE_TAC[IN_SING])
  and tr1 = mlsd_prove(el 43 ants,tr_tac) in
  let primes = el 1 frk and qsq = el 5 frk in
  let ram25 = mlrsqt_from_pool pool
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
               I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q` in
  let ram = mlsd_prove(el 44 ants,
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN MATCH_MP_TAC ram25 THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(SPEC `t:num` primes) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC `j:num` qsq) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN FIRST_ASSUM ACCEPT_TAC) in
  let l3 = mlrsqt_mp ([l3tp; tr1; ram] @ pool1) l3i in
  (* the image ring of the module of the level *)
  let cmod = el 17 lv in
  let thk = rand(rator(concl cmod)) in
  let mok,etk = dest_pair(rand(concl cmod)) in
  let imex = MP (ISPECL [thk; mok; etk] MLC2_IMAGE_RING_EXISTS) cmod in
  let ivs = map (mlsd_z o mlsd_fv) ["Ti"; "sT"; "eI"] in
  let ib = (let xs,b = strip_exists(concl imex) in vsubst (zip ivs xs) b) in
  (* the datum of the representation *)
  let nik = assoc "N" names in
  let rho = INST [nik,mlsd_fv "N"; mlsd_sp2,mlsd_fv "sp";
                  assoc "theta" names,mlsd_fv "theta"]
                 mlsd_rho_level_th in
  let tr2 = mlsd_prove(last(conjuncts(lhand(concl rho))),tr_tac) in
  let rex = mlrsqt_mp (tr2 :: pool1) rho in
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
    (["k",`qb:A ring`; "kf",`k:K ring`; "rT",mlcw_rt] @ names)
    MLT1_RHO_TRACES_GENERATE) in
  (imex,ivs,ib),(rex,rb),(gen @ [l3] @ CONJUNCTS(ASSUME ib) @ rths @ pool1);;

(* ------------------------------------------------------------------------- *)
(* The clauses of a level without those of the point of its image ring (the  *)
(* numbers 48 to 51 of the 65); the theorem of one level: for kk <= ni there *)
(* are an image ring (Ti, sT, eI) and a representation rT with these 61      *)
(* clauses at the letters of the level.                                      *)
(* ------------------------------------------------------------------------- *)

let mlsd_nopoint = (0--46) @ [51; 52] @ (53--64);;

let mlsd_level_thm (pool:thm list) (cvs:term list) (bths:thm list)
      (cths:thm list) (ml:thm list) (lfr:thm) (rungs:thm list) (k28:thm)
      (ss:thm) (q3:thm) =
  let ix = mlsd_kk in
  let le = ASSUME (vsubst [ix,`ix:num`] `ix <= ni`) in
  let f1 = mlsd_level_facts1 pool cvs cths ml lfr rungs k28 ss q3 ix le in
  let (imex,ivs,ib),(rex,rb),pool2 =
    mlsd_level_facts2 pool cvs bths cths ss f1 ix le in
  let tgts = map (fun i ->
    mlsd_lev_sub cvs ix (mlsd_z (el i mlsd_level_clauses))) mlsd_nopoint in
  let all = mlrsqt_from_pool pool2 (list_mk_conj tgts) in
  let th1 = itlist SIMPLE_EXISTS (ivs @ [mlcw_rt]) all in
  let th2 = mlc2_chooses ivs imex (mlc2_chooses [mlcw_rt] rex th1) in
  GEN ix (DISCH (concl le) th2);;

(* th = |- !ix. c ==> ?v1 .. vn. b: the functions fs of the index in the     *)
(* place of the witnesses. Result: the theorem !ix. c ==> b at fs ix, with   *)
(* the bodies of the choices as hypotheses, and the choices to discharge.    *)

let rec mlsd_skolems (fs:term list) (th:thm) =
  match fs with
    [] -> th,[]
  | f::rest ->
      let ex = mljd_skolem1 th in
      let x,b = dest_exists(concl ex) in
      let th2,chs = mlsd_skolems rest (ASSUME (vsubst [f,x] b)) in
      th2,(f,ex)::chs;;

(* The clauses of the minimal level (the level of index ni): no inserted     *)
(* prime; p of line type; the six clauses on the system at Smin with its     *)
(* character thm; the level against Smin; the set of primes against Smin;    *)
(* the module at Smin is not zero.                                           *)

let mlsd_min_facts (pool:thm list) (cths:thm list) (ml:thm list) (lfr:thm) =
  let ni = `ni:num` in
  let frn = CONJUNCTS(MP (SPEC ni lfr) (SPEC ni LE_REFL)) in
  let tgt i = mlsd_at_ins ni (el i mlsd_min_extra) in
  let e0 = SPECL [`qi:num->num`; ni] MLSD_INSERTED_EMPTY
  and e1 = prove(`(p:num) IN {p}`,REWRITE_TAC[IN_SING])
  and c8 = SUBS [SYM (el 0 cths)] (el 1 ml)
  and c9 = MP (prove(mk_imp(concl (el 2 frn),tgt 9),MESON_TAC[])) (el 2 frn)
  and c10 = prove(tgt 10,REWRITE_TAC[SUBSET; IN_UNION] THEN SIMP_TAC[]) in
  let f42 = mlrsqt_from_pool pool
   `!j. j < ni
        ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\
            ~(qi j IN (Smin:num->bool))`
  and f64 = mlrsqt_from_pool pool mlc2_tl_clause in
  let c11 = mlsd_prove(tgt 11,
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[f42; f64]) in
  let c12 = mlsd_prove(tgt 12,
    MP_TAC (el 12 cths) THEN REWRITE_TAC[ia_theta_frob] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN MP_TAC(SPEC `q:num` c11) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]) in
  [e0; e1] @ map (fun i -> el i cths) (10--15) @ [c8; c9; c10; c11; c12] @
  [el 16 cths];;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_levels_saved_interface;;
type_invention_error := ml_rt_chain2_strict_levels_saved_tie;;
