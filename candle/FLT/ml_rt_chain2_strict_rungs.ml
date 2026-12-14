(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE RUNGS OF THE  *)
(* STRICT CHAIN on the side of the Hecke rings, for a curve that is          *)
(* multiplicative at p and not residually modular of any squarefree level    *)
(* prime to p.                                                               *)
(*                                                                           *)
(* THE LEVELS. The minimal level is N0 * p. Above it the primes qi j (1      *)
(* modulo p) are inserted with their squares, then the primes tl j once.     *)
(* Every level carries the CUT of its module by the operator of the central  *)
(* elements at the inserted primes (FLT/ml_aut_cut.ml): the group AG,        *)
(* the ring TA of the cut (a quotient of the local Hecke algebra Th by the   *)
(* coset map sA), its residue map pTA and its point piA.                     *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  MLC4B_CUT_STRICT  at one level that p divides once, in the letters of    *)
(*                    the cut: the representation over TA is strictly        *)
(*                    ordinary at p. The hypotheses are the front of the cut *)
(*                    with a point, the six clauses of the representation    *)
(*                    over Th, and the curve; the generation of Th by the    *)
(*                    traces and the system of the curve outside the set of  *)
(*                    primes are derived.                                    *)
(*  MLC4B_RUNG_SQ     the rung of an inserted prime between two levels in    *)
(*                    the letters of their cuts: the fifty-six clauses of    *)
(*                    the R = T theorem, with maps im, jm and an element dl. *)
(*  MLC4B_RUNG_LN     the rung of a prime of line type: the sixty clauses,   *)
(*                    with maps io, jo, an element dl and a root al.         *)
(*  CHAIN2_RUNGS_STRICT  the data of the two chains with the rungs at every  *)
(*                    index, the maps and elements as functions of the       *)
(*                    index.                                                 *)
(*                                                                           *)
(* HOW THE PROOFS GO. The three statements at one or two levels are the      *)
(* statements ML_CUT_RHO_STRICT, ML_CUT_RUNG_SQ and ML_CUT_RUNG_LN on the    *)
(* cut at the set of the Frobenius elements outside the set of primes: that  *)
(* set lies in the Galois group and its traces generate Th                   *)
(* (MLT1_RHO_TRACES_GENERATE of FLT/ml_aut_t1.ml); the system of a           *)
(* level is the system of the curve outside the set of primes (MLJS_LEVEL_   *)
(* SYSTEM_EC of FLT/ml_rt_chain_strict.ml, with the traces of the            *)
(* residual representation by MLJR_RESIDUAL_TRACES); the strict clause over  *)
(* the ring of the upper cut, a hypothesis of the two rung statements, is    *)
(* MLC4B_CUT_STRICT at the upper level. In the rung statements the upper     *)
(* level, its sets of primes and its part prime to the inserted primes are   *)
(* variables tied to the lower level by equations, so that both levels are   *)
(* read off the data of a chain as they stand there. Everything is derived   *)
(* by rules: a cited theorem is specialized by the names of its variables    *)
(* and its antecedents are found, up to alpha, in a pool of theorems.        *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

(* Loading. The first line brings the strict chain, as in the file of the    *)
(* minimal level: every file of its closure is read as in its own load.      *)
(* The second line brings the minimal level at the letters of the cut: the   *)
(* letters of a level (mlc4_o, mlc4_pt, ..), the six clauses of the          *)
(* representation (mlc4_datum), the R = T theorem at the types of the cut    *)
(* (mlc4_top_ants), and in its closure the cut (mlcw_vars, mlcw_qb, mlcw_r,  *)
(* mlcw_rt, mlct_phyps), the tools mlrsqt_spec, mlrsqt_use, mlrsqt_mp,       *)
(* mlrsqt_from_pool, mljm_weaken, mljm_min_strict, mljd_skolem1,             *)
(* mljf_setify.                                                              *)
(* The next three lines bring the statements on the cut, each from the file  *)
(* that proves it: ML_CUT_RUNG_LN and, in its closure, ML_CUT_RUNG_SQ        *)
(* (FLT/ml_aut_cut_rung_ln.ml, ml_aut_cut_rung_sq.ml), ML_CUT_RHO_           *)
(* STRICT (FLT/ml_aut_rhostrict_cut_p.ml), and ML_CUT_TIE_LEVEL, which       *)
(* the file of the tie reads (FLT/ml_aut_cut_tie.ml). The last line          *)
(* brings the data of the two chains (CHAIN2_DATA_STRICT) from the file that *)
(* proves it (FLT/ml_rt_chain2_strict_end.ml).                               *)

let ml_rt_chain2_strict_rungs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_strict.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_min.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_cut_rung_ln.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_rhostrict_cut_p.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cut_tie.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_end.ml";;

let ml_rt_chain2_strict_rungs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The values of a function on a segment of indices: the first index is      *)
(* taken out; the segment from n to n is empty.                              *)
(* ------------------------------------------------------------------------- *)

let MLC4B_SEGMENT_STEP = prove
 (`!(f:num->A) n i.
        i < n
        ==> {f j | j | i <= j /\ j < n} =
            f i INSERT {f j | j | SUC i <= j /\ j < n}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `j:num = i` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i:num <= j` THEN UNDISCH_TAC `~(j:num = i)` THEN
      ARITH_TAC];
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LE_REFL];
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `SUC i <= j` THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The primes where a curve is bad lie in Smin or in one of two chains: Smin *)
(* holds p and the primes where the residual representation is ramified (unr *)
(* = "it is unramified at q"), and the bad primes where it is unramified are *)
(* the qi j and the tl j (good = "the curve is good at q").                  *)
(* ------------------------------------------------------------------------- *)

let MLC4B_BAD_IN_SP = prove
 (`!(Smin:num->bool) (qi:num->num) ni (tl:num->num) nl p (unr:num->bool)
    (good:num->bool).
        p IN Smin /\
        (!q. prime q /\ ~(q = p) ==> (q IN Smin <=> ~unr q)) /\
        (!q. prime q /\ ~(q = p) /\ ~good q /\ unr q
             ==> (?j. j < ni /\ q = qi j) \/ (?j. j < nl /\ q = tl j))
        ==> !q. prime q /\ ~good q
                ==> q IN (Smin UNION {qi j | j | j < ni}) UNION
                         {tl j | j | j < nl}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "ch"))) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `q:num = p` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(unr:num->bool) q` THENL
   [USE_THEN "ch" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> DISJ1_TAC THEN DISJ2_TAC THEN ACCEPT_TAC th)
      (fun th -> DISJ2_TAC THEN ACCEPT_TAC th));
    DISJ1_TAC THEN DISJ1_TAC THEN
    USE_THEN "sm" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A chain of primes tl j inserted once above a level n0 whose primes are in *)
(* Smin or are primes qi j: the tl j do not divide n0; the primes of a level *)
(* NL jx of the chain are in Smin, or qi j, or tl j with jx <= j; a prime of *)
(* Smin other than p divides NL jx exactly once, as it does n0.              *)
(* ------------------------------------------------------------------------- *)

let MLC4B_LINE_FRESH = prove
 (`!(tl:num->num) nl (qi:num->num) ni (Smin:num->bool) n0 p.
        (!j. j < nl
             ==> prime (tl j) /\ ~(tl j = p) /\ ~(tl j IN Smin) /\
                 (!i. i < ni ==> ~(tl j = qi i))) /\
        (!q. prime q /\ q divides n0
             ==> q IN Smin \/ (?j. 0 <= j /\ j < ni /\ q = qi j))
        ==> !j. j < nl ==> prime (tl j) /\ ~(tl j divides n0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tl") (LABEL_TAC "pr")) THEN
  X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> USE_THEN "tl" (fun tl ->
    STRIP_ASSUME_TAC(MATCH_MP tl th))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dv") THEN
  USE_THEN "pr" (MP_TAC o SPEC `(tl:num->num) j`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "dv" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC
    (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;

let MLC4B_LINE_FRAME_PRIMES = prove
 (`!(NL:num->num) (tl:num->num) nl ni n0 (qi:num->num) (Smin:num->bool) jx.
        (!q. prime q /\ q divides NL jx
             ==> q divides n0 \/ (?j. jx <= j /\ j < nl /\ q = tl j)) /\
        (!q. prime q /\ q divides n0
             ==> q IN Smin \/ (?j. 0 <= j /\ j < ni /\ q = qi j))
        ==> !q. prime q /\ q divides NL jx
                ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                    (?j. jx <= j /\ j < nl /\ q = tl j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_0] THEN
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
    (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (fun th -> DISJ2_TAC THEN DISJ1_TAC THEN ACCEPT_TAC th)));;

let MLC4B_LINE_FRAME_ONCE = prove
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
(* Section 2. THE LETTERS OF TWO LEVELS. The letters of a level are the      *)
(* variables of the front of the cut with a point (N sp O k pl theta         *)
(* thetabar l0 p eT bT n es ms i0 pik e LT INs Ti sT eI piTi N0 bs) and qb,  *)
(* r, rT. At the upper level of a rung the fifteen letters that depend on    *)
(* the level carry a prime; its level, its two sets of primes and its part   *)
(* prime to the inserted primes are the variables N', INs', LT', N0'. The    *)
(* statements on the cut write them as terms in the lower level.             *)
(* ========================================================================= *)

let mlc4b_fv = mlrsqt_var mlcw_vars;;

let mlc4b_pia = mlct_pparse mlci_s_pa
and mlc4b_bsl = mlct_pparse mlct_s_bl;;

let mlc4b_prime (v:term) = let s,ty = dest_var v in mk_var(s ^ "'",ty);;

let mlc4b_lev_vars =
  map mlc4b_fv ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0";
                "pik"; "e"; "Ti"; "sT"; "eI"; "piTi"] @ [mlcw_rt];;

let mlc4b_top_vars = map mlc4b_fv ["N"; "INs"; "LT"; "N0"];;

(* The passage to the upper level: the level, the inserted primes, the       *)
(* primes of line type and the part prime to the inserted primes are given.  *)

let mlc4b_up (tops:term list) : term -> term =
  vsubst (zip tops mlc4b_top_vars @
          map (fun v -> mlc4b_prime v,v) mlc4b_lev_vars);;

let mlc4b_at (ix:term) = vsubst [ix,`ix:num`];;

(* The upper level of the rung of an inserted prime qi kk and of a prime of  *)
(* line type tl jx, in the terms of the statements on the cut; the pairs     *)
(* (variable, term) of the upper letters that are terms there.               *)

let mlc4b_sq_tops =
  map (mlc4b_at mlrsqt_kk)
   [`(N:num) * (qi:num->num) ix EXP 2`;
    `(qi:num->num) ix INSERT (INs:num->bool)`] @
  [mlc4b_fv "LT"; mlc4b_fv "N0"]
and mlc4b_ln_tops =
  map (mlc4b_at mlrlnt_jx)
   [`(N:num) * (tl:num->num) ix`; `INs:num->bool`;
    `(tl:num->num) ix INSERT (LT:num->bool)`; `(N0:num) * (tl:num->num) ix`];;

let mlc4b_up_sq = mlc4b_up mlc4b_sq_tops
and mlc4b_up_ln = mlc4b_up mlc4b_ln_tops;;

let mlc4b_sq_pairs =
  [`N':num`,el 0 mlc4b_sq_tops; `INs':num->bool`,el 1 mlc4b_sq_tops]
and mlc4b_ln_pairs =
  [`N':num`,el 0 mlc4b_ln_tops; `LT':num->bool`,el 2 mlc4b_ln_tops;
   `N0':num`,el 3 mlc4b_ln_tops];;

(* ========================================================================= *)
(* Section 3. ONE LEVEL, AT VARIABLES: the generation of Th by the traces,   *)
(* the system of the curve, the strict clause over the ring of the cut.      *)
(* Each rule takes a pool of theorems (the hypotheses of a statement and     *)
(* what was derived from them) and the passage sub to the letters of the     *)
(* level (the identity, or the passage to the upper level of a rung).        *)
(* ========================================================================= *)

(* From the setting (qbar_setting qb, a place over every prime) and the      *)
(* coefficient ring: the clauses of qbar_setting; O is local and noetherian; *)
(* a place over every prime outside sp.                                      *)

let mlc4b_common (pool:thm list) =
  let fromp = mlrsqt_from_pool pool in
  let qbf = CONJUNCTS(EQ_MP (ISPEC mlcw_qb qbar_setting)
                            (fromp `qbar_setting (qb:A ring)`)) in
  let coeff = CONJUNCTS(mlrsqt_use [] pool
    ["l",mlc4_o; "k",mlc4b_fv "k"; "pl",mlc4b_fv "pl"] MLRSQT_COEFF_FACTS) in
  let places = mlrsqt_use [] pool
    ["qb",mlcw_qb; "pv",`Vq:num->A->bool`; "pm",`M:num->A->bool`;
     "sp",mlc4b_fv "sp"] MLRSQT_PLACES in
  qbf @ coeff @ [places];;

(* The set of the Frobenius elements at the primes outside sp lies in the    *)
(* Galois group, and the scalars and the traces of rT on it generate Th      *)
(* (MLT1_RHO_TRACES_GENERATE): two theorems.                                 *)

let mlc4b_gen (sub:term->term) (pool:thm list) =
  let fromp = mlrsqt_from_pool pool in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (fromp (sub(el 0 mlc4_datum)))
  and tr = mlrsqt_first_consequent (fromp (sub(el 2 mlc4_datum))) in
  CONJUNCTS(mlrsqt_use [] (hom :: tr :: pool)
    ["N",sub(mlc4b_fv "N"); "sp",mlc4b_fv "sp"; "k",mlcw_qb; "O",mlc4_o;
     "kf",mlc4b_fv "k"; "pl",mlc4b_fv "pl"; "theta",sub(mlc4b_fv "theta");
     "rT",sub mlcw_rt] MLT1_RHO_TRACES_GENERATE);;

(* The residual representation r has the values of theta at the Hecke        *)
(* operators as its traces at the Frobenius elements outside sp              *)
(* (MLJR_RESIDUAL_TRACES for rT, which reduces to r and has the images of    *)
(* the Hecke operators as traces; MLJR_RESIDUE_TTL). Result: that theorem    *)
(* and the clauses of ML_T1_RING at the level.                               *)

let mlc4b_residual_traces (sub:term->term) (pool:thm list) =
  let fromp = mlrsqt_from_pool pool in
  let ring = CONJUNCTS(MATCH_MP ML_T1_RING
    (fromp (list_mk_conj(map (fun i -> sub(el i mlct_phyps)) (2--15))))) in
  let ttl = mlrsqt_use [] (el 7 ring :: pool)
    ["N",sub(mlc4b_fv "N"); "sp",mlc4b_fv "sp"; "O",mlc4_o;
     "k",mlc4b_fv "k"; "pl",mlc4b_fv "pl"; "theta",sub(mlc4b_fv "theta")]
    MLJR_RESIDUE_TTL in
  let aargs = snd(strip_comb(concl(fromp (sub(el 0 mlc4_datum))))) in
  (* the traces of rT and their residues, as functions of the prime *)
  let t1 =
    let vs,b = strip_forall(sub(el 2 mlc4_datum)) in
    mk_abs(hd vs,rand(lhand(rand b)))
  and t2 =
    let v,b = dest_forall(concl ttl) in mk_abs(v,rand(rand b)) in
  mlrsqt_use_beta [] (el 0 ring :: ttl :: pool)
    ["qb",mlcw_qb; "a",el 2 aargs; "j",el 3 aargs; "k",mlc4b_fv "k";
     "rs",sub mlc4_pt; "r1",el 4 aargs; "rbar",mlcw_r; "sx",mlc4b_fv "sp";
     "t1",t1; "t2",t2] MLJR_RESIDUAL_TRACES,ring;;

(* The system thetabar of the level is the system of the curve outside sp    *)
(* (MLJS_LEVEL_SYSTEM_EC): r is the representation on the p-torsion of the   *)
(* curve, and has the values of theta as its traces.                         *)

let mlc4b_system_ec (sub:term->term) (pool:thm list) =
  let rb,_ = mlc4b_residual_traces sub pool in
  let sysi = mlrsqt_spec []
    ["qb",mlcw_qb; "k",mlc4b_fv "k"; "r",mlcw_r; "p",mlc4b_fv "p";
     "N",sub(mlc4b_fv "N"); "sp",mlc4b_fv "sp";
     "theta",sub(mlc4b_fv "theta"); "thetabar",sub(mlc4b_fv "thetabar")]
    MLJS_LEVEL_SYSTEM_EC in
  let rb3 = mljm_weaken rb (el 8 (conjuncts(lhand(concl sysi)))) in
  mlrsqt_mp (rb3 :: pool) sysi;;

(* ------------------------------------------------------------------------- *)
(* MLC4B_CUT_STRICT. The statement ML_CUT_RHO_STRICT at the set of the       *)
(* Frobenius elements outside sp, without its two hypotheses on that set and *)
(* without its hypothesis "thetabar is the system of the curve outside sp",  *)
(* which are derived; in their place: k has characteristic p, r is the       *)
(* representation on the p-torsion of the curve, a place over every prime.   *)
(* ------------------------------------------------------------------------- *)

let mlc4b_char_tm = `ring_char (k:K ring) = p`
and mlc4b_link_tm =
  last(conjuncts(lhand(snd(strip_forall(concl MLJD_EC_FROBENIUS)))));;

let mlc4b_has_const (s:string) (tm:term) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm;;

let mlc4b_sort_vars (vs:term list) =
  sort (fun a b -> compare (fst(dest_var a)) (fst(dest_var b)) < 0) vs;;

let mlc4b_strict_parts =
  let o3 = mlrsqt_spec [] ["fr",mlrsqt_frobset] ML_CUT_RHO_STRICT in
  let derived h = free_in mlrsqt_frobset h || mlc4b_has_const "ec_ap" h in
  let hyps = mljf_setify
    (filter (not o derived) (conjuncts(lhand(concl o3))) @
     [mlc4b_char_tm; mlc4b_link_tm; mljm_places_tm]) in
  let body = mk_imp(list_mk_conj hyps,rand(concl o3)) in
  let vars0 = filter (fun v -> not(v = mlcw_fr)) mlcw_vars in
  let vars = vars0 @ mlc4b_sort_vars (subtract (frees body) vars0) in
  vars,hyps,o3;;

let MLC4B_CUT_STRICT =
  let vars,hyps,o3 = mlc4b_strict_parts in
  let pool0 = CONJUNCTS(ASSUME(list_mk_conj hyps)) in
  let pool = mlc4b_common pool0 @ pool0 in
  let th = mlrsqt_mp (mlc4b_system_ec I pool :: mlc4b_gen I pool @ pool) o3 in
  GENL vars (DISCH (list_mk_conj hyps) th);;

(* ========================================================================= *)
(* Section 4. THE TWO RUNGS, AT VARIABLES. rung_th = the statement of a rung *)
(* on the cut (for all letters: hypotheses ==> there are the maps and the    *)
(* elements with the clauses), up = the                                      *)
(* passage to its upper level, pairs = the letters of the upper level that   *)
(* are terms in it, with their variables.                                    *)
(*                                                                           *)
(* THE STATEMENT made of it: the set of the statement on the cut is the set  *)
(* of the Frobenius elements outside sp; its hypotheses on that set (it lies *)
(* in the Galois group; the traces on it generate Th, at both levels) and    *)
(* its hypothesis "strictly ordinary at p over the ring of the upper cut"    *)
(* are derived and dropped;                                                  *)
(* the hypotheses of MLC4B_CUT_STRICT at the upper level                     *)
(* join the others; the terms of the upper level become variables, with the  *)
(* equations that tie them to the lower level as the first hypotheses.       *)
(* ========================================================================= *)

(* The antecedents a1, .., an and the consequent c of a1 ==> .. ==> an ==> c *)
(* (c not an implication); modus ponens with a pool for every antecedent.    *)

let rec mlc4b_ants (tm:term) =
  if is_imp tm then
    let a,b = dest_imp tm in
    let l,c = mlc4b_ants b in
    a :: l,c
  else [],tm;;

let rec mlc4b_mp_all (pool:thm list) (th:thm) =
  if is_imp(concl th) then mlc4b_mp_all pool (mlrsqt_mp pool th) else th;;

let mlc4b_rung_parts (rung_th:thm) (up:term->term)
                     (pairs:(term*term) list) =
  let _,ahyps,_ = mlc4b_strict_parts in
  let o1 = mlrsqt_spec [] ["fr",mlrsqt_frobset] rung_th in
  let ants,ex = mlc4b_ants (concl o1) in
  let derived h =
    free_in mlrsqt_frobset h ||
    mlc4b_has_const "galois_rep_strict_ordinary_at" h in
  let hyps_i = mljf_setify
    (filter (not o derived) (conjuncts(last ants)) @ map up ahyps) in
  let hyps = map (fun (v,t) -> mk_eq(v,t)) pairs @
             map (subst pairs) hyps_i in
  let body = mk_imp(list_mk_conj hyps,subst pairs ex) in
  let vars0 = filter (fun v -> not(v = mlcw_fr)) mlcw_vars in
  let vars = vars0 @ mlc4b_sort_vars (subtract (frees body) vars0) in
  vars,hyps,o1;;

(* THE DERIVATION. The hypotheses are brought back to the terms of the       *)
(* statement on the cut by the equations; the generation at both levels and  *)
(* the strict                                                                *)
(* clause at the upper level are derived; the conclusion goes back to the    *)
(* variables of the upper level by the equations.                            *)

let mlc4b_rung_derive (rung_th:thm) (up:term->term)
                      (pairs:(term*term) list) =
  let vars,hyps,o1 = mlc4b_rung_parts rung_th up pairs in
  let avars,_,_ = mlc4b_strict_parts in
  let eqs,rest =
    chop_list (length pairs) (CONJUNCTS(ASSUME(list_mk_conj hyps))) in
  let pool0 = map (SUBS eqs) rest in
  let pool = mlc4b_common pool0 @ pool0 in
  let strict = mlrsqt_mp pool
    (mlrsqt_spec [] (map (fun v -> fst(dest_var v),up v) avars)
       MLC4B_CUT_STRICT) in
  let th = mlc4b_mp_all
    (strict :: mlc4b_gen I pool @ mlc4b_gen up pool @ pool) o1 in
  GENL vars (DISCH (list_mk_conj hyps)
    (SUBS (map SYM eqs) th));;

(* ------------------------------------------------------------------------- *)
(* MLC4B_RUNG_SQ. The rung of an inserted prime qi kk between the level N    *)
(* and the level N' = N * qi kk EXP 2 with INs' = qi kk INSERT INs (the same *)
(* LT and N0), in the letters of the cuts of the two levels: there are maps  *)
(* im, jm and an element dl with the fifty-six clauses of the R = T theorem. *)
(* ------------------------------------------------------------------------- *)

let MLC4B_RUNG_SQ =
  mlc4b_rung_derive ML_CUT_RUNG_SQ mlc4b_up_sq mlc4b_sq_pairs;;

(* ------------------------------------------------------------------------- *)
(* MLC4B_RUNG_LN. The rung of a prime of line type tl jx between the level N *)
(* and the level N' = N * tl jx with LT' = tl jx INSERT LT and N0' = N0 *    *)
(* tl jx (the same INs): there are maps io, jo, an element dl and a root al  *)
(* with the sixty clauses of the R = T theorem. The lines at the primes tl j *)
(* over the ring of the upper cut stay a hypothesis.                         *)
(* ------------------------------------------------------------------------- *)

let MLC4B_RUNG_LN =
  mlc4b_rung_derive ML_CUT_RUNG_LN mlc4b_up_ln mlc4b_ln_pairs;;

(* ========================================================================= *)
(* Section 5. THE RUNGS OF THE TWO CHAINS. The data (CHAIN2_DATA_STRICT):    *)
(* under the frame of the lift there are the levels NI kk (kk <= ni: NI ni = *)
(* N0 * p, NI kk = NI (SUC kk) * qi kk EXP 2) and NL jx (jx <= nl: NL nl =   *)
(* NI 0, NL jx = NL (SUC jx) * tl jx) with, at every index, the letters of a *)
(* level as functions of the index (thI, tbI, .. for the first chain, thL,   *)
(* tbL, .. for the second), the front of the cut and the clauses of the      *)
(* representation; at every rung the link of the two systems and the equal   *)
(* values of the two points; the lines over the rings of the cuts of the     *)
(* second chain. The set of primes of all Hecke algebras is Smin with the    *)
(* qi j and the tl j.                                                        *)
(* ========================================================================= *)

(* The terms of the data: the set of primes; the inserted primes and the     *)
(* primes of line type of the level of an index; the part of a level of the  *)
(* first chain prime to the inserted primes.                                 *)

let mlc4b_sp2 =
 `((Smin:num->bool) UNION {(qi:num->num) j | j | j < ni}) UNION
  {(tl:num->num) j | j | j < nl}`;;

let mlc4b_ins_at (ix:term) =
  mlc4b_at ix `{(qi:num->num) j | j | ix <= j /\ j < ni}`;;

let mlc4b_lt_at (ix:term) =
  mlc4b_at ix `(p:num) INSERT {(tl:num->num) j | j | ix <= j /\ j < nl}`;;

let mlc4b_n0p = `(N0:num) * p`;;

let mlc4b_suc (ix:term) = mk_comb(`SUC`,ix);;

(* The letters of the level of index ix of the first chain (ins) or of the   *)
(* second, by the names of the variables of a level with the suffix pr; ev = *)
(* the letters of the data by name.                                          *)

let mlc4b_lev_names =
  ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"; "Ti";
   "sT"; "eI"; "piTi"; "rT"]
and mlc4b_ins_fns =
  ["thI"; "tbI"; "eHI"; "bHI"; "cnI"; "esI"; "msI"; "i0I"; "pikI"; "eeI";
   "TiI"; "sTI"; "eII"; "piI"; "rHI"]
and mlc4b_ln_fns =
  ["thL"; "tbL"; "eHL"; "bHL"; "cnL"; "esL"; "msL"; "i0L"; "pikL"; "eeL";
   "TiL"; "sTL"; "eIL"; "piL"; "rHL"];;

let mlc4b_level_names (ev:string->term) (ins:bool) (pr:string) (ix:term) =
  let at s = mk_comb(ev s,ix) in
  map2 (fun s f -> s ^ pr,at f) mlc4b_lev_names
       (if ins then mlc4b_ins_fns else mlc4b_ln_fns) @
  ["N" ^ pr,at (if ins then "NI" else "NL");
   "INs" ^ pr,mlc4b_ins_at (if ins then ix else `0`);
   "LT" ^ pr,(if ins then `{p:num}` else mlc4b_lt_at ix);
   "N0" ^ pr,(if ins then mlc4b_n0p else at "NZ")];;

(* th = |- c1 ==> .. ==> !vs. o1 ==> .. ==> frame ==> ?letters. body: the    *)
(* antecedents are assumed. Result: |- ?letters. body, the list c, the       *)
(* variables vs, the list o, the frame.                                      *)

let mlc4b_enter (th:thm) =
  let rec front th acc =
    if is_forall(concl th) then th,acc else
    let a = lhand(concl th) in
    front (MP th (ASSUME a)) (acc @ [a]) in
  let th1,cl = front th [] in
  let vs = fst(strip_forall(concl th1)) in
  let rec back th acc =
    if is_exists(concl th) then th,acc else
    let a = lhand(concl th) in
    back (MP th (ASSUME a)) (acc @ [a]) in
  let th2,op = back (SPECL vs th1) [] in
  th2,cl,vs,butlast op,last op;;

(* th = |- !ix. c ix ==> ?x. b ix x: the witness as a function of the index, *)
(* under the name s: the theorem |- ?f. !ix. c ix ==> b ix (f ix), the       *)
(* variable s of the type of f, and the body at s (to be assumed).           *)

let mlc4b_skolem (s:string) (th:thm) =
  let sk = mljd_skolem1 th in
  let fv,fb = dest_exists(concl sk) in
  let lv = mk_var(s,type_of fv) in
  sk,lv,vsubst [lv,fv] fb;;

(* CHOOSE and its iteration over a list of variables, for LARGE theorems.    *)
(* The rule of the existential quantifier, (!x. P x ==> Q) ==> (?) P ==> Q,  *)
(* is taken with its bound variable named as the chosen variable: the        *)
(* comparison up to alpha of two large terms that are equal but stand under  *)
(* binders of different names takes seconds, and the derived rule CHOOSE     *)
(* makes it twice for every variable. Otherwise as CHOOSE and as             *)
(* mljf_chooses of FLT/ml_rt_chain_flat.ml.                                  *)

let mlc4b_choose =
  let pth =
    let th1 = CONV_RULE (RAND_CONV BETA_CONV)
                        (AP_THM EXISTS_DEF `P:A->bool`) in
    let th2 = SPEC `Q:bool` (UNDISCH(fst(EQ_IMP_RULE th1))) in
    DISCH_ALL (DISCH `(?) (P:A->bool)` (UNDISCH th2)) in
  fun (v,th1) th2 ->
    let abs = rand(concl th1) in
    let bv,bod = dest_abs abs in
    let cmb = mk_comb(abs,v) in
    let pat = if v = bv then bod else vsubst[v,bv] bod in
    let th3 = CONV_RULE BETA_CONV (ASSUME cmb) in
    let th4 = GEN v (DISCH cmb (MP (DISCH pat th2) th3)) in
    let ty = type_of v in
    let pth' = CONV_RULE (LAND_CONV (GEN_ALPHA_CONV v))
                         (INST_TYPE [ty,`:A`] pth) in
    let th5 = INST [abs,mk_var("P",mk_fun_ty ty bool_ty);
                    concl th2,`Q:bool`] pth' in
    MP (MP th5 th4) th1;;

let rec mlc4b_chooses (vs:term list) (exth:thm) (th:thm) =
  match vs with
    [] -> PROVE_HYP exth th
  | v::rest ->
      let x,b = dest_exists(concl exth) in
      let b' = if v = x then b else vsubst [v,x] b in
      mlc4b_choose (v,exth) (mlc4b_chooses rest (ASSUME b') th);;

(* The facts of the two chains of levels from the frame (f2 = its conjuncts) *)
(* and the equations of the levels in the data (dths = its conjuncts; ev =   *)
(* its letters by name): the clauses of MLJR_LEVELS_FRAME at every index of  *)
(* the first chain (minimal level N0 * p: MLJR_MIN_LEVEL_P) and at its index *)
(* 0; the clauses of MLC2_LINE_LEVELS at every index of the second chain     *)
(* above NI 0 (the tl j do not divide NI 0: MLC4B_LINE_FRESH); the bad       *)
(* primes of the curve and p lie in the set of primes.                       *)

let mlc4b_frame_facts (f2:thm list) (dths:thm list) (ev:string->term) =
  let a i = mlrsqt_from_pool f2 (el (i - 1) mlc4_top_ants) in
  let qi = `qi:num->num` and tl = `tl:num->num` and smin = `Smin:num->bool`
  and ni = `ni:num` and nl = `nl:num` and p = `p:num` in
  let ni0 = mk_comb(ev "NI",`0`) in
  let mf = mljm_min_strict (mlrsqt_first_consequent (a 24) :: f2) in
  let lfr = mlrsqt_use [] (mf @ dths @ f2)
    ["NI",ev "NI"; "qi",qi; "ni",ni; "n0",mlc4b_n0p; "Smin",smin; "p",p]
    MLJR_LEVELS_FRAME in
  let lf0 = CONJUNCTS(MP (SPEC `0` lfr) (SPEC ni LE_0)) in
  let fresh = mlrsqt_use [] (lf0 @ f2)
    ["tl",tl; "nl",nl; "qi",qi; "ni",ni; "Smin",smin; "n0",ni0; "p",p]
    MLC4B_LINE_FRESH in
  let lev = mlrsqt_use [] (fresh :: lf0 @ dths @ f2)
    ["NL",ev "NL"; "tl",tl; "nl",nl; "n0",ni0] MLC2_LINE_LEVELS in
  let bad = mlrsqt_mp f2 (BETA_RULE(ISPECL
    [smin; qi; ni; tl; nl; p; mljr_unr;
     `\q:num. ec_good_prime_for (A1,A2,A3,A4,A6) q`] MLC4B_BAD_IN_SP)) in
  let psp =
    let pin = a 23 in
    MP (prove(mk_imp(concl pin,
          mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,p),mlc4b_sp2)),
        SIMP_TAC[IN_UNION])) pin in
  lfr,lf0,lev,[bad; psp];;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION. data_th = the theorem on the data of the two chains.      *)
(* Result: that theorem with the letters imI, jmI, dlI, ioL, joL, dlL, alL   *)
(* and two conjuncts more: at every kk < ni the fifty-six clauses of the     *)
(* rung of the inserted prime qi kk between the cuts of the levels NI (SUC   *)
(* kk) and NI kk, at every jx < nl the sixty clauses of the rung of line     *)
(* type between the cuts of NL (SUC jx) and NL jx.                           *)
(*                                                                           *)
(* A rung statement is taken at the letters of the two levels (the lower     *)
(* level at the index SUC ix, the upper level at ix). Its hypotheses are     *)
(* conjuncts of the data at the two indices, of the frame, the equations of  *)
(* the levels and of their sets of primes (MLC4B_SEGMENT_STEP), and the      *)
(* clauses that tie the lower level to the chains (mlc4b_frame_facts).       *)
(* Choice makes the maps and the elements functions of the index.            *)
(* ------------------------------------------------------------------------- *)

let mlc4b_rungs_derive (data_th:thm) =
  let exD,cl,fvs,op,frame = mlc4b_enter data_th in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) and f2 = CONJUNCTS(ASSUME frame) in
  if length dths <> 40 then failwith "mlc4b_rungs_derive: the data" else
  let ev = mlrsqt_var evs in
  let d i = el i dths in
  let a i = mlrsqt_from_pool f2 (el (i - 1) mlc4_top_ants) in
  let lfr,lf0,lev,common = mlc4b_frame_facts f2 dths ev in
  let qi = `qi:num->num` and tl = `tl:num->num` and ni = `ni:num`
  and nl = `nl:num` and p = `p:num` in
  (* a rung statement at the letters of the two levels of the index ix       *)
  let rung_at (rung_th:thm) (ins:bool) (ix:term) =
    mlrsqt_spec (fvs @ evs)
      (mlc4b_level_names ev ins "" (mlc4b_suc ix) @
       mlc4b_level_names ev ins "'" ix @ ["sp",mlc4b_sp2])
      (INST_TYPE [mlc4_tyz,`:Z`] rung_th) in
  (* the index ix < n of a chain: ix <= n and SUC ix <= n *)
  let below (ix:term) (n:term) =
    let hlt = ASSUME (mk_binary "<" (ix,n)) in
    hlt,MP (SPECL [ix; n] LT_IMP_LE) hlt,
    EQ_MP (SYM(SPECL [ix; n] LE_SUC_LT)) hlt in
  let at_ix (th:thm) (ix:term) (h:thm) = CONJUNCTS(MP (SPEC ix th) h) in
  (* THE RUNGS OF THE INSERTED PRIMES *)
  let kk = mlrsqt_kk in
  let hlt,hle,sle = below kk ni in
  let eqs =
    [MP (SPEC kk (d 1)) hlt;
     MP (ISPECL [qi; ni; kk] MLC4B_SEGMENT_STEP) hlt] in
  let bi = rung_at MLC4B_RUNG_SQ true kk in
  let pool =
    hlt :: eqs @ at_ix (a 42) kk hlt @ at_ix lfr (mlc4b_suc kk) sle @
    at_ix (d 8) kk hlt @ at_ix (d 6) (mlc4b_suc kk) sle @
    at_ix (d 6) kk hle @ common @ f2 in
  let all_sq = GEN kk (DISCH (concl hlt) (mlrsqt_mp pool bi)) in
  (* THE RUNGS OF LINE TYPE *)
  let jx = mlrlnt_jx in
  let hlt',hle',sle' = below jx nl in
  let sj = mlc4b_suc jx in
  let eqs' =
    let seg = MP (ISPECL [tl; nl; jx] MLC4B_SEGMENT_STEP) hlt' in
    let rhs = rand(concl seg) in
    [MP (SPEC jx (d 3)) hlt';
     TRANS (AP_TERM (mk_comb(`(INSERT):num->(num->bool)->num->bool`,p)) seg)
           (ISPECL [p; lhand rhs; rand rhs] INSERT_COMM);
     MP (SPEC jx (d 5)) hlt'] in
  let levS = at_ix lev sj sle' in
  let lsub =
    ["NL",ev "NL"; "tl",tl; "nl",nl; "ni",ni; "n0",mk_comb(ev "NI",`0`);
     "qi",qi; "Smin",`Smin:num->bool`; "p",p; "jx",sj] in
  let fr15 = mlrsqt_use [] (levS @ lf0) lsub MLC4B_LINE_FRAME_PRIMES
  and fr16 = mlrsqt_use [] (levS @ lf0) lsub MLC4B_LINE_FRAME_ONCE in
  let ci = rung_at MLC4B_RUNG_LN false jx in
  let pool' =
    hlt' :: MP (SPEC jx (d 10)) hlt' :: fr15 :: fr16 :: eqs' @
    at_ix (a 64) jx hlt' @ at_ix (d 9) jx hlt' @ at_ix (d 7) sj sle' @
    at_ix (d 7) jx hle' @ common @ f2 in
  let all_ln = GEN jx (DISCH (concl hlt') (mlrsqt_mp pool' ci)) in
  (* the maps and the elements as functions of the index; the letters and    *)
  (* the inputs again                                                        *)
  let sk1,imI,b1 = mlc4b_skolem "imI" all_sq in
  let sk2,jmI,b2 = mlc4b_skolem "jmI" (ASSUME b1) in
  let sk3,dlI,b3 = mlc4b_skolem "dlI" (ASSUME b2) in
  let sk4,ioL,c1 = mlc4b_skolem "ioL" all_ln in
  let sk5,joL,c2 = mlc4b_skolem "joL" (ASSUME c1) in
  let sk6,dlL,c3 = mlc4b_skolem "dlL" (ASSUME c2) in
  let sk7,alL,c4 = mlc4b_skolem "alL" (ASSUME c3) in
  let r0 = itlist SIMPLE_EXISTS (evs @ [imI; jmI; dlI; ioL; joL; dlL; alL])
    (CONJ (ASSUME eb) (CONJ (ASSUME b3) (ASSUME c4))) in
  let r7 = itlist mlc4b_choose
    [imI,sk1; jmI,sk2; dlI,sk3; ioL,sk4; joL,sk5; dlL,sk6; alL,sk7] r0 in
  let res = mlc4b_chooses evs exD r7 in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op)
                            (DISCH frame res))) in
  if frees(concl th) = [] then th
  else failwith "mlc4b_rungs_derive: free variables";;

(* THE RUNGS OF THE STRICT CHAIN.                                            *)

let CHAIN2_RUNGS_STRICT = mlc4b_rungs_derive CHAIN2_DATA_STRICT;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_rungs_saved_interface;;
type_invention_error := ml_rt_chain2_strict_rungs_saved_tie;;
