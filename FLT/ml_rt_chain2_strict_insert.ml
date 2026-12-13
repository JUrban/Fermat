(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, second part: under the frame *)
(* of the lift for a curve that is multiplicative at p and not residually    *)
(* modular of any squarefree level prime to p, the newform of the minimal    *)
(* level and the core of the chain of the primes inserted with their         *)
(* squares, at the set of primes of both chains.                             *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  MLSD_COMBINED_SUBSET        Smin with the combined chain of the tl j and *)
(*                              the qi j lies in Smin with the qi j and the  *)
(*                              tl j.                                        *)
(*  CHAIN2_INSERT_CORE_STRICT   under the frame there are a normalized       *)
(*                              newform of level N0 * p whose eigenvalues    *)
(*                              reduce to the traces of r and to the a_q of  *)
(*                              the curve, the levels NI kk, the systems,    *)
(*                              the characters, and at every level the       *)
(*                              common antecedent with a corner realization. *)
(*                                                                           *)
(* HOW THE PROOF GOES. MLSD_BASE_NEWFORM (FLT/ml_rt_chain2_strict_data       *)
(* .ml) asks that every bad prime with unramified p-torsion is a term of ONE *)
(* chain: it is used at the chain of the tl j followed by the qi j, whose    *)
(* clauses come from the frame by the lemmas on two chains as one (FLT/      *)
(* ml_rt_chain2_data.ml). MLSD_INSERT_CORE (FLT/ml_rt_chain2_strict_         *)
(* core.ml) is used at the chain of the qi j and the set Smin with the qi j  *)
(* and the tl j, which holds the combined chain.                             *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

(* The statement of the data, the frame (mlsd_frame, mlsd_fvars,             *)
(* mlsd_sp2, mlsd_o), mlsd_prove, MLSD_BASE_NEWFORM; in its closure the      *)
(* rules of two chains as one (mlc2_qc, mlc2_combined_clause, mlc2_chooses), *)
(* mljt_first_halves, mljt_min_level_p, mljt_e1, MLJD_FINITE_INSERTED and    *)
(* the tools mlrsqt_from_pool, mlrsqt_mp. It stands first, so that every     *)
(* file of its closure is read as in its own load.                           *)

let ml_rt_chain2_strict_insert_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_data.ml";;
(* MLSD_INSERT_CORE.                                                         *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_core.ml";;

let ml_rt_chain2_strict_insert_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Two chains of primes as one.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The set Smin with the terms of the combined chain (first the tl j, then   *)
(* the qi j) lies in the set Smin with the qi j and the tl j.                *)
(* ------------------------------------------------------------------------- *)

let MLSD_COMBINED_SUBSET = prove
 (`!(Smin:num->bool) (qi:num->num) ni (tl:num->num) nl.
        Smin UNION
        {(\j. if j < nl then tl j else qi (j - nl)) j | j | j < nl + ni} SUBSET
        (Smin UNION {qi j | j | j < ni}) UNION {tl j | j | j < nl}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM SUBST1_TAC THEN COND_CASES_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `j - nl:num` THEN
      REWRITE_TAC[] THEN UNDISCH_TAC `j < nl + ni` THEN
      UNDISCH_TAC `~(j < nl)` THEN ARITH_TAC]]);;

(* ========================================================================= *)
(* Section 2. THE NEWFORM AND THE CORE OF THE FIRST CHAIN UNDER THE FRAME.   *)
(* By rules, from the conjuncts of the frame: every cited theorem is         *)
(* specialized at the letters and its antecedents are found, up to alpha, in *)
(* a pool of theorems.                                                       *)
(* ========================================================================= *)

(* A theorem in the letters of the first ladder (l : L ring) at the letters  *)
(* of the cut (O : R ring); the homomorphism of the coefficients of the      *)
(* newform; the membership of a number in a set.                             *)

let mlsd_olth (th:thm) = INST [mlsd_o,`l:R ring`] (INST_TYPE [`:R`,`:L`] th);;
let mlsd_e1 = inst [`:R`,`:L`] mljt_e1;;
let mlsd_inq (q:term) (s:term) =
  mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,q),s);;

(* The base at the COMBINED chain: the frame says that every bad prime other *)
(* than p with unramified p-torsion is a qi j or a tl j, the base theorem    *)
(* asks it of one chain. The 27 hypotheses are conjuncts of the frame, first *)
(* halves of them, or clauses on the terms of both chains. Result: there     *)
(* are f1 and e1 with the seven clauses of the base (the a_q of the curve    *)
(* outside Smin and the combined chain).                                     *)

let mlsd_ins_base (pool:thm list) =
  let bth = INST [`nl + ni`,`ni:num`; mlc2_qc,`qi:num->num`]
                 (mlsd_olth (SPEC_ALL MLSD_BASE_NEWFORM)) in
  let hyps = lhand(concl bth) in
  MP bth
     (mlrsqt_from_pool (map (mlc2_combined_clause pool) (conjuncts hyps))
                       hyps);;

(* The set of primes of the two chains: it is finite when Smin is, it holds  *)
(* Smin and the qi j.                                                        *)

let mlsd_sp2_facts =
  let fin = prove
   (mk_imp(`FINITE (Smin:num->bool)`,
           mk_comb(`FINITE:(num->bool)->bool`,mlsd_sp2)),
    DISCH_TAC THEN REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`{}:num->bool`; `qi:num->num`; `ni:num`]
        MLJD_FINITE_INSERTED) THEN
      REWRITE_TAC[FINITE_EMPTY; UNION_EMPTY];
      MP_TAC(ISPECL [`{}:num->bool`; `tl:num->num`; `nl:num`]
        MLJD_FINITE_INSERTED) THEN
      REWRITE_TAC[FINITE_EMPTY; UNION_EMPTY]])
  and ss = prove
   (mk_forall(`q:num`,mk_imp(`(q:num) IN (Smin:num->bool)`,
                             mlsd_inq `q:num` mlsd_sp2)),
    SIMP_TAC[IN_UNION])
  and q3 = prove
   (mk_forall(`j:num`,mk_imp(`j < ni`,
                             mlsd_inq `(qi:num->num) j` mlsd_sp2)),
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]) in
  fin,ss,q3;;

(* The eigenvalues of the newform reduce to the a_q of the curve at the      *)
(* primes outside the set of the two chains: the last clause of the base     *)
(* (k28b, outside Smin and the combined chain) and MLSD_COMBINED_SUBSET.     *)

let mlsd_k28 (k28b:thm) =
  let q = `q:num` in
  let sub = PURE_REWRITE_RULE[SUBSET]
    (SPECL [`Smin:num->bool`; `qi:num->num`; `ni:num`; `tl:num->num`;
            `nl:num`] MLSD_COMBINED_SUBSET) in
  let nin = mk_neg(mlsd_inq q mlsd_sp2) in
  let goal = mk_forall(q,mk_imp(mk_conj(`prime q`,nin),
                                rand(snd(dest_forall(concl k28b))))) in
  mlsd_prove(goal,
    X_GEN_TAC q THEN STRIP_TAC THEN MATCH_MP_TAC k28b THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
    UNDISCH_TAC nin THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC sub THEN FIRST_ASSUM ACCEPT_TAC);;

(* The core of the first chain at the set of primes of the two chains.       *)

let mlsd_ins_core (pool:thm list) =
  let cth = INST [mlsd_sp2,`sp:num->bool`]
                 (mlsd_olth (SPEC_ALL MLSD_INSERT_CORE)) in
  MP cth (mlrsqt_from_pool pool (lhand(concl cth)));;

(* THE DERIVATION: from the frame there are                                  *)
(* f1, e1 with the seven clauses of the base, and for them the letters of    *)
(* the core with its seventeen clauses at the set of the two chains. Result: *)
(* the two existence theorems, the variables and the body of the first.      *)

let mlsd_ins_ab () =
  let f2 = CONJUNCTS(ASSUME mlsd_frame) in
  let pool0 = mljt_first_halves f2 @ f2 in
  let bex = mlsd_ins_base pool0 in
  let bvs,bb = strip_exists(concl bex) in
  if not(bvs = [`f1:complex->complex`; mlsd_e1]) then
    failwith "mlsd_ins_ab: the letters of the base" else
  let bths = CONJUNCTS(ASSUME bb) in
  let ml = CONJUNCTS(mlrsqt_mp pool0 mljt_min_level_p) in
  let fin,ss,q3 = mlsd_sp2_facts in
  let finth = MP fin (mlrsqt_from_pool pool0 `FINITE (Smin:num->bool)`) in
  let k28 = mlsd_k28 (el 5 bths) in
  let cex = mlsd_ins_core ([k28; finth; ss; q3] @ ml @ bths @ pool0) in
  bex,bvs,bb,cex;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_insert_saved_interface;;
type_invention_error := ml_rt_chain2_strict_insert_saved_tie;;
