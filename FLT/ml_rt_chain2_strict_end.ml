(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, seventh part: THE LINES OVER *)
(* THE RINGS OF THE CUTS AND THE STATEMENT OF THE DATA.                      *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  ML_GALOIS_REP_LINE_AT_EQ   a line of a Galois representation at a prime  *)
(*    depends only on the values of the representation on the Galois group.  *)
(*  ML_GALOIS_REP_LINE_AT_FACTOR   a line over a quotient b of a ring a, for *)
(*    the image of a representation over a, goes to every ring to which a    *)
(*    maps with a larger kernel.                                             *)
(*  CHAIN2_DATA_STRICT   the data of the two chains (the statement mlsd_     *)
(*    data_stm of FLT/ml_rt_chain2_strict_data.ml).                          *)
(*                                                                           *)
(* HOW THE PROOF GOES. By rules, in the context of CHAIN2_LINE_POINTS_STRICT *)
(* (FLT/ml_rt_chain2_strict_lpoint.ml), which has all the clauses of         *)
(* the data but the lines. At a level jx < nl of the second chain, written   *)
(* NL (SUC jx) * tl jx, the representation over the image ring Ti of the     *)
(* level has a line at every tl j, jx <= j, with a scalar over zl j (ML_     *)
(* RUNG_LN_LINES; the residue map of Ti is that of the local Hecke algebra   *)
(* through the coset map, MLC2_IMAGE_RESIDUE). The ring TA of the cut is the *)
(* local Hecke algebra modulo the annihilator of a submodule of the module   *)
(* of the level (ML_CUT_RING), so the coset map sA factors through Ti (RING_ *)
(* HOMOMORPHISM_EPIMORPHISM_FACTOR); the factor carries the lines to TA (ML_ *)
(* GALOIS_REP_LINE_AT_BASE_CHANGE; the representation over TA agrees with    *)
(* the image of the one over Ti on the Galois group), and the residue map of *)
(* TA is that of the local Hecke algebra through sA (ML_CUT_LEVEL).          *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

(* CHAIN2_LINE_POINTS_STRICT with its rules (mlsl_first_chain, mlsp_second_  *)
(* chain, mlsp_at, mlsp_names, mlsl_theorem); in its closure the statement   *)
(* of the data, ML_CUT_RING, ML_CUT_LEVEL, MLC2_IMAGE_RESIDUE, ML_GALOIS_    *)
(* REP_LINE_AT_BASE_CHANGE, MLRSQT_ADIC_HOMOMORPHISM, MLRLNT_REP_MATRIX,     *)
(* GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE, ML_T1_RING.                        *)

let ml_rt_chain2_strict_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_lpoint.ml";;
(* ML_RUNG_LN_LINES.                                                         *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_rungln_lines.ml";;

let ml_rt_chain2_strict_end_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. A line of a Galois representation at a prime depends only on   *)
(* the values of the representation on the Galois group.                     *)
(* ========================================================================= *)

let MLSE_IN_GALOIS_GROUP = prove
 (`(!(k:A ring) (l:B ring) (h:A->B) Q s.
        s IN group_carrier(decomposition_group(k,l) h Q)
        ==> s IN group_carrier(galois_group(k,l) h)) /\
   (!(k:A ring) (l:B ring) (h:A->B) b Q s.
        s IN group_carrier(inertia_group(k,l) h b Q)
        ==> s IN group_carrier(galois_group(k,l) h)) /\
   (!(k:A ring) (l:B ring) (h:A->B) v m t s.
        is_frobenius_at (k,l) h (v,m) t s
        ==> s IN group_carrier(galois_group(k,l) h))`,
  REWRITE_TAC[is_frobenius_at; decomposition_group; inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let ML_GALOIS_REP_LINE_AT_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^2^2) r' t z.
        (!s. s IN group_carrier(galois_group(k,l) h) ==> r' s = r s) /\
        ml_galois_rep_line_at (k,l) h a r t z
        ==> ml_galois_rep_line_at (k,l) h a r' t z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_galois_rep_line_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "ln")) THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  USE_THEN "ln" (MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P:R^2^2` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(r':(B->B)->R^2^2) s = r s` SUBST1_TAC THENL
    [USE_THEN "eq" MATCH_MP_TAC THEN ASM_SMT_TAC[MLSE_IN_GALOIS_GROUP];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

(* The image of a matrix over r under two maps, when the composition is a    *)
(* third map on the carrier of r.                                            *)

let MLSE_MATRIX_MAP_FACTOR = prove
 (`!(r:A ring) (f:A->B) (g:B->C) (h:A->C) (m:A^N^M).
        ring_matrix r m /\ (!x. x IN ring_carrier r ==> g (f x) = h x)
        ==> ring_matrix_map g (ring_matrix_map f m) = ring_matrix_map h m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A line over a quotient b of a ring a, for the image of a representation   *)
(* over a, goes to every ring c to which a maps with a larger kernel: the    *)
(* map factors through b, the factor carries the line (ML_GALOIS_REP_LINE_   *)
(* AT_BASE_CHANGE), and the scalar of the line over c is the image of a      *)
(* preimage of the scalar over b.                                            *)

let ML_GALOIS_REP_LINE_AT_FACTOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (c:U ring)
    (f:R->S) (g:R->U) (r:(B->B)->R^2^2) t z.
        ring_epimorphism (a,b) f /\ ring_homomorphism (a,c) g /\
        ring_kernel (a,b) f SUBSET ring_kernel (a,c) g /\
        group_homomorphism (galois_group (k,l) h,general_linear_group a) r /\
        z IN ring_carrier b /\
        ml_galois_rep_line_at (k,l) h b (\s. ring_matrix_map f (r s)) t z
        ==> ?x. x IN ring_carrier a /\ f x = z /\
                ml_galois_rep_line_at (k,l) h c
                  (\s. ring_matrix_map g (r s)) t (g x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["epi"; "gh"; "ker"; "rh"; "zin"; "ln"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `c:U ring`; `f:R->S`; `g:R->U`]
    RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:S->U`
    (CONJUNCTS_THEN2 (LABEL_TAC "ph") (LABEL_TAC "pf"))) THEN
  USE_THEN "epi" (STRIP_ASSUME_TAC o REWRITE_RULE[ring_epimorphism]) THEN
  SUBGOAL_THEN `?x:R. x IN ring_carrier a /\ (f:R->S) x = z`
   (X_CHOOSE_THEN `x:R` STRIP_ASSUME_TAC) THENL
   [USE_THEN "zin" MP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `x:R` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_EQ THEN
  EXISTS_TAC `\s:B->B. ring_matrix_map (ph:S->U)
                (ring_matrix_map (f:R->S) ((r:(B->B)->R^2^2) s))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLSE_MATRIX_MAP_FACTOR THEN
    EXISTS_TAC `a:R ring` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[MLRLNT_REP_MATRIX]; USE_THEN "pf" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `b:S ring`; `c:U ring`; `ph:S->U`;
    `\s:B->B. ring_matrix_map (f:R->S) ((r:(B->B)->R^2^2) s)`; `t:num`;
    `z:S`] ML_GALOIS_REP_LINE_AT_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ph" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
      EXISTS_TAC `a:R ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "zin" ACCEPT_TAC;
      USE_THEN "ln" ACCEPT_TAC];
    ALL_TAC] THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(ph:S->U) z = g (x:R)` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 2. THE LINES OVER THE RING OF THE CUT OF A LEVEL OF THE SECOND    *)
(* CHAIN, by rules.                                                          *)
(* ========================================================================= *)

(* The variables of the front of the cut with a point; a term in them at the *)
(* letters of the level of index ix of the second chain, in the context (l0: *)
(* the auxiliary prime of the context).                                      *)

let mlse_front_names =
  ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"; "eT"; "bT";
   "n"; "es"; "ms"; "i0"; "pik"; "e"; "LT"; "INs"; "Ti"; "sT"; "eI"; "piTi";
   "N0"; "bs"];;

let mlse_at (l0:term) (ix:term) (tm:term) =
  vsubst [l0,mlsd_fv "l0"] (mlsd_at_ln ix tm);;

(* The cut of the level of index ix (lvJ: the 65 clauses of the level): the  *)
(* ring TA of the cut is the local Hecke algebra Th modulo the annihilator   *)
(* of a submodule of the module of the level (ML_CUT_RING), so an element of *)
(* Th that the coset map sT of the image ring kills is killed by the coset   *)
(* map sA of the cut; the residue map of TA is that of Th through sA (ML_    *)
(* CUT_LEVEL); the residue map of the image ring (MLC2_IMAGE_RESIDUE).       *)
(* Result: Th, sA and the lemma on the lines of a quotient at these rings;  *)
(* sT and sA are an epimorphism and a homomorphism; the inclusion of the     *)
(* kernels; the tie of TA; the existence of the residue map of Ti, a         *)
(* variable for it, its tie; the letters of the level by name.               *)

let mlse_cut_at (pool:thm list) (l0:term) (lvJ:thm list) (ix:term) =
  let at = mlse_at l0 ix in
  let names = map (fun s -> s,at (mlsd_z (mlsd_fv s))) mlse_front_names in
  let cl i = mlrsqt_from_pool lvJ (at (el i mlsd_level_clauses)) in
  let ring8 = CONJUNCTS(mlrsqt_use [] lvJ names ML_CUT_RING)
  and tieA = last(CONJUNCTS(mlrsqt_use [] lvJ names ML_CUT_LEVEL)) in
  let ta = at mlsd_ta and sa = at mlsd_sa in
  let epiT = cl 44 and kerT = cl 45 in
  let th,ti = dest_pair(rand(rator(concl epiT))) and st = rand(concl epiT) in
  let homA = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (el 4 ring8) in
  let sub = REWRITE_RULE[SUBSET]
    (MATCH_MP SUBMODULE_IMP_SUBSET (el 0 ring8)) in
  let carA = el 2 ring8 and kerA = el 5 ring8 in
  let av = mk_var("a",hd(snd(dest_type(type_of th))))
  and xm = fst(dest_forall(concl sub)) in
  let fac = ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; th; ti; ta;
    st; sa] ML_GALOIS_REP_LINE_AT_FACTOR in
  let kin = mlsd_prove(el 2 (conjuncts(lhand(snd(strip_forall(concl fac))))),
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN X_GEN_TAC av THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sz")) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(SPEC av kerA) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC av kerT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "sz" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    REWRITE_TAC[carA; CONJUNCT2 SUBGROUP_GENERATED] THEN
    X_GEN_TAC xm THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC sub THEN FIRST_ASSUM ACCEPT_TAC) in
  (* the residue map of the image ring *)
  let ring = CONJUNCTS(mlrsqt_use [] (lvJ @ pool) names ML_T1_RING) in
  let pt = rator(rhs(rand(snd(dest_forall(concl tieA)))))
  and mo,et = dest_pair(rand(concl(cl 23))) in
  let imres = mlrsqt_use [] (ring @ lvJ)
    ["a",th; "b",ti; "k",`k:K ring`; "f",st; "pa",pt; "G",mo; "s",et]
    MLC2_IMAGE_RESIDUE in
  let p0,pb = dest_exists(concl imres) in
  let ptiv = mk_var("pTi",type_of p0) in
  (th,sa,fac),(epiT,homA,kin,tieA),
  (imres,ptiv,ASSUME(vsubst [ptiv,p0] pb)),names;;

(* The lines at the level of index ix < nl (lt), written NL (SUC ix) * tl ix *)
(* (tw: the clauses of the line chain; cx: the clauses of its context;       *)
(* lev66: the 65 clauses of every level at the letters): over the image ring *)
(* by ML_RUNG_LN_LINES, then                                                 *)
(* over the ring of the cut. Result: the clause of the statement of the data *)
(* on the lines of the level.                                                *)

let mlse_lines_at (pool:thm list) (cvs:term list) (tw:thm list)
      (cx:string->thm) (lev66:thm) (ix:term) (lt:thm) =
  let nl = `nl:num` and jv = `j:num` in
  let l0 = mlrsqt_var cvs "l0" in
  let le = MP (SPECL [ix; nl] LT_IMP_LE) lt in
  let lvJ = CONJUNCTS(MP (SPEC ix lev66) le) in
  let at = mlse_at l0 ix in
  let (th,sa,fac),(epiT,homA,kin,tieA),(imres,ptiv,tieT),names =
    mlse_cut_at pool l0 lvJ ix in
  (* the lines over the image ring *)
  let eqJ = MP (SPEC ix (el 1 tw)) lt in
  let th0 = INST_TYPE [`:R`,`:L`] ML_RUNG_LN_LINES in
  let primed = map (fun s -> s ^ "'",assoc s names)
    ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
     "LT"; "Ti"; "sT"; "eI"; "piTi"] in
  let st1 = mlrsqt_spec []
      (["l",mlsd_o; "jx",ix; "N",mk_comb(mlsd_NL,mk_comb(`SUC`,ix));
        "sp",mlsd_sp2; "l0",l0; "pTi'",ptiv; "rT'",at mlcw_rt] @ primed)
      th0 in
  let ch = cx "ch"
  and f57 = mlrsqt_from_pool pool (el 57 (conjuncts mlsd_frame))
  and t1x = SPEC ix (el 2 tw) in
  let fam = mlsd_prove(last(conjuncts(lhand(concl st1))),
    X_GEN_TAC jv THEN STRIP_TAC THEN MP_TAC(SPEC jv ch) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC jv f57) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC jv THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC t1x THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]) in
  let linesTi = mlrsqt_mp
    ([fam; SUBS [eqJ] tieT] @ map (SUBS [eqJ]) lvJ @ pool) st1 in
  (* the lines over the ring of the cut *)
  let homR = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM
    (mlrsqt_from_pool lvJ (at (el 53 mlsd_level_clauses))) in
  let zv = fst(dest_exists(rand(snd(dest_forall(concl linesTi)))))
  and xv = mk_var("x",hd(snd(dest_type(type_of th)))) in
  let facj = SPECL [at mlcw_rt; mk_comb(`tl:num->num`,jv); zv] fac in
  let res = mlsd_prove(at mlsd_lines,
    X_GEN_TAC jv THEN DISCH_TAC THEN MP_TAC(SPEC jv linesTi) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN zv (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "zr") ASSUME_TAC))) THEN
    MP_TAC facj THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [ACCEPT_TAC epiT; ACCEPT_TAC homA; ACCEPT_TAC kin;
             ACCEPT_TAC homR; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN xv (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "xz") ASSUME_TAC))) THEN
    EXISTS_TAC (mk_comb(sa,xv)) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC (MATCH_MP MLJD_HOM_CARRIER homA) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPEC xv tieA) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPEC xv tieT) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "xz" SUBST1_TAC THEN USE_THEN "zr" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]) in
  CHOOSE (ptiv,imres) res;;

(* ========================================================================= *)
(* Section 3. THE THEOREM.                                                   *)
(*                                                                           *)
(* CHAIN2_DATA_STRICT: the statement mlsd_data_stm of the data of the two    *)
(* chains (FLT/ml_rt_chain2_strict_data.ml).                                 *)
(* For all the variables of the frame: the frame ==> there are               *)
(* the 36 letters of the two chains with the 40 clauses of the data: the     *)
(* levels NI, NL, NZ; the 65 clauses of every level of either chain; the     *)
(* clauses of every rung; the lines over the rings of the cuts of the levels *)
(* of the second chain below its top; the fourteen clauses of the minimal    *)
(* level; the fifteen equations of the junction of the two chains.           *)
(* ========================================================================= *)

let CHAIN2_DATA_STRICT =
  let (pool,cvs,sks,bths,cths,ml,lfr,ss,lth2,g2,nws,nths,piI),
      (vsA,wsA,vsT,wsT),(terms1,thms1),close = mlsl_first_chain () in
  let (tw,cx,_,_,_,_),ls,(terms2,thms2),inner =
    mlsp_second_chain pool cvs sks bths cths ml lfr ss lth2 g2 nws nths
                      piI in
  let jx = mlsd_jx in
  let lt = ASSUME (vsubst [jx,`ix:num`] `ix < nl`) in
  let ln10 = GEN jx (DISCH (concl lt)
    (mlse_lines_at pool cvs tw cx (el 4 thms2) jx lt)) in
  let th = mlsl_theorem "CHAIN2_DATA_STRICT" (vsA @ ls @ vsT)
    (wsA @ ls @ wsT) mlsd_data (ln10 :: thms1 @ thms2) inner close in
  if aconv (concl th) mlsd_data_stm then th
  else failwith "CHAIN2_DATA_STRICT: the statement";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_end_saved_interface;;
type_invention_error := ml_rt_chain2_strict_end_saved_tie;;
