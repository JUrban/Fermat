(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE MINIMAL LEVEL *)
(* OF THE STRICT CHAIN on the side of the Hecke rings, for a curve that is   *)
(* multiplicative at p and not residually modular of any SQUAREFREE level    *)
(* prime to p (the antecedents 44 to 62 of the R = T theorem ML_RT_TOP2_     *)
(* STRICT on universal deformation rings, whose statement is the term        *)
(* ml_rt_top2_strict_text of FLT/ml_rt_chain2_texts.ml): the texts of        *)
(* its clauses and the parts of its derivation. The theorem of the minimal   *)
(* level is CHAIN3_MIN_STRICT of FLT/ml_rt_chain3_min_strict.ml.             *)
(*                                                                           *)
(* THE LEVEL is N0 * p, N0 squarefree and prime to p. Above it the levels of *)
(* the strict chain carry the CUT of their module by the operator of the     *)
(* central element (FLT/ml_aut_cut.ml), whose ring TA is a quotient of       *)
(* the local Hecke algebra; the rings of all levels of the R = T theorem     *)
(* have one type, so the minimal level stands at the letters of a cut too:   *)
(* the cut of the level N0 * p with no inserted prime, which is the whole    *)
(* module.                                                                   *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  MLC4_NOLOW_MODULE   the module form of "no lower level" under the        *)
(*                      hypothesis on SQUAREFREE levels: the localized       *)
(*                      module of a squarefree level prime to p at a system  *)
(*                      with the traces of the p-torsion is zero.            *)
(*                                                                           *)
(* HOW THE PROOFS GO. MLC4_NOLOW_MODULE is MLJS_NOLOW_MODULE of FLT/         *)
(* ml_rt_chain_strict.ml with "squarefree" in the place of "no cube of a     *)
(* prime divides": that proof reads its clause on cubes once, to show that   *)
(* the level itself is one of the levels of the hypothesis on the curve, and *)
(* it is repeated here word for word.                                        *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

(* Loading. The first line brings the strict chain: MLJS_EC_TRACES,          *)
(* mljt_nolow_module_tm, mljt_a_labels, the tools of the chain files         *)
(* (MLJD_LABELS_TAC, mljd_var, the builders of the minimal level), ML_AUT_   *)
(* EIGEN, ML_AUT_NE, ML_AUT_DICT_DOWN, ML_RM_EXC, MLDICT_THETA_INT_INL,      *)
(* MLJP_CORNER_SP and the constants ml_h1_eigen, ml_non_                     *)
(* eisenstein, ml_res_modular, ia_theta_frob. It stands first, so that every *)
(* file of its closure is read as in its own load.                           *)

let ml_rt_chain2_strict_min_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_strict.ml";;
(* The cut: ML_CUT_RING, ML_CUT_LEVEL, ML_CUT_LEVEL_RHO, the variables and   *)
(* hypotheses of the front (mlct_pvars, mlct_phyps, mlct_vars, mlcw_vars,    *)
(* mlcw_hyps) and the texts of its letters.                                  *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_cut_level_rho.ml";;
(* Two files of the closure of the next line, for the order of loading only  *)
(* (they are read as in the load of that line).                              *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_line_bound.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
(* For the order of loading only (the text cites no name of this file): the  *)
(* files of its closure are read here.                                       *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_rt_numcrit_le.ml";;
(* ML_CUT_EMPTY: with no inserted prime the cut is the whole module.         *)
type_invention_error := false;;
needs "FLT/ml_aut_cut_sep.ml";;
(* ml_rt_top2_strict_text: the statement of the R = T theorem ML_RT_TOP2_    *)
(* STRICT on universal deformation rings; its antecedents 44 to 62 are the   *)
(* clauses of the minimal level.                                             *)
type_invention_error := false;;
needs "FLT/ml_rt_chain2_texts.ml";;

let ml_rt_chain2_strict_min_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The module form of "no lower level" for squarefree levels.     *)
(* ========================================================================= *)

(* A statement with "squarefree X" in the place of every clause "no cube of  *)
(* a prime divides X".                                                       *)

let mlc4_cube_tpl = `!q. prime q ==> ~(q EXP 3 divides (X:num))`;;

let rec mlc4_sqf (t:term) : term =
  if can (term_match [] mlc4_cube_tpl) t
  then mk_comb(`squarefree`,rand(rand(rand(snd(dest_forall t)))))
  else match t with
         Comb(a,b) -> mk_comb(mlc4_sqf a,mlc4_sqf b)
       | Abs(v,b) -> mk_abs(v,mlc4_sqf b)
       | _ -> t;;

let mlc4_nolow_module_tm = mlc4_sqf mljt_nolow_module_tm;;

if aconv mlc4_nolow_module_tm mljt_nolow_module_tm ||
   can (find_term (fun u -> u = `3`)) mlc4_nolow_module_tm
then failwith "ml_rt_chain2_strict_min: the statement on squarefree levels"
else ();;

(* ------------------------------------------------------------------------- *)
(* MLC4_NOLOW_MODULE. Let the curve (A1,A2,A3,A4,A6), with irreducible       *)
(* p-torsion, not be residually modular of any squarefree level prime to p,  *)
(* let Lv be such a level, th a system with values in k that has the traces  *)
(* of r (the p-torsion of the curve) at the Frobenius elements outside sp,   *)
(* and spx a finite set that holds sp, p and the bad primes of the curve.    *)
(* Then the module of the level Lv at the set sp localized at th is zero.    *)
(* The proof is that of MLJS_NOLOW_MODULE: an eigenvector for th             *)
(* (ML_AUT_EIGEN) is one for an integer system that is the system of the     *)
(* curve outside spx (MLJS_EC_TRACES), so an eigenform of level Lv is        *)
(* congruent to it (ML_AUT_DICT_DOWN) and the curve is residually modular of *)
(* level Lv (ML_RM_EXC, with the exceptional set spx): Lv is squarefree and  *)
(* prime to p.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLC4_NOLOW_MODULE = prove
 (mlc4_nolow_module_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLJD_LABELS_TAC mljt_a_labels) THEN
  USE_THEN "a16" (ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  (* a Frobenius element at every prime, with the trace of r *)
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `A1:int`; `A2:int`;
    `A3:int`; `A4:int`; `A6:int`] MLJS_EC_TRACES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "frob")] THEN
  (* th is an integer at the primes outside sp *)
  SUBGOAL_THEN
   `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
         ==> ?z. (th:num+int->K) (INL l1) = ring_of_int (k:K ring) z`
   (LABEL_TAC "lift") THENL
   [X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "frob" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
     (X_CHOOSE_THEN `f:A->A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o CONJUNCT1)))))) THEN
    USE_THEN "a19" (MP_TAC o SPECL
      [`l1:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o
      GEN_REWRITE_RULE I [ia_theta_frob]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* th is the system of the curve outside spx *)
  SUBGOAL_THEN
   `!l1. prime l1 /\ ~(l1 IN (spx:num->bool))
         ==> (th:num+int->K) (INL l1) =
             ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) l1)`
   (LABEL_TAC "thec") THENL
   [X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((l1:num) IN sp)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l1:num) IN spx)` THEN
      REWRITE_TAC[] THEN USE_THEN "a13" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "frob" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
     (X_CHOOSE_THEN `f:A->A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o CONJUNCT2)))))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
        UNDISCH_TAC `~((l1:num) IN spx)` THEN REWRITE_TAC[] THEN
        USE_THEN "a14" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((p:num) IN spx)` THEN REWRITE_TAC[] THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "a19" (MP_TAC o SPECL
      [`l1:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o
      GEN_REWRITE_RULE I [ia_theta_frob]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1)];
    ALL_TAC] THEN
  (* an integer system c with the values of th outside sp *)
  SUBGOAL_THEN
   `?c:num->int.
       (!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
             ==> (th:num+int->K) (INL l1) = ring_of_int (k:K ring) (c l1)) /\
       (!l1. prime l1 /\ ~(l1 IN (spx:num->bool))
             ==> c l1 = ec_ap (A1,A2,A3,A4,A6) l1)`
   (X_CHOOSE_THEN `c:num->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))) THENL
   [EXISTS_TAC
     `\l1. if l1 IN (spx:num->bool)
           then @z. (th:num+int->K) (INL l1) = ring_of_int (k:K ring) z
           else ec_ap (A1,A2,A3,A4,A6) l1` THEN
    BETA_TAC THEN CONJ_TAC THEN X_GEN_TAC `l1:num` THEN STRIP_TAC THENL
     [COND_CASES_TAC THENL
       [CONV_TAC SELECT_CONV THEN USE_THEN "lift" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "thec" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* an eigenvector for th is one for the system of c; c is not Eisenstein *)
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `Lv:num`; `sp:num->bool`; `k:K ring`; `pl:L->K`;
    `th:num+int->K`] ML_AUT_EIGEN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_h1_eigen Lv (group_carrier(unit_group(integer_mod_ring Lv)))
      (k:K ring) sp (th:num+int->K)
    ==> ml_h1_eigen Lv (group_carrier(unit_group(integer_mod_ring Lv)))
          k sp (ml_theta_int k c)`
   (fun imp -> DISCH_THEN(ASSUME_TAC o MATCH_MP imp)) THENL
   [REWRITE_TAC[ml_h1_eigen; MLDICT_THETA_INT_INL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev"))) THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ev" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ml_non_eisenstein (k:K ring) sp (ml_theta_int k c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`qb:A ring`; `(A1:int,A2:int,A3:int,A4:int,A6:int)`; `p:num`;
      `k:K ring`; `spx:num->bool`] ML_AUT_NE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ml_non_eisenstein; MLDICT_THETA_INT_INL] THEN
    DISCH_THEN(LABEL_TAC "ne") THEN X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
    USE_THEN "ne" (MP_TAC o SPEC `m0:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN
    USE_THEN "c2" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((q:num) IN spx)` THEN REWRITE_TAC[] THEN
    USE_THEN "a13" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* an eigenform of level Lv congruent to c; residually modular *)
  MP_TAC(ISPECL [`p:num`; `Lv:num`; `sp:num->bool`; `c:num->int`; `k:K ring`]
    ML_AUT_DICT_DOWN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ml_res_modular] THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `mm:complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `Lv:num`; `fm:complex->complex`; `mm:complex->bool`; `spx:num->bool`]
   ML_RM_EXC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "c2" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "cong" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((l1:num) IN spx)` THEN REWRITE_TAC[] THEN
    USE_THEN "a13" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "a7" MP_TAC THEN REWRITE_TAC[] THEN
  EXISTS_TAC `Lv:num` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 2. Three general lemmas.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type of the subsets of an infinite type is infinite.                  *)
(* ------------------------------------------------------------------------- *)

let MLC4_INFINITE_POWERSET = prove
 (`INFINITE(:A) ==> INFINITE(:A->bool)`,
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `\x:A. {x}` MLJM_INFINITE_OF_INJECTION) THEN
  ASM_REWRITE_TAC[SET_RULE `!a b:A. {a} = {b} <=> a = b`]);;

(* ------------------------------------------------------------------------- *)
(* An isomorphism of modules stays one when the action on the target is      *)
(* replaced by an action that agrees with it on the carrier.                 *)
(* ------------------------------------------------------------------------- *)

let MLC4_MODULE_ISOMORPHISM_TARGET_ACTION = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) (H:C group) (t:A->C->C)
    (t':A->C->C) (f:B->C).
        (!a y. a IN ring_carrier r /\ y IN group_carrier H
               ==> t' a y = t a y) /\
        module_isomorphism r ((G,s),(H,t)) f
        ==> module_isomorphism r ((G,s),(H,t')) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_isomorphism; module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq")
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lin"))
     ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B->C) x IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G:B group,H:C group) f` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "eq" (MP_TAC o SPECL [`a:A`; `(f:B->C) x`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "lin" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A module in which the part killed by a set of scalars is not zero is not  *)
(* zero.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLC4_PART_NONZERO = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (s:A->bool).
        module r (G,e) /\ s SUBSET ring_carrier r /\
        ~({x | x IN group_carrier G /\
               (!a. a IN s ==> e a x = group_id G)} = {group_id G})
        ==> ~(group_carrier G = {group_id G})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_REWRITE_TAC[IN_SING] THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  UNDISCH_TAC `(s:A->bool) SUBSET ring_carrier r` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 3. THE MINIMAL LEVEL AT THE LETTERS OF THE CUT: the terms.        *)
(*                                                                           *)
(* The letters of one level are the 25 variables of the front of the cut     *)
(* with a point (N sp O k pl theta thetabar l0 p eT bT n es ms i0 pik e LT   *)
(* INs Ti sT eI piTi N0 bs) and qb, r, rT; the letters of its cut are terms  *)
(* in them: Th the local Hecke algebra, hT its structure map, pT its residue *)
(* map, Mo the localized module, Acut the cut, AG its group, TA the ring of  *)
(* the cut, sA the coset map, pTA and piA the residue map and the point of   *)
(* TA. The Hecke letters of the R = T theorem at the index ni are ThI ni :=  *)
(* TA, hTI ni := \c. sA (hT c), pTI ni := pTA, rT ni := \g. ring_matrix_map  *)
(* sA (rT g), FrI ni := the Frobenius elements outside sp, MoI ni := AG,     *)
(* eTI ni := coset_action eT.                                                *)
(* ========================================================================= *)

let mlc4_o = `O:R ring`;;
let mlc4_th = mlct_pparse mlcm_s_th and mlc4_ht = mlct_pparse mlcm_s_ht
and mlc4_pt = mlct_pparse mlcv_s_pt and mlc4_mo = mlct_pparse mlcm_s_mo
and mlc4_acut = mlct_pparse mlct_s_a and mlc4_ag = mlct_pparse mlci_s_ag
and mlc4_ta = mlct_pparse mlci_s_ta and mlc4_sa = mlct_pparse mlci_s_sa
and mlc4_pta = mlct_pparse mlcv_s_pta and mlc4_hta = mlct_pparse mlcv_s_hta
and mlc4_ea = mlct_pparse mlci_s_ea;;
let mlc4_ra =
  let gv = `g:A->A` in
  mk_abs(gv,list_mk_icomb "ring_matrix_map" [mlc4_sa; mk_comb(mlcw_rt,gv)]);;
let mlc4_tyz = hd(snd(dest_type(type_of mlc4_ta)))
and mlc4_tyx = hd(snd(dest_type(type_of mlc4_ag)));;
let mlc4_ni = `ni:num` and mlc4_smin = `Smin:num->bool`;;

(* The six clauses of the datum rT over Th (adic; it reduces to r; traces    *)
(* and determinants at the Frobenius elements outside sp; unramified outside *)
(* N and p; cyclotomic determinant; unipotent on inertia at the primes that  *)
(* divide N once): the first six clauses of ML_T1_RHO_STRICT at the letters. *)

let mlc4_datum =
  let ety nm = hd(snd(dest_type(type_of(mlrsqt_var mljs_vars nm)))) in
  let tyin = [`:A`,ety "k"; `:R`,ety "O"; `:K`,ety "kf"] in
  let fv nm = inst tyin (mlrsqt_var mljs_vars nm) in
  map (fun c -> vsubst [mlcw_qb,fv "k"; mlc4_o,fv "O"; `k:K ring`,fv "kf";
                        mlcw_r,fv "rbar"; `p:num`,fv "lam";
                        mlcw_rt,inst tyin mljs_rt] (inst tyin c))
      (mljs_cl (0--5));;

if not(forall2 aconv (map (fun i -> el i mlc4_datum) [0; 1; 3; 4; 5])
                     (map (fun i -> el i mlcw_hyps) (53--57)))
then failwith "ml_rt_chain2_strict_min: the datum" else ();;

(* The antecedents of ML_RT_TOP2_STRICT at the types of the cut (the rings   *)
(* of both chains are rings of cosets), with O for its ring l; a term of the *)
(* R = T theorem at the letters of the cut of the index ni.                  *)

let mlc4_top_ants =
  let tm = inst [mlc4_tyz,`:T`; mlc4_tyz,`:Z`; mlc4_tyx,`:X`;
                 mk_fun_ty mlc4_tyx bool_ty,`:Y`; `:R`,`:L`]
                ml_rt_top2_strict_text in
  map (vsubst [mlc4_o,`l:R ring`])
      (conjuncts(lhand(snd(strip_forall tm))));;

let mlc4_tfv = mlrsqt_var (frees(list_mk_conj mlc4_top_ants));;

let mlc4_min_sub =
  let at nm = mk_comb(mlc4_tfv nm,mlc4_ni) in
  [mlc4_ta,at "ThI"; mlc4_hta,at "hTI"; mlc4_pta,at "pTI"; mlc4_ra,at "rT";
   mlrsqt_frobset,at "FrI"; mlc4_ag,at "MoI"; mlc4_ea,at "eTI"];;

let mlc4_at_cut (tm:term) =
  rand(concl(REDEPTH_CONV BETA_CONV (subst mlc4_min_sub tm)));;

let mlc4_min_frame = map (fun i -> el i mlc4_top_ants) (0--42)
and mlc4_min_targets =
  map (fun i -> mlc4_at_cut (el i mlc4_top_ants)) (43--61);;

(* The hypotheses of the minimal level beyond the frame (the antecedents 1   *)
(* to 43), the front of the cut and the datum: no inserted prime; p is of    *)
(* line type; THE STRICT CLAUSE OVER THE RING OF THE CUT; the system at the  *)
(* set Smin (its values, its character thm of the Hecke algebra at Smin);    *)
(* the level against Smin; the set sp of the chain against Smin.             *)

let mlc4_strict =
  list_mk_icomb "galois_rep_strict_ordinary_at"
   [`(subfield_generated (qb:A ring) {},qb)`; `I:A->A`; mlc4_ta;
    list_mk_icomb "ring_kernel" [mk_pair(mlc4_ta,`k:K ring`); mlc4_pta];
    mlc4_ra; `p:num`];;

let mlc4_min_extra =
  [`(INs:num->bool) = {}`; `(p:num) IN LT`; mlc4_strict;
   `!t. (thetabar:num+int->K) t IN ring_carrier (k:K ring)`;
   `!d. (thetabar:num+int->K) (INR d) = ring_1 (k:K ring)`;
   `ia_theta_frob (qb:A ring) (r:(A->A)->K^2^2) (k:K ring) Smin
      (thetabar:num+int->K)`;
   `ml_non_eisenstein (k:K ring) Smin (thetabar:num+int->K)`;
   `ring_homomorphism (gamma0_hecke_algebra N Smin,(k:K ring))
      (thm:((complex->complex)->complex->complex)->K)`;
   `!l1. prime l1 /\ ~(l1 IN Smin)
         ==> (thm:((complex->complex)->complex->complex)->K)
               (heckerest N (hecke l1 2)) =
             (thetabar:num+int->K) (INL l1)`;
   `!q. prime q /\ q divides N ==> q IN (Smin:num->bool)`;
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> q divides N /\ ~(q EXP 2 divides N)`;
   `(Smin:num->bool) SUBSET sp`;
   `!q. q IN (sp:num->bool) /\ ~(q IN Smin) ==> prime q /\ ~(q = p)`;
   `!q v m f.
        q IN (sp:num->bool) /\ ~(q IN Smin) /\
        valuation_lies_over (qb:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
        ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) f) =
            (thetabar:num+int->K) (INL q)`];;

let mlc4_setify (l:term list) =
  rev(itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc)
             (rev l) []);;

let mlc4_min_hyps =
  mlc4_setify(mlc4_min_frame @ mlct_phyps @ mlc4_datum @ mlc4_min_extra);;

(* ========================================================================= *)
(* Section 4. THE PARTS OF THE DERIVATION (FLT/                              *)
(* ml_rt_chain3_min_strict.ml puts them together), by rules: every cited     *)
(* theorem is specialized at the letters by the names of its variables and   *)
(* its antecedents are found, up to alpha, in a pool of theorems.            *)
(* ========================================================================= *)

(* A theorem by a tactic that may use theorems with hypotheses: the result   *)
(* carries them (prove refuses such a result).                               *)

let mlc4_prove ((t:term),(tac:tactic)) : thm =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else EQ_MP (ALPHA t' t) th;;

(* The facts of the level: the pool of the hypotheses; the twenty clauses of *)
(* ML_CUT_LEVEL; the eight of ML_CUT_RING; those of ML_T1_RING; the datum;   *)
(* qbar_setting; the places; the coefficient ring; the Frobenius set and the *)
(* generation of Th; the six clauses of ML_CUT_LEVEL_RHO at the Frobenius    *)
(* set. Result: the pool, and the lists lv, rg, lr, gen.                     *)

let mlc4_min_facts (vars:term list) =
  let use = mlrsqt_use vars and fromp = mlrsqt_from_pool in
  let pool0 = CONJUNCTS(ASSUME(list_mk_conj mlc4_min_hyps)) in
  let fp = fromp pool0 (list_mk_conj mlct_phyps) in
  let lv = CONJUNCTS(MP (SPECL mlct_pvars ML_CUT_LEVEL) fp) in
  let rgi = SPECL mlct_vars ML_CUT_RING in
  let rg = CONJUNCTS(MP rgi (fromp pool0 (lhand(concl rgi)))) in
  let t1 = CONJUNCTS(MATCH_MP ML_T1_RING
    (fromp pool0 (list_mk_conj(map (fun i -> el i mlct_phyps) (2--15))))) in
  let dat = map (fromp pool0) mlc4_datum in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (el 0 dat) in
  let tr = mlrsqt_first_consequent (el 2 dat) in
  let a i = fromp pool0 (el (i - 1) mlc4_min_frame) in
  let qbs = EQ_MP (SYM(ISPEC mlcw_qb qbar_setting))
                  (CONJ (a 2) (CONJ (a 1) (a 3))) in
  let fv = mlrsqt_var vars in
  let places = use pool0 ["pv",fv "Vq"; "pm",fv "M"; "sp",fv "sp"]
                   MLRSQT_PLACES in
  let coeff = CONJUNCTS(use pool0 ["l",mlc4_o] MLRSQT_COEFF_FACTS) in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (el 4 rg) in
  let psp = MATCH_MP
    (SET_RULE `!s t (x:num). s SUBSET t /\ x IN s ==> x IN t`)
    (CONJ (fromp pool0 `(Smin:num->bool) SUBSET sp`) (a 23)) in
  let pool1 =
    [qbs; hom; tr; places; sth; psp] @ coeff @ t1 @ rg @ lv @ dat @ pool0 in
  let gen = CONJUNCTS(use pool1 ["k",mlcw_qb; "kf",`k:K ring`]
                          MLT1_RHO_TRACES_GENERATE) in
  let lri = SPECL (mlct_pvars @ [mlcw_qb; mlcw_r; mlcw_rt; mlrsqt_frobset])
                  ML_CUT_LEVEL_RHO in
  let lr = CONJUNCTS(MP lri (fromp (gen @ pool1) (lhand(concl lri)))) in
  gen @ lr @ pool1,lv,rg,lr,gen,hom,sth;;

(* The clauses of the representation over TA in the forms of the R = T       *)
(* theorem (unramified outside Smin; unipotent at Smin without p), and "the  *)
(* module is not zero".                                                      *)

let mlc4_min_forms (vars:term list) (pool:thm list) (lv:thm list)
                   (lr:thm list) =
  let fromp = mlrsqt_from_pool in
  let unr_i = mlrsqt_spec vars
    ["a",mlc4_ta; "rT",mlc4_ra; "ix",mlc4_ni] MLT1B_UNRAMIFIED_FORM in
  let prm =
    fromp pool `!q. prime q /\ q divides N ==> q IN (Smin:num->bool)` in
  let prm' = MP (prove(mk_imp(concl prm,
                   el 2 (conjuncts(lhand(concl unr_i)))),MESON_TAC[])) prm in
  let c_unr = mlrsqt_mp (prm' :: pool) unr_i in
  let uni_i = mlrsqt_spec vars ["a",mlc4_ta; "rT",mlc4_ra]
                MLT1B_UNIPOTENT_FORM in
  let tie = fromp pool
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> q divides N /\ ~(q EXP 2 divides N)`
  and a24 = fromp pool (el 23 mlc4_min_frame) in
  let tie' = MP (prove(mk_imp(mk_conj(concl tie,concl a24),
                   el 1 (conjuncts(lhand(concl uni_i)))),MESON_TAC[]))
                (CONJ tie a24) in
  let c_unip = mlrsqt_mp (tie' :: pool) uni_i in
  let ksub = ISPECL [mlc4_ta; mlc4_o; rand(concl(el 6 lv))]
                    RING_KERNEL_SUBSET_CARRIER in
  let c_nz = MATCH_MP MLC4_PART_NONZERO
               (CONJ (el 10 lv) (CONJ ksub (el 17 lv))) in
  [c_unr; c_unip; c_nz; tie'];;

(* The isomorphism psi of MLJP_CORNER_SP at the letters of the cut. With no  *)
(* inserted prime the group AG of the cut is the module Mo (ML_CUT_EMPTY),   *)
(* and on it the action through TA is the action through Th (clause 7 of     *)
(* ML_CUT_RING): psi is an isomorphism onto (AG, the action through TA)      *)
(* (psi_cut), and the trace of the representation over TA at a Frobenius     *)
(* element acts through psi as the Hecke operator (p3_cut: RING_MATRIX_      *)
(* TRACE_MAP along sA). tm19, tm20 = the two clauses, as terms.              *)

let mlc4_min_psi (vars:term list) (pool:thm list) (rg:thm list)
                 (hom:thm) (sth:thm) (hth:thm) (cs_ex:thm)
                 (tm19:term) (tm20:term) =
  let fromp = mlrsqt_from_pool in
  let psiv,psib = dest_exists(concl cs_ex) in
  let psi_iso,psi_tr = CONJ_PAIR(ASSUME psib) in
  let cei = SPECL mlct_vars ML_CUT_EMPTY in
  let acut_eq = MP cei (fromp pool (lhand(concl cei))) in
  let ag_eq = TRANS (AP_TERM (rator mlc4_ag) acut_eq)
                    (ISPEC mlc4_mo SUBGROUP_GENERATED_GROUP_CARRIER) in
  let iso1 = SUBS [SYM ag_eq] psi_iso in
  let rg6 = el 6 rg in
  (* the two actions on AG *)
  let src,tgt = dest_pair(rand(rator(concl iso1))) in
  let t_old = rand tgt in
  let t_new = rand(rand(rand(rator tm19))) in
  let av = `a:R` and yv = mk_var("y",mlc4_tyx) in
  let act_tm = list_mk_forall([av; yv],mk_imp(mk_conj
    (mk_comb(mk_comb(`(IN):R->(R->bool)->bool`,av),
             mk_comb(`ring_carrier:R ring->R->bool`,mlc4_o)),
     mk_comb(mk_comb(mk_const("IN",[mlc4_tyx,`:A`]),yv),
             list_mk_icomb "group_carrier" [mlc4_ag])),
    mk_eq(list_mk_comb(t_new,[av; yv]),list_mk_comb(t_old,[av; yv])))) in
  let act_eq = mlc4_prove(act_tm,
    REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC rg6 THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC mlc4_o THEN
      CONJ_TAC THENL [ACCEPT_TAC hth; FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC]) in
  let psi_cut = MP
    (ISPECL [mlc4_o; fst(dest_pair src); snd(dest_pair src); mlc4_ag;
             t_old; t_new; psiv] MLC4_MODULE_ISOMORPHISM_TARGET_ACTION)
    (CONJ act_eq iso1) in
  (* the traces *)
  let vs20,b20 = strip_forall tm20 in
  let fvar = el 3 vs20 and xvar = el 4 vs20 in
  let gal = fst(dest_pair(rand(rator(concl hom)))) in
  let rtf = mk_comb(mlcw_rt,fvar) in
  let trth = list_mk_icomb "ring_matrix_trace" [mlc4_th; rtf] in
  let p3_cut = mlc4_prove(tm20,
    MAP_EVERY X_GEN_TAC vs20 THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
    SUBGOAL_THEN (list_mk_icomb "ring_matrix" [mlc4_th; rtf]) ASSUME_TAC THENL
     [MATCH_MP_TAC MLRLNT_REP_MATRIX THEN EXISTS_TAC gal THEN
      CONJ_TAC THENL [ACCEPT_TAC hom; ALL_TAC] THEN
      MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [el 1 vs20; el 2 vs20; el 0 vs20] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [mlc4_th; mlc4_ta; mlc4_sa; rtf] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ACCEPT_TAC sth; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [trth; mk_comb(psiv,xvar)] rg6) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC psi_cut THEN
      REWRITE_TAC[module_isomorphism; module_homomorphism;
                  group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT1) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL vs20 psi_tr) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]) in
  psi_cut,p3_cut;;

(* Beta reduction of a term.                                                 *)

let mlc4_beta (tm:term) = rand(concl(REDEPTH_CONV BETA_CONV tm));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_min_saved_interface;;
type_invention_error := ml_rt_chain2_strict_min_saved_tie;;
