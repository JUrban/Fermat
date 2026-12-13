(* ========================================================================= *)
(* Modularity lifting: THE RUNGS OF A CHAIN OF INSERTED PRIMES on the side   *)
(* of the Hecke rings (antecedent 62 of ML_RT_TOP_FLAT and antecedent 63 of  *)
(* ML_RT_TOP_ORD, the R = T theorems on universal deformation rings whose    *)
(* statements are terms of FLT/ml_rt_chain_texts.ml, at the Hecke data       *)
(* of the automorphic side).                                                 *)
(*                                                                           *)
(* THE CHAIN. Inserted primes qi 0, .., qi (ni - 1); levels NI ix for        *)
(* ix <= ni with NI ni the minimal level and NI ix = NI (SUC ix) * qi ix     *)
(* EXP 2; ONE set of primes Smin UNION {qi j | j < ni} for all indices. The  *)
(* DATA of the chain are, for every index, the objects of the level NI ix    *)
(* in the letters of FLT/ml_aut_rungsq_tside_step.ml: the systems thI        *)
(* ix, tbI ix, a corner realization, a representation rT ix with the         *)
(* clauses of ML_T1_RHO, a point piTI ix; for every ix < ni the clauses that *)
(* link the levels of ix and SUC ix; and the system of the minimal level at  *)
(* the set Smin. The Hecke rings, their structure and residue maps, the      *)
(* sets of Frobenius elements and the modules of the R = T theorems are      *)
(* lambda terms in the index.                                                *)
(*                                                                           *)
(* MAIN STATEMENTS. CHAIN_RUNGS_FLAT: under the frame of the lift for a      *)
(* curve good at p (the antecedents 1 to 42 of ML_RT_TOP_FLAT, the curve,    *)
(* its minimal level N0, the set Smin, the chain and the coefficient ring)   *)
(* and the DATA with NI ni = N0, there are imI, jmI, dlI such that for every *)
(* ix < ni the 56 clauses of the rung ix of ML_RT_TOP_FLAT hold at the       *)
(* lambda terms. CHAIN_RUNGS_ORD: the same under the frame of the lift for a *)
(* curve multiplicative at p (the flat chain below the rung at p).           *)
(*                                                                           *)
(* HOW THE PROOFS GO. One rung is ML_RUNG_SQ_TSIDE (FLT/                     *)
(* ml_aut_rungsq_tside_step.ml) at N := NI (SUC ix), the unprimed letters at *)
(* SUC ix, the primed ones at ix. Of its hypotheses, those on one level are  *)
(* conjuncts of the DATA at SUC ix, those on the two levels conjuncts of the *)
(* link at ix, those on the upper level conjuncts of the DATA at ix with the *)
(* level written NI (SUC ix) * qi ix EXP 2. Proved here: the head and the    *)
(* frame of the rung by the arithmetic of the levels (MLJR_LEVELS_FRAME:     *)
(* the primes of NI ix are in Smin or are qi j with ix <= j; the primes of   *)
(* Smin other than p divide NI ix exactly once; squares only at the inserted *)
(* primes, no cubes); the clause L1 on the squares (MLJR_LEVEL_L1, by        *)
(* MLRSQT_LEVEL_UP_SQ at every step); the clause L2 on the diamonds          *)
(* (MLJR_LEVEL_L2: it is a clause of the link, resp. of the system of the    *)
(* minimal level); the clause L3 at both levels by ML_T1_LEVEL_L3            *)
(* (FLT/ml_aut_cornersign.ml), whose hypotheses on the residual              *)
(* representation are the frame (a residual representation, absolutely       *)
(* irreducible, ramified at the primes of Smin other than p) and the traces  *)
(* at the Frobenius elements, read off the clauses of ML_T1_RHO              *)
(* (MLJR_RESIDUAL_TRACES); its clause at t = p is void because p does not    *)
(* divide a level. The witnesses are chosen for all indices at once          *)
(* (MLJR_SKOLEM3) and the clauses at the lambda terms are the beta           *)
(* expansions of the clauses of the rung.                                    *)
(*                                                                           *)
(* GENERALITY. The lemmas of Sections 1 and 2 are stated for a general       *)
(* minimal level n0 and do not mention the clauses of the representation     *)
(* (MLJR_MIN_LEVEL gives the facts on n0 = N0, MLJR_MIN_LEVEL_P those on     *)
(* n0 = N0 * p). The builder of the statement (mljr_statement) and the       *)
(* derivation (mljr_rungs_derive) take the rung theorem, the number of       *)
(* clauses of its representations, the minimal level, the statement of the   *)
(* R = T theorem with                                                        *)
(* its frame, the facts on the minimal level and the clause L3 at t = p as   *)
(* arguments, so that the chain of the levels divisible by p exactly once    *)
(* (ML_RUNG_SQ_TSIDE_STRICT and the R = T statement of that family) can use  *)
(* them with its own                                                         *)
(* proof of the clause at p; the two theorems of this file are the instances *)
(* at the flat family.                                                       *)
(*                                                                           *)
(* The statements of Section 5 are built by code from the statements of the  *)
(* theorems they use; the derivation (Section 4) is by rules. No constant    *)
(* is defined. The file pins the numeral priorities after its needs lines    *)
(* and restores the interface at its end.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

(* Loading. The files do not pin their numeral priorities. The four needs    *)
(* lines below stand in an order, and with calls of prioritize_<type>        *)
(* between them, such that a fresh load of this file reads every file of its *)
(* closure under the priorities of a fresh load of the needs line that       *)
(* brings it. Each line is for what the text cites of it (named at the       *)
(* line).                                                                    *)

let ml_rt_chain_rungs_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_RUNG_SQ_TSIDE; in its closure MLRSQT_LEVEL_SQ_NONZERO, MLRSQT_PRIME_   *)
(* DIVIDES_MUL_SQ, MLRSQT_POW_DIVIDES_MUL_SQ, MLRSQT_FRAME_UP_PRIMES,        *)
(* MLRSQT_FRAME_UP_ONCE, MLRSQT_LEVEL_UP_SQ, the terms of the letters of a   *)
(* level (mlrsqt_kk, mlrsqt_th_n and the others) and the tools mlrsqt_var,   *)
(* mlrsqt_from_pool, mlrsqt_mp, mlrsqt_spec, mlrsqt_use, mlrsqt_use_beta,    *)
(* mlrsqt_first_consequent (FLT/ml_aut_rungsq_tside.ml); ML_T1_RING,         *)
(* MLT1_TTL, MLT1_TTL_CARRIER (FLT/ml_aut_t1.ml).                            *)
needs "FLT/ml_aut_rungsq_tside_step.ml";;
(* ML_T1_LEVEL_L3.                                                           *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_aut_cornersign.ml";;
(* For the order of loading only (the text cites no name of this file): the  *)
(* files of its closure are read here.                                       *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/ordline.ml";;
needs "FLT/valuationtr23.ml";;
needs "FLT/ml_rt_type.ml";;
(* ml_rt_top_flat_text, ml_rt_top_ord_text: the statements of ML_RT_TOP_FLAT *)
(* and ML_RT_TOP_ORD (the antecedents of the frame and the rung as terms).   *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_rt_chain_texts.ml";;

let ml_rt_chain_rungs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. A chain of levels NI ix, ix <= ni, with                        *)
(* NI ix = NI (SUC ix) * qi ix EXP 2 above a minimal level NI ni = n0, for   *)
(* distinct primes qi j outside a set Smin and different from p.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The frame of the chain at every index. Let n0 be squarefree and not 0,    *)
(* with its primes in Smin, and let every q of Smin other than p divide n0.  *)
(* Then for ix <= ni: NI ix is not 0; its primes are in Smin or are qi j     *)
(* with ix <= j < ni; the q of Smin other than p divide it exactly once; p   *)
(* divides it iff p divides n0; a prime whose square divides it is a qi j,   *)
(* ix <= j < ni, is not p and its cube does not divide; and the squares of   *)
(* these qi j divide it.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLJR_LEVELS_FRAME = prove
 (`!(NI:num->num) (qi:num->num) ni n0 (Smin:num->bool) p.
        prime p /\ NI ni = n0 /\
        (!ix. ix < ni ==> NI ix = NI (SUC ix) * qi ix EXP 2) /\
        (!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)) /\
        (!i j. i < j /\ j < ni ==> ~(qi i = qi j)) /\
        ~(n0 = 0) /\
        (!q. prime q /\ q divides n0 ==> q IN Smin) /\
        (!q. prime q ==> ~(q EXP 2 divides n0)) /\
        (!q. q IN Smin /\ ~(q = p) ==> prime q /\ q divides n0)
        ==> !ix. ix <= ni
                 ==> ~(NI ix = 0) /\
                     (!q. prime q /\ q divides NI ix
                          ==> q IN Smin \/
                              (?j. ix <= j /\ j < ni /\ q = qi j)) /\
                     (!q. q IN Smin /\ ~(q = p)
                          ==> prime q /\ q divides NI ix /\
                              ~(q EXP 2 divides NI ix)) /\
                     (p divides NI ix <=> p divides n0) /\
                     (!t. prime t /\ t EXP 2 divides NI ix
                          ==> ~(t EXP 3 divides NI ix) /\ ~(t = p) /\
                              (?j. ix <= j /\ j < ni /\ t = qi j)) /\
                     (!j. ix <= j /\ j < ni ==> qi j EXP 2 divides NI ix)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["pp"; "top"; "chain"; "qis"; "dist"; "nz"; "sm"; "sqf"; "ram"]
    (CONJUNCTS th))) THEN
  MATCH_MP_TAC(MESON[LE_EXISTS]
   `(!d ix. ix + d = ni ==> P ix) ==> (!ix. ix <= ni ==> P ix)`) THEN
  INDUCT_TAC THEN X_GEN_TAC `ix:num` THEN REWRITE_TAC[ADD_CLAUSES] THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[NOT_LE];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ix < ni /\ SUC ix + d = ni` STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC ix`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["i1"; "i2"; "i3"; "i4"; "i5"; "i6"] (CONJUNCTS th))) THEN
  USE_THEN "chain" (MP_TAC o SPEC `ix:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "qis" (MP_TAC o SPEC `ix:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `~((qi:num->num) ix divides NI (SUC ix))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`qi:num->num`; `ni:num`; `ix:num`; `(NI:num->num) (SUC ix)`;
      `Smin:num->bool`]
     (SMT[LE_SUC_LT]
      `!(qi:num->num) ni ix N (Smin:num->bool).
          ~(qi ix IN Smin) /\ prime (qi ix) /\
          (!i j. i < j /\ j < ni ==> ~(qi i = qi j)) /\
          (!q. prime q /\ q divides N
               ==> q IN Smin \/ (?j. SUC ix <= j /\ j < ni /\ q = qi j))
          ==> ~(qi ix divides N)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLRSQT_LEVEL_SQ_NONZERO THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`(NI:num->num) (SUC ix)`; `Smin:num->bool`; `qi:num->num`; `ix:num`;
      `ni:num`] MLRSQT_FRAME_UP_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL
     [`(NI:num->num) (SUC ix)`; `Smin:num->bool`; `p:num`;
      `(qi:num->num) ix`] MLRSQT_FRAME_UP_ONCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    REMOVE_THEN "i4" (SUBST1_TAC o SYM) THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`(NI:num->num) (SUC ix)`; `(qi:num->num) ix`; `p:num`]
        MLRSQT_PRIME_DIVIDES_MUL_SQ) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `t = (qi:num->num) ix` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ARITH_RULE `3 = SUC 2`; EXP] THEN
        MP_TAC(SPECL [`(qi:num->num) ix`; `(NI:num->num) (SUC ix)`;
                      `(qi:num->num) ix EXP 2`] DIVIDES_RMUL2_EQ) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_0];
          DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `ix:num` THEN ASM_REWRITE_TAC[LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `t EXP 2 divides (NI:num->num) (SUC ix)` ASSUME_TAC THENL
     [MATCH_MP_TAC MLRSQT_POW_DIVIDES_MUL_SQ THEN
      EXISTS_TAC `(qi:num->num) ix` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "i5" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex"))) THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(t EXP 3 divides (NI:num->num) (SUC ix))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC MLRSQT_POW_DIVIDES_MUL_SQ THEN
      EXISTS_TAC `(qi:num->num) ix` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "ex" (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `SUC ix <= j` THEN ARITH_TAC];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_CASES_TAC `j:num = ix` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      MATCH_MP_TAC DIVIDES_RMUL THEN USE_THEN "i6" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`(ix:num) <= j`; `~(j:num = ix)`] THEN
      ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A prime that divides a level of the chain exactly once is in Smin.        *)
(* ------------------------------------------------------------------------- *)

let MLJR_LEVELS_ONCE = prove
 (`!(NI:num->num) (qi:num->num) ni n0 (Smin:num->bool) p.
        prime p /\ NI ni = n0 /\
        (!ix. ix < ni ==> NI ix = NI (SUC ix) * qi ix EXP 2) /\
        (!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)) /\
        (!i j. i < j /\ j < ni ==> ~(qi i = qi j)) /\
        ~(n0 = 0) /\
        (!q. prime q /\ q divides n0 ==> q IN Smin) /\
        (!q. prime q ==> ~(q EXP 2 divides n0)) /\
        (!q. q IN Smin /\ ~(q = p) ==> prime q /\ q divides n0)
        ==> !ix. ix <= ni
                 ==> !t. prime t /\ t divides NI ix /\
                         ~(t EXP 2 divides NI ix)
                         ==> t IN Smin`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `ix:num` THEN DISCH_TAC THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`NI:num->num`; `qi:num->num`; `ni:num`; `n0:num`; `Smin:num->bool`;
    `p:num`] MLJR_LEVELS_FRAME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ix:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(el 5 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `t:num` (el 1 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(t EXP 2 divides (NI:num->num) ix)` THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The minimal level of a chain from two descriptions by one predicate: N0   *)
(* is squarefree and prime to p, a prime q other than p divides N0 iff unr q *)
(* fails, and it is in Smin iff unr q fails (in the application: unr q says  *)
(* that a residual representation is unramified at q).                       *)
(* ------------------------------------------------------------------------- *)

let MLJR_MIN_LEVEL = prove
 (`!N0 p (Smin:num->bool) (unr:num->bool).
        squarefree N0 /\ ~(p divides N0) /\
        (!q. prime q /\ ~(q = p) ==> (q divides N0 <=> ~unr q)) /\
        (!q. prime q /\ ~(q = p) ==> (q IN Smin <=> ~unr q)) /\
        (!q. q IN Smin ==> prime q)
        ==> ~(N0 = 0) /\
            (!q. prime q /\ q divides N0 ==> q IN Smin) /\
            (!q. prime q ==> ~(q EXP 2 divides N0)) /\
            (!q. q IN Smin /\ ~(q = p) ==> prime q /\ q divides N0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_PRIME]) THEN
  ASM_MESON_TAC[]);;

(* The same for the minimal level N0 * p of a chain whose levels are         *)
(* divisible by p exactly once (p a prime of Smin that does not divide N0).  *)

let MLJR_MIN_LEVEL_P = prove
 (`!N0 p (Smin:num->bool) (unr:num->bool).
        squarefree N0 /\ prime p /\ ~(p divides N0) /\ p IN Smin /\
        (!q. prime q /\ ~(q = p) ==> (q divides N0 <=> ~unr q)) /\
        (!q. prime q /\ ~(q = p) ==> (q IN Smin <=> ~unr q)) /\
        (!q. q IN Smin ==> prime q)
        ==> ~(N0 * p = 0) /\
            (!q. prime q /\ q divides N0 * p ==> q IN Smin) /\
            (!q. prime q ==> ~(q EXP 2 divides N0 * p)) /\
            (!q. q IN Smin /\ ~(q = p) ==> prime q /\ q divides N0 * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N0:num`; `p:num`; `Smin:num->bool`; `unr:num->bool`]
    MLJR_MIN_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `squarefree(N0 * p)` ASSUME_TAC THENL
   [REWRITE_TAC[SQUAREFREE_MUL] THEN
    ASM_SIMP_TAC[PRIME_IMP_SQUAREFREE] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_IMP_NZ];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `N0:num`; `p:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
    ASM_MESON_TAC[SQUAREFREE_PRIME];
    ASM_MESON_TAC[DIVIDES_RMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Three witnesses for every index below ni, chosen at once.                 *)
(* ------------------------------------------------------------------------- *)

let MLJR_SKOLEM3 = prove
 (`!(P:num->A->B->C->bool) ni.
        (!ix. ix < ni ==> ?u v w. P ix u v w)
        ==> ?fu fv fw. !ix. ix < ni ==> P ix (fu ix) (fv ix) (fw ix)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The traces and determinants of a residual representation at the Frobenius *)
(* elements. Let r1 be an adic representation over a local ring a with       *)
(* residue map rs onto k that reduces to rbar, with the traces t1 p and the  *)
(* determinants p at the Frobenius elements at the primes p outside sx. If   *)
(* rs (t1 p) = t2 p, then rbar has the traces t2 p and the determinants p    *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MLJR_RESIDUAL_TRACES = prove
 (`!(qb:A ring) (a:T ring) j (k:K ring) (rs:T->K) (r1:(A->A)->T^2^2)
    (rbar:(A->A)->K^2^2) (sx:num->bool) (t1:num->T) (t2:num->K).
        qbar_setting qb /\
        residue_map (a,k) rs /\
        galois_rep_adic (subfield_generated qb {},qb) I a j r1 /\
        (!s. s IN group_carrier (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map rs (r1 s) = rbar s) /\
        (!p v m f. prime p /\ ~(p IN sx) /\ valuation_lies_over qb (v,m) p /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) p f
                   ==> ring_matrix_trace a (r1 f) = t1 p /\
                       ring_matrix_det a (r1 f) = ring_of_num a p) /\
        (!p. prime p /\ ~(p IN sx) ==> rs (t1 p) = t2 p)
        ==> !p v m f. prime p /\ ~(p IN sx) /\
                      valuation_lies_over qb (v,m) p /\
                      is_frobenius_at (subfield_generated qb {},qb) I
                                      (v,m) p f
                      ==> ring_matrix_trace k (rbar f) = t2 p /\
                          ring_matrix_det k (rbar f) = ring_of_num k p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[qbar_setting; residue_map; ring_epimorphism] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a ((r1:(A->A)->T^2^2) f)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated (qb:A ring) {},qb) I a j
        (r1:(A->A)->T^2^2)` THEN
    REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `rs:T->K`;
                 `(r1:(A->A)->T^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `rs:T->K`;
                 `(r1:(A->A)->T^2^2) f`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `rs:T->K`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* Section 2. Lemmas of the chain in the letters of the Hecke data: tbI ix   *)
(* the system of the level NI ix on the generators (INL t the value of T_t   *)
(* or U_t, INR d the value of the diamond of d), with values in k.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The clause L1 at every index: a prime whose square divides NI ix divides  *)
(* it exactly twice, is not p, and tbI ix is 0 at it. The minimal level is   *)
(* squarefree; at every step the system keeps its values at the primes of    *)
(* the lower level and is 0 at the inserted prime (MLRSQT_LEVEL_UP_SQ).      *)
(* ------------------------------------------------------------------------- *)

let MLJR_LEVEL_L1 = prove
 (`!(NI:num->num) (qi:num->num) ni n0 p (k:K ring)
    (tbI:num->num+int->K).
        NI ni = n0 /\
        (!q. prime q ==> ~(q EXP 2 divides n0)) /\
        (!ix. ix < ni ==> NI ix = NI (SUC ix) * qi ix EXP 2) /\
        (!ix. ix < ni ==> prime (qi ix)) /\
        (!ix. ix < ni ==> ~(qi ix divides NI (SUC ix))) /\
        (!ix. ix < ni ==> ~(qi ix = p)) /\
        (!ix. ix < ni
              ==> !l1. prime l1 /\ l1 divides NI (SUC ix)
                       ==> tbI ix (INL l1) = tbI (SUC ix) (INL l1)) /\
        (!ix. ix < ni ==> tbI ix (INL (qi ix)) = ring_0 k)
        ==> !ix. ix <= ni
                 ==> !t. prime t /\ t EXP 2 divides NI ix
                         ==> ~(t EXP 3 divides NI ix) /\ ~(t = p) /\
                             tbI ix (INL t) = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["top"; "sqf"; "chain"; "qp"; "qn"; "qne"; "tbs"; "tbz"]
    (CONJUNCTS th))) THEN
  MATCH_MP_TAC(MESON[LE_EXISTS]
   `(!d ix. ix + d = ni ==> P ix) ==> (!ix. ix <= ni ==> P ix)`) THEN
  INDUCT_TAC THEN X_GEN_TAC `ix:num` THEN REWRITE_TAC[ADD_CLAUSES] THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ix < ni /\ SUC ix + d = ni` STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC ix`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "chain" (MP_TAC o SPEC `ix:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`(NI:num->num) (SUC ix)`; `p:num`; `(qi:num->num) ix`; `k:K ring`;
    `(tbI:num->num+int->K) (SUC ix)`; `(tbI:num->num+int->K) ix`]
   MLRSQT_LEVEL_UP_SQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST (map (fun s -> USE_THEN s MATCH_MP_TAC)
               ["qp"; "qn"; "qne"; "tbs"; "tbz"]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The clause L2 at every index: tbI ix is 1 at the diamonds. At the minimal *)
(* level it is asked of the whole system; above it, it is a clause of the    *)
(* link with the level written NI (SUC ix) * qi ix EXP 2.                    *)
(* ------------------------------------------------------------------------- *)

let MLJR_LEVEL_L2 = prove
 (`!(NI:num->num) (qi:num->num) ni (k:K ring) (tbI:num->num+int->K).
        (!d. tbI ni (INR d) = ring_1 k) /\
        (!ix. ix < ni ==> NI ix = NI (SUC ix) * qi ix EXP 2) /\
        (!ix. ix < ni
              ==> !d. d IN group_carrier
                            (unit_group
                              (integer_mod_ring (NI (SUC ix) * qi ix EXP 2)))
                      ==> tbI ix (INR d) = ring_1 k)
        ==> !ix. ix <= ni
                 ==> !d. d IN group_carrier
                               (unit_group (integer_mod_ring (NI ix)))
                         ==> tbI ix (INR d) = ring_1 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "top")
   (CONJUNCTS_THEN2 (LABEL_TAC "chain") (LABEL_TAC "lk"))) THEN
  X_GEN_TAC `ix:num` THEN REWRITE_TAC[LE_LT] THEN STRIP_TAC THENL
   [USE_THEN "lk" (MP_TAC o SPEC `ix:num`) THEN
    USE_THEN "chain" (MP_TAC o SPEC `ix:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The set of primes of the chain: Smin with the inserted primes.            *)
(* ------------------------------------------------------------------------- *)

let MLJR_SP_HEAD = prove
 (`!(Smin:num->bool) (qi:num->num) ni p.
        FINITE Smin /\ p IN Smin
        ==> FINITE (Smin UNION {qi j | j | j < ni}) /\
            p IN Smin UNION {qi j | j | j < ni}`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN
  SUBGOAL_THEN `{(qi:num->num) j | j | j < ni} = IMAGE qi {j | j < ni}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The residue of the image of the family mlt1_ttl N sp in the local Hecke   *)
(* algebra: at a prime outside sp it is theta (T_p).                         *)
(* ------------------------------------------------------------------------- *)

let MLJR_RESIDUE_TTL = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
    (theta:((complex->complex)->complex->complex)->K).
        (!q. prime q /\ q divides N ==> q IN sp) /\
        (!t. t IN ring_carrier(gamma0_hecke_algebra N sp)
             ==> hecke_local_residue O (gamma0_hecke_algebra N sp) k pl theta
                  (hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
                    theta t) = theta t)
        ==> !p. prime p /\ ~(p IN sp)
                ==> hecke_local_residue O (gamma0_hecke_algebra N sp) k pl
                     theta
                     (hecke_local_projection O (gamma0_hecke_algebra N sp) k
                       pl theta (mlt1_ttl N sp p)) =
                    theta (heckerest N (hecke p 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sp:num->bool`; `p:num`] MLT1_TTL_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MLT1_TTL THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 3. The terms: the letters of a chain, the DATA, the frames, the   *)
(* statements. The index of the chain is the variable kk of the R = T        *)
(* theorems (mlrsqt_kk); the quotations write ix for it.                     *)
(* ========================================================================= *)

let mljr_slice (a:int) (b:int) (l:term list) = map (fun i -> el i l) (a--b);;

(* The parts of the statement of a rung theorem (ML_RUNG_SQ_TSIDE, or its    *)
(* twin for the strict family): the outer variables, the hypotheses, the     *)
(* three witnesses, the 56 clauses.                                          *)

let mljr_rung_parts (th:thm) =
  let outer,b = strip_forall(concl th) in
  let h,b2 = dest_imp b in
  let wit,cb = strip_exists b2 in
  let hyps = conjuncts h and clauses = conjuncts cb in
  if length outer <> 39 || length wit <> 3 || length clauses <> 56
  then failwith "mljr_rung_parts: the shape of the rung theorem"
  else (outer,hyps,wit,clauses);;

(* The letters of a chain: the levels NI, the set of primes, and the letters *)
(* of a level as functions of the index (the name s, the values of the type  *)
(* of the letter v of the rung theorem).                                     *)

let mljr_ni = `ni:num`;;
let mljr_NI = `NI:num->num`;;
let mljr_sp = `(Smin:num->bool) UNION {(qi:num->num) j | j | j < ni}`;;
let mljr_suc (t:term) = mk_comb(`SUC`,t);;
let mljr_fn (s:string) (v:term) = mk_var(s,mk_fun_ty `:num` (type_of v));;

(* The letters of ONE level (the unprimed letters of the rung theorem) at    *)
(* the index ix, as pairs (term, variable) for vsubst.                       *)

let mljr_lv_pairs (outer:term list) (ix:term) =
  let bv = mlrsqt_var outer in
  let at s nm = mk_comb(mljr_fn s (bv nm),ix),bv nm in
  [mk_comb(mljr_NI,ix),bv "N"; mljr_sp,bv "sp"; at "thI" "theta";
   at "tbI" "thetabar"; at "eTI" "eT"; at "BI" "bT"; at "nI" "n";
   at "esI" "es"; at "msI" "ms"; at "i0I" "i0"; at "pikI" "pik";
   at "eI" "e"; at "rT" "rT"; at "piTI" "piT"];;

(* The letters of the rung ix: the level N at the index SUC ix, the primed   *)
(* letters at the index ix, the three witnesses at ix.                       *)

let mljr_rung_pairs (outer:term list) (wit:term list) (ix:term) =
  let bv = mlrsqt_var outer in
  let at s nm = mk_comb(mljr_fn s (bv nm),ix) in
  let aw s i = mk_comb(mljr_fn s (el i wit),ix),el i wit in
  mljr_lv_pairs outer (mljr_suc ix) @
  [ix,bv "kk"; at "thI" "theta'",bv "theta'";
   at "tbI" "thetabar'",bv "thetabar'"; at "eTI" "eT'",bv "eT'";
   at "BI" "bT'",bv "bT'"; at "nI" "n'",bv "n'"; at "esI" "es'",bv "es'";
   at "msI" "ms'",bv "ms'"; at "i0I" "i0'",bv "i0'";
   at "pikI" "pik'",bv "pik'"; at "eI" "e'",bv "e'";
   at "rT" "rT'",bv "rT'"; at "piTI" "piT'",bv "piT'";
   aw "imI" 0; aw "jmI" 1; aw "dlI" 2];;

(* The blocks of the hypotheses of a rung theorem whose representations have *)
(* nrho clauses (8 in the flat family, 9 in the strict one): the head, the   *)
(* common antecedent of one level, the link, the level clauses, the corner   *)
(* realization, the clauses of the representation, the point, the            *)
(* compatibility of the two points, the frame. The common antecedent of one  *)
(* level has seventeen clauses.                                              *)

let mljr_blocks (hyps:term list) (nrho:int) =
  let n = length hyps and b = 75 + 2 * nrho in
  let s i j = mljr_slice i j hyps in
  if n < b + 8 then failwith "mljr_blocks: too few hypotheses" else
  (s 0 3,s 4 20,s 21 32,s 33 36,s 37 55,s 75 (74 + nrho),
   [el b hyps; el (b + 2) hyps; el (b + 5) hyps],el (b + 4) hyps,
   s (b + 7) (n - 1));;

(* LV ix: the data of the level of the index ix (the common antecedent, the  *)
(* corner realization, the clauses of the representation, the point). LK ix: *)
(* the link of the indices SUC ix and ix.                                    *)

let mljr_lv (outer:term list) (hyps:term list) (nrho:int) (ix:term) =
  let _,ant0,_,_,corner,rho,pt,_,_ = mljr_blocks hyps nrho in
  map (vsubst (mljr_lv_pairs outer ix)) (ant0 @ corner @ rho @ pt);;

let mljr_lk (outer:term list) (wit:term list) (hyps:term list) (nrho:int)
            (ix:term) =
  let _,_,link,_,_,_,_,compat,_ = mljr_blocks hyps nrho in
  map (vsubst (mljr_rung_pairs outer wit ix)) (link @ [compat]);;

(* The system of the minimal level at the set Smin: tbI ni on all            *)
(* generators, and the character thm of gamma0_hecke_algebra (NI ni) Smin.   *)

let mljr_xt (outer:term list) =
  let bv = mlrsqt_var outer in
  let tbv = bv "thetabar" and thv = bv "theta" in
  let tb = mk_comb(mljr_fn "tbI" tbv,mljr_ni)
  and thm = mk_var("thm",type_of thv) in
  map (vsubst [tb,tbv; thm,thv])
   [`!t. (thetabar:num+int->K) t IN ring_carrier (k:K ring)`;
    `!d. (thetabar:num+int->K) (INR d) = ring_1 (k:K ring)`;
    `ia_theta_frob (qb:A ring) (r:(A->A)->K^2^2) (k:K ring) Smin
       (thetabar:num+int->K)`;
    `ml_non_eisenstein (k:K ring) Smin (thetabar:num+int->K)`;
    `ring_homomorphism
      (gamma0_hecke_algebra ((NI:num->num) ni) Smin,(k:K ring))
      (theta:((complex->complex)->complex->complex)->K)`;
    `!l1. prime l1 /\ ~(l1 IN Smin)
          ==> (theta:((complex->complex)->complex->complex)->K)
              (heckerest ((NI:num->num) ni) (hecke l1 2)) =
              (thetabar:num+int->K) (INL l1)`];;

(* The DATA of a chain with the minimal level n0, and its variables.         *)

let mljr_chain_eq =
  mlrsqt_at_kk
   `!ix. ix < ni ==> (NI:num->num) ix = NI (SUC ix) * (qi:num->num) ix EXP 2`;;

let mljr_data (outer:term list) (wit:term list) (hyps:term list)
              (nrho:int) (n0:term) =
  let kk = mlrsqt_kk in
  [mk_eq(mk_comb(mljr_NI,mljr_ni),n0);
   mljr_chain_eq;
   mk_forall(kk,mk_imp(mlrsqt_at_kk `(ix:num) <= ni`,
     list_mk_conj(mljr_lv outer hyps nrho kk)));
   mk_forall(kk,mk_imp(mlrsqt_at_kk `(ix:num) < ni`,
     list_mk_conj(mljr_lk outer wit hyps nrho kk)))] @
  mljr_xt outer;;

let mljr_data_vars (outer:term list) =
  let bv = mlrsqt_var outer in
  let f s nm = mljr_fn s (bv nm) in
  [mljr_NI; f "tbI" "thetabar"; f "thI" "theta"; bv "l0"; f "eTI" "eT";
   f "BI" "bT"; f "nI" "n"; f "esI" "es"; f "msI" "ms"; f "i0I" "i0";
   f "pikI" "pik"; f "eI" "e"; f "rT" "rT"; f "piTI" "piT";
   mk_var("thm",type_of(bv "theta"))];;

(* The lambda terms for the Hecke rings, their structure and residue maps,   *)
(* the sets of Frobenius elements and the modules of the R = T theorems.     *)

let mljr_lams (outer:term list) =
  let lam tm = mk_abs(mlrsqt_kk,vsubst (mljr_lv_pairs outer mlrsqt_kk) tm) in
  ["ThI",lam mlrsqt_th_n; "hTI",lam mlrsqt_ht_n; "pTI",lam mlrsqt_pt_n;
   "FrI",lam mlrsqt_frobset; "MoI",lam mlrsqt_mo_n];;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the lifts on the curve (A1, A2, A3, A4, A6) with the    *)
(* minimal level N0, on Smin, on the chain and on the coefficient ring: the  *)
(* texts of the frames of the lifts for a curve good at p and for a curve    *)
(* multiplicative at p. They are read under the numeral priorities of those  *)
(* texts (every numeral in them has its type from its context).              *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let mljr_curve_good =
 `qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
  ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
  ec_semistable_model (A1,A2,A3,A4,A6) /\
  ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
  ec_good_prime_for (A1,A2,A3,A4,A6) p /\ squarefree N0 /\
  (!q. prime q /\ ~(q = p)
       ==> (q divides N0 <=>
            ~ec_galois_unramified_at (subfield_generated qb {},qb) I
               (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                ring_of_int qb A4,ring_of_int qb A6) p q)) /\
  ~(p divides N0)`;;

let mljr_curve_mult =
 `qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
  ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
  ec_semistable_model (A1,A2,A3,A4,A6) /\
  ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
  ~ec_good_prime_for (A1,A2,A3,A4,A6) p /\ squarefree N0 /\
  (!q. prime q /\ ~(q = p)
       ==> (q divides N0 <=>
            ~ec_galois_unramified_at (subfield_generated qb {},qb) I
               (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                ring_of_int qb A4,ring_of_int qb A6) p q)) /\
  ~(p divides N0)`;;

let mljr_rm = `ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N0`;;

let mljr_link =
 `?(P0:(A#A)option) (Q0:(A#A)option).
      ec_torsion_basis
       (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
        ring_of_int qb A4,ring_of_int qb A6) p (P0,Q0) /\
      !s. s IN group_carrier(galois_group(subfield_generated qb {},qb) I)
          ==> (r:(A->A)->K^2^2) s =
              ring_matrix_map (ring_of_int (k:K ring))
               (ec_galois_rep
                 (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                  ring_of_int qb A4,ring_of_int qb A6) p (P0,Q0) s)`;;

let mljr_smin =
 `!q. prime q /\ ~(q = p)
      ==> (q IN (Smin:num->bool) <=>
           ~ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
              (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
               ring_of_int qb A4,ring_of_int qb A6) p q)`;;

(* The predicate "the curve is unramified at q" of the two descriptions.     *)

let mljr_unr =
 `\q. ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
        (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
         ring_of_int qb A4,ring_of_int qb A6) (p:num) q`;;

let mljr_chain_clauses =
 [`!j. j < ni
       ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) ((qi:num->num) j) /\
           ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
             (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
              ring_of_int qb A4,ring_of_int qb A6) p (qi j)`;
  `!q. prime q /\ ~(q = p) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q /\
       ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
         (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
          ring_of_int qb A4,ring_of_int qb A6) p q
       ==> ?j. j < ni /\ q = (qi:num->num) j`];;

let mljr_ring =
 `DVR (l:L ring) /\ ring_char l = 0 /\
  (?z. z IN ring_carrier l /\ ring_pow l z p = ring_1 l /\
       ~(z = ring_1 l)) /\
  (?M0 (f0:complex->complex) (iota:complex->L).
       M0 divides N0 /\ gamma0_normalized_eigenform M0 2 f0 /\
       ring_monomorphism
        (subring_generated complex_ring
          {qcoefficient (&1) f0 n | n | n IN (:num)},l) iota /\
       (!q. prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
            ~(q divides N0) /\ ~(q = p)
            ==> (pl:L->K) (iota (qcoefficient (&1) f0 q)) =
                ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) q)))`;;

prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* The variables of the frame among those of the R = T theorems of the flat  *)
(* family.                                                                   *)

let mljr_frame_names =
  ["qb"; "k"; "r"; "Sp"; "Smin"; "p"; "Vq"; "M"; "G'"; "top'"; "res"; "l";
   "pl"; "delta'"; "d"; "ni"; "qi"];;

(* ------------------------------------------------------------------------- *)
(* THE STATEMENT of the rungs of a chain. rung_th = the rung theorem of the  *)
(* family, nrho the number of clauses of its representations, n0 the minimal *)
(* level; top_tm = the statement of the R = T theorem (a term), fnames the   *)
(* names of its variables that belong to the frame, fidx the numbers (from   *)
(* 1) of its antecedents that belong to the frame, irung the number of its   *)
(* rung; pre and post = the other hypotheses of the frame, before and after  *)
(* them; extra fvars frame = the variables of the frame that are not         *)
(* variables of top_tm. Result: the statement, and its parts (the binders,   *)
(* the frame, the DATA, the witnesses, the conclusion).                      *)
(* ------------------------------------------------------------------------- *)

let mljr_statement (rung_th:thm) (nrho:int) (n0:term) (top_tm:term)
      (fnames:string list) (fidx:int list) (irung:int)
      (pre:term list) (post:term list)
      (extra:term list -> term -> term list) =
  let outer,hyps,wit3,_ = mljr_rung_parts rung_th in
  let tyin = [mlrsqt_ty_th,`:T`; mlrsqt_ty_x,`:X`;
              mk_fun_ty mlrsqt_ty_x bool_ty,`:Y`] in
  let tvs,tbody = strip_forall(inst tyin top_tm) in
  let ants = conjuncts(lhand tbody) in
  if length ants < irung then failwith "mljr_statement: the antecedents" else
  let a i = el (i - 1) ants in
  let fvars = map (mlrsqt_var tvs) fnames in
  let hv = subtract tvs fvars in
  let frame = list_mk_conj(pre @ map a fidx @ post) in
  let bvs = fvars @ extra fvars frame @ mljr_data_vars outer in
  let data = mljr_data outer wit3 hyps nrho n0 in
  let hs = vsubst (map (fun (s,t) -> t,mlrsqt_var hv s) (mljr_lams outer)) in
  let wit = map (mlrsqt_var hv) ["imI"; "jmI"; "dlI"] in
  let target = list_mk_exists(wit,hs (a irung)) in
  let stm = list_mk_forall(bvs,
    mk_imp(list_mk_conj(frame :: data),target)) in
  if frees stm <> [] then
    failwith ("mljr_statement: free " ^ fst(dest_var(hd(frees stm))))
  else (stm,(bvs,frame,data,wit,target));;

(* ========================================================================= *)
(* Section 4. The derivation, by rules: every cited theorem is specialized   *)
(* at the letters of the chain by the names of its variables (mlrsqt_spec)   *)
(* and its antecedents are found, up to alpha, in a pool of theorems         *)
(* (mlrsqt_mp, mlrsqt_use).                                                  *)
(* ========================================================================= *)

(* th = |- !vs. a' ==> c and tm = !vs. a ==> c with every conjunct of a'     *)
(* among those of a: |- tm.                                                  *)

let mljr_weaken (th:thm) (tm:term) =
  let avs,b = strip_forall tm in
  let th1 = mlrsqt_mp (CONJUNCTS(ASSUME(lhand b))) (SPECL avs th) in
  let th2 = GENL avs (DISCH (lhand b) th1) in
  if aconv (concl th2) tm then th2 else failwith "mljr_weaken";;

(* The first consequent tm = !vs. a ==> c1 of a theorem |- !vs. a ==> c1 /\  *)
(* c2 of the pool.                                                           *)

let mljr_first_of (pool:thm list) (tm:term) =
  try tryfind (fun th ->
        let th1 = mlrsqt_first_consequent th in
        if aconv (concl th1) tm then th1 else failwith "no") pool
  with Failure _ -> failwith "mljr_first_of: not a first consequent";;

(* The clauses of a block |- !ix. c ix ==> b1 ix /\ .. /\ bn ix, each as     *)
(* |- !ix. c ix ==> bi ix.                                                   *)

let mljr_projections (th:thm) =
  let v,b = dest_forall(concl th) in
  map (fun t -> GEN v (DISCH (lhand b) t)) (CONJUNCTS(UNDISCH(SPEC v th)));;

(* The theorem of a pool with the conclusion tm, without a message.          *)

let mljr_find (pool:thm list) (tm:term) =
  find (fun th -> aconv (concl th) tm) pool;;

(* The minimal level N0 of the flat family from the frame (the facts of      *)
(* MLJR_MIN_LEVEL, with "p does not divide N0" in front). The pool holds the *)
(* conjuncts of the frame and the clause "the elements of Smin are primes".  *)

let mljr_min_flat (pool:thm list) =
  let th = mlrsqt_mp pool (BETA_RULE(ISPECL
    [`N0:num`; `p:num`; `Smin:num->bool`; mljr_unr] MLJR_MIN_LEVEL)) in
  mljr_find pool `~((p:num) divides N0)` :: CONJUNCTS th;;

(* The clause L3 at t = p of a level that p does not divide: tm = the        *)
(* clause, the pool holds "p does not divide the level".                     *)

let mljr_l3p_flat (pool:thm list) (tm:term) =
  let avs,b = strip_forall tm in
  let a,c = dest_imp b in
  let dv = el 1 (CONJUNCTS(ASSUME a)) in
  let nd = mljr_find pool (mk_neg(concl dv)) in
  GENL avs (DISCH a (CONTR c (MP (NOT_ELIM nd) dv)));;

(* The traces of the level at the Frobenius elements, and their residues:    *)
(* the families t1, t2 of MLJR_RESIDUAL_TRACES in the letters of one level.  *)

let mljr_t1_tpl =
 `\p. hecke_local_projection (l:L ring) (gamma0_hecke_algebra N sp)
        (k:K ring) pl (theta:((complex->complex)->complex->complex)->K)
        (mlt1_ttl N sp p)`
and mljr_t2_tpl =
 `\p. (theta:((complex->complex)->complex->complex)->K)
        (heckerest N (hecke p 2))`;;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION of the rungs of a chain. rung_th, nrho, n0 and the parts   *)
(* of the statement as in mljr_statement; l3_th = the theorem on the clause  *)
(* L3; minf pool = the four facts                                            *)
(* of MLJR_MIN_LEVEL on n0 (with whatever else the family knows of n0) from  *)
(* the conjuncts of the frame and of the DATA and the clause "the elements   *)
(* of Smin are primes"; l3pf pool tm = the clause L3 at t = p of a level     *)
(* (the term tm) from the facts of that level (the DATA of the level, the    *)
(* clauses of MLJR_LEVELS_FRAME at its index, L1, L2, the head and the       *)
(* frame). Result: the conclusion of the statement from its antecedent as a  *)
(* hypothesis (and what minf and l3pf assume: nothing in the flat family).   *)
(* ------------------------------------------------------------------------- *)

let mljr_rungs_derive (rung_th:thm) (nrho:int) (n0:term)
      (minf:thm list -> thm list) (l3pf:thm list -> term -> thm)
      (l3_th:thm) (bvs,frame,data,_,target) =
  let outer,_,wit3,_ = mljr_rung_parts rung_th in
  let bv = mlrsqt_var bvs in
  let kk = mlrsqt_kk and ni = mljr_ni in
  let ant = list_mk_conj(frame :: data) in
  let pool0 = CONJUNCTS(ASSUME ant) in
  let use = mlrsqt_use bvs in
  (* the DATA: the levels, the data of a level, the link and its clauses *)
  let chain_th = mlrsqt_from_pool pool0 (el 1 data)
  and lv_th = mlrsqt_from_pool pool0 (el 2 data)
  and lk_th = mlrsqt_from_pool pool0 (el 3 data) in
  let lkp = mljr_projections lk_th in
  (* the frame: Smin, the residual representation, the inserted primes *)
  let a24 = mljr_first_of pool0 `!q. q IN (Smin:num->bool) ==> prime q`
  and a25 = mljr_first_of pool0
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
              I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q`
  and a41 = mlrsqt_from_pool pool0
   `!j. j < ni
        ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\
            ~(qi j IN (Smin:num->bool))` in
  let pool1 = minf (a24 :: pool0) @ [a24; a25] @ lkp @ pool0 in
  (* the chain of the levels, the clauses L1 and L2, the set of primes *)
  let sub0 = ["n0",n0] in
  let frame_all = use pool1 sub0 MLJR_LEVELS_FRAME
  and once_all = use pool1 sub0 MLJR_LEVELS_ONCE
  and l1_all = use pool1 sub0 MLJR_LEVEL_L1
  and l2_all = use pool1 [] MLJR_LEVEL_L2 in
  let pool2 = CONJUNCTS(use pool1 [] MLJR_SP_HEAD) @ pool1 in
  (* the clause L3 at the types of the chain *)
  let l3g = INST_TYPE [`:A`,`:Q`; `:L`,`:R`] l3_th in
  (* THE FACTS OF THE LEVEL of the index ix, from le = |- ix <= ni *)
  let lvl (ix:term) (le:thm) =
    let at th = MP (SPEC ix th) le in
    let lv = CONJUNCTS(at lv_th) and fr = CONJUNCTS(at frame_all) in
    let once = at once_all in
    let pnd =
      try let pe = el 3 fr in
          [EQ_MP (SYM(AP_TERM `(~)` pe))
                 (mljr_find pool2 (mk_neg(rand(concl pe))))]
      with Failure _ -> [] in
    let pool3 = pnd @ lv @ fr @ [once; at l1_all; at l2_all] @ pool2 in
    let lvs = vsubst (mljr_lv_pairs outer ix) in
    let names = map (fun (t,v) -> fst(dest_var v),t)
                    (mljr_lv_pairs outer ix) @ ["O",bv "l"] in
    (* the hypotheses of the clause L3 at the letters of the level *)
    let l3i = mlrsqt_spec bvs (names @ ["rbar",bv "r"]) l3g in
    let hy = conjuncts(lhand(concl l3i)) in
    if length hy <> 45 then failwith "mljr_rungs_prove: the clause L3" else
    let l3p = l3pf pool3 (el 21 hy) in
    (* the traces of r at the Frobenius elements outside the set of primes *)
    let ring = CONJUNCTS(use lv names ML_T1_RING) in
    let ttl = use (el 7 ring :: lv) names MLJR_RESIDUE_TTL in
    let adic = find (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "galois_rep_adic"
      with Failure _ -> false) lv in
    let aargs = snd(strip_comb(concl adic)) in
    let rb3 = mljr_weaken
     (mlrsqt_use_beta bvs (el 0 ring :: ttl :: pool3)
       ["a",el 2 aargs; "j",el 3 aargs; "rs",lvs mlrsqt_pt_n;
        "r1",el 4 aargs; "rbar",bv "r"; "sx",mljr_sp;
        "t1",lvs mljr_t1_tpl; "t2",lvs mljr_t2_tpl] MLJR_RESIDUAL_TRACES)
     (el 43 hy) in
    (* r is ramified at the primes other than p that divide the level once *)
    let rb4 =
      let avs,b = strip_forall(el 44 hy) in
      let cj = CONJUNCTS(ASSUME(lhand b)) in
      let tin = mlrsqt_mp cj (SPECL avs once) in
      GENL avs (DISCH (lhand b) (mlrsqt_mp (tin :: cj) (SPECL avs a25))) in
    let l3 = mlrsqt_mp (l3p :: rb3 :: rb4 :: pool3) l3i in
    (pnd @ lv @ fr @ [at l1_all; at l2_all],l3) in
  (* THE RUNG of the index kk < ni *)
  let lt = ASSUME(mlrsqt_at_kk `(ix:num) < ni`) in
  let fS,l3S = lvl (mljr_suc kk) (EQ_MP (SYM(SPECL [kk; ni] LE_SUC_LT)) lt)
  and fB,l3B = lvl kk (MATCH_MP LT_IMP_LE lt) in
  let eq = MP (SPEC kk chain_th) lt in
  let pool =
    [lt] @ CONJUNCTS(MP (SPEC kk a41) lt) @ fS @ [l3S] @
    CONJUNCTS(MP (SPEC kk lk_th) lt) @ map (SUBS [eq]) (l3B :: fB) @ pool2 in
  let rth =
    SPECL (map (vsubst (mljr_rung_pairs outer wit3 kk)) outer) rung_th in
  let r1 = mlrsqt_mp pool rth in
  (* the upper level written NI kk again; for all kk; the witnesses *)
  let r2 = SUBS [SYM eq] r1 in
  let r3 = GEN kk (DISCH (concl lt) r2) in
  let ws,cb = strip_exists(concl r2) in
  let sk = ISPECL [list_mk_abs(kk :: ws,cb); ni] MLJR_SKOLEM3 in
  let beta = REDEPTH_CONV BETA_CONV in
  let r4 = MP sk (EQ_MP (SYM(beta(lhand(concl sk)))) (CONV_RULE beta r3)) in
  (* the clauses at the lambda terms are the beta expansions *)
  EQ_MP (SYM(beta target)) (CONV_RULE beta r4);;

(* THE THEOREM of the rungs of a chain of the flat family: the derivation,   *)
(* the antecedent discharged, the binders generalized; stm                   *)
(* and its parts as mljr_statement gives them.                               *)

let mljr_rungs_prove (rung_th:thm) (nrho:int) (n0:term)
      (minf:thm list -> thm list) (l3pf:thm list -> term -> thm)
      (l3_th:thm) (stm,((bvs,frame,data,_,_) as parts)) =
  let r5 = mljr_rungs_derive rung_th nrho n0 minf l3pf l3_th parts in
  let ant = list_mk_conj(frame :: data) in
  let th = GENL bvs (DISCH ant r5) in
  if aconv (concl th) stm then th
  else failwith "mljr_rungs_prove: the statement";;

(* ========================================================================= *)
(* Section 5. The two theorems.                                              *)
(* ========================================================================= *)

(* The flat chain: the frame of the lift for a curve good at p (the          *)
(* antecedents 1 to 42 of ML_RT_TOP_FLAT between the hypotheses on the curve *)
(* and those on Smin, the chain and the coefficient ring); the rung is the   *)
(* antecedent 62.                                                            *)

let mljr_flat_stm =
  mljr_statement ML_RUNG_SQ_TSIDE 8 `N0:num` ml_rt_top_flat_text
    mljr_frame_names (1--42) 62 [mljr_curve_good; mljr_rm]
    ([mljr_link; mljr_smin] @ mljr_chain_clauses @ [mljr_ring])
    (fun _ _ -> [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `N0:num`]);;

let CHAIN_RUNGS_FLAT =
  mljr_rungs_prove ML_RUNG_SQ_TSIDE 8 `N0:num` mljr_min_flat mljr_l3p_flat
    ML_T1_LEVEL_L3 mljr_flat_stm;;

(* The flat chain below the rung at p: the frame of the lift for a curve     *)
(* multiplicative at p (the antecedents 1 to 29, 31 to 36 and 38 to 43 of    *)
(* ML_RT_TOP_ORD); the rung is the antecedent 63. The variables of the curve *)
(* and of its level stand after those of the R = T theorem, in the order of  *)
(* their first occurrence in the frame.                                      *)

let mljr_ord_stm =
  mljr_statement ML_RUNG_SQ_TSIDE 8 `N0:num` ml_rt_top_ord_text
    mljr_frame_names ((1--29) @ (31--36) @ (38--43)) 63
    [mljr_curve_mult; mljr_rm]
    ([mljr_link; mljr_smin] @ mljr_chain_clauses @ [mljr_ring])
    (fun fvars frame -> subtract (frees frame) fvars);;

let CHAIN_RUNGS_ORD =
  mljr_rungs_prove ML_RUNG_SQ_TSIDE 8 `N0:num` mljr_min_flat mljr_l3p_flat
    ML_T1_LEVEL_L3 mljr_ord_stm;;

the_interface := ml_rt_chain_rungs_saved_interface;;
type_invention_error := ml_rt_chain_rungs_saved_tie;;
