(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE DATA OF A CHAIN OF LEVELS   *)
(* WITH TWO KINDS OF RUNGS.                                                  *)
(*                                                                           *)
(* The composed chain. A minimal level N0, prime to p and squarefree; primes *)
(* qi 0, .., qi (ni - 1) that are inserted with their squares (the insert    *)
(* rungs of FLT/ml_rt_chain_rungs.ml); above them primes tl 0, ..,           *)
(* tl (nl - 1) that are inserted once (the rungs of line type of             *)
(* FLT/ml_aut_rungln_tside.ml), each with a scalar zl j of the residue       *)
(* field: the value of the system at U_(tl j). The levels of the line chain  *)
(* are NL nl = the top level of the insert chain and NL jx = NL (SUC jx) *   *)
(* tl jx. ONE set of primes serves all Hecke algebras: Smin, the tl j and    *)
(* the qi j.                                                                 *)
(*                                                                           *)
(* THE COMBINED CHAIN. The theorems of the chain of inserted primes          *)
(* (FLT/ml_rt_chain_data.ml and the files above it) are used as they         *)
(* stand at the chain of nl + ni primes "the tl j, then the qi j": its       *)
(* levels of index nl + kk are the levels of the insert chain, its set of    *)
(* primes is the one set above, and its frame holds because every bad prime  *)
(* with unramified p-torsion is a tl j or a qi j. The levels of index below  *)
(* nl of that chain are not used.                                            *)
(*                                                                           *)
(* THE DATA OF THE LINE CHAIN, at every index jx <= nl: the system tbL jx    *)
(* (zl j at INL (tl j) for jx <= j < nl, 1 at the diamonds when jx < nl,     *)
(* the system of the top of the insert chain elsewhere), a character thL jx  *)
(* of the Hecke algebra of the level NL jx, a corner realization of the      *)
(* localized cohomology, a representation rHL jx over the local Hecke        *)
(* algebra with the clauses of ML_T1_RHO, and THE IMAGE RING: a ring ThL jx  *)
(* (the quotient of the local Hecke algebra by the annihilator of the        *)
(* localized module) with its coset map sTL jx, its action eTL jx on the     *)
(* module and its residue map pTL jx. At the index nl the character, the     *)
(* action and the representation are those of the top of the insert chain.   *)
(*                                                                           *)
(* MAIN STATEMENTS. MLC2_LINE_DATA: the data of the line chain above ANY     *)
(* level N with a corner realization, a representation and an eigenform      *)
(* whose system is that of the level, for primes tl j of the set sp that do  *)
(* not divide N, at which the residual representation r has a line with the  *)
(* scalar zl j, zl j ^ 2 <> tl j. The rule mlc2_chain2_data: from a theorem  *)
(* on the chain of inserted primes under the frame of a lift (for a curve    *)
(* good at p; multiplicative at p with flat p-torsion), under the frame with *)
(* the two chains the data of the combined chain and of the line chain       *)
(* exist.                                                                    *)
(*                                                                           *)
(* How the proofs go. The localized module of the level N * t is not zero    *)
(* for the system with the scalar z0 at t (MLC2_MODLEVEL_STEP): the Hecke    *)
(* operator at t is an element tq of the local Hecke algebra of N (the trace *)
(* of a Frobenius element, ML_T1_HECKE_AT_Q), z0 is a simple root of X^2 -   *)
(* tq X + t in the residue field (MLRLNT_RESIDUAL_ROOT), so there is a root  *)
(* a over z0 on the module (MLRLNT_HECKE_ROOT), and then the theorem on the  *)
(* modular level of a line rung (MLRLN_MODULAR_LEVEL_LN) applies. Downwards  *)
(* from the index nl every level is modular; at every level the corner       *)
(* realization (ML_T1_CORNER), the representation (MLJD_RHO_PRIME_TO_LAM),   *)
(* the image ring (MLC2_IMAGE_RING_EXISTS) and its residue map (MLC2_IMAGE_  *)
(* RESIDUE) exist, and choice makes them functions of the index.             *)
(*                                                                           *)
(* The statements are computed from the statements of the theorems they are  *)
(* made of. No constant is defined. The file pins the numeral priorities     *)
(* after its needs lines and restores the interface of the parser and the    *)
(* flag type_invention_error at its end.                                     *)
(* ========================================================================= *)

let ml_rt_chain2_data_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* CHAIN_DATA_FLAT, CHAIN_DATA_ORD, MLJD_RHO_PRIME_TO_LAM, MLJD_DOWN_INDUCT, *)
(* MLJD_SKOLEM_TAC, the terms of the frames.                                 *)
needs "FLT/ml_rt_chain_data.ml";;
type_invention_error := false;;
(* MLJR_LEVELS_FRAME, MLJR_RESIDUAL_TRACES, MLJR_RESIDUE_TTL, MLJR_SIDE_     *)
(* DELETE.                                                                   *)
needs "FLT/ml_rt_chain_rungs.ml";;
type_invention_error := false;;
(* mljf_setify; in its closure the files of the chain of inserted primes     *)
(* (the DATA, the rungs, the tie, the tools of the minimal level).           *)
needs "FLT/ml_rt_chain_flat_top.ml";;
type_invention_error := false;;
(* MLRLN_MODULAR_LEVEL_LN; in its closure the blocks of the rung of line     *)
(* type mlrlnt_parts, mlrlnt_step_build, MLRLNT_RESIDUAL_ROOT, MLRLNT_HECKE_ *)
(* ROOT, MLRLNT_ROOTS_OF_UNITY, MLRLNT_PRIME_DIVIDES_MUL (FLT/               *)
(* ml_aut_rungln_tside.ml), ML_T1_HECKE_AT_Q (FLT/                           *)
(* ml_aut_rungrank_q.ml), MLRCOMB_GENS_CASES (FLT/ml_aut_raisecomb.ml).      *)
needs "FLT/ml_aut_rungln_level.ml";;
type_invention_error := false;;
(* For the order of loading only (the text cites no name of this file): the  *)
(* files of its closure are read here.                                       *)
needs "FLT/ml_rt_line_bound.ml";;
needs "FLT/ml_rt_numcrit_le.ml";;
type_invention_error := false;;
(* ml_rt_top2_flat_text: the statement of ML_RT_TOP2_FLAT, the R = T theorem *)
(* on universal deformation rings for two chains (the antecedents of the     *)
(* frame as terms).                                                          *)
needs "FLT/ml_rt_chain2_texts.ml";;

let ml_rt_chain2_data_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two chains tl 0, .., tl (nl - 1) and qi 0, .., qi (ni - 1) as ONE chain   *)
(* of nl + ni terms: a property of the terms; distinct terms; a term of one  *)
(* of the chains is a term of the combined chain; a quantifier over the      *)
(* indices from nl + a to nl + b of the combined chain.                      *)
(* ------------------------------------------------------------------------- *)

let MLC2_COMBINED_PROP = prove
 (`!(P:num->bool) nl ni (tl:num->num) (qi:num->num).
        (!j. j < nl ==> P (tl j)) /\ (!j. j < ni ==> P (qi j))
        ==> !j. j < nl + ni
                ==> P ((\j. if j < nl then tl j else qi (j - nl)) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  BETA_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `j:num`) THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLC2_COMBINED_DISTINCT = prove
 (`!nl ni (tl:num->num) (qi:num->num).
        (!i j. i < j /\ j < nl ==> ~(tl i = tl j)) /\
        (!i j. i < j /\ j < ni ==> ~(qi i = qi j)) /\
        (!j i. j < nl /\ i < ni ==> ~(tl j = qi i))
        ==> !i j. i < j /\ j < nl + ni
                  ==> ~((\j. if j < nl then tl j else qi (j - nl)) i =
                        (\j. if j < nl then tl j else qi (j - nl)) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `j < nl` THENL
   [SUBGOAL_THEN `i < nl` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`i:num`; `j:num`] o
      check (fun th -> free_in `tl:num->num` (concl th) &&
                       not(free_in `qi:num->num` (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`i:num`; `j - nl:num`]) THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`i - nl:num`; `j - nl:num`] o
      check (fun th -> not(free_in `tl:num->num` (concl th)))) THEN
    ASM_ARITH_TAC]);;

let MLC2_COMBINED_EXHAUSTIVE = prove
 (`!nl ni (tl:num->num) (qi:num->num) q.
        (?j. j < ni /\ q = qi j) \/ (?j. j < nl /\ q = tl j)
        ==> ?j. j < nl + ni /\
                q = (\j. if j < nl then tl j else qi (j - nl)) j`,
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
   [EXISTS_TAC `nl + j:num` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL; ADD_SUB2; ARITH_RULE `~(nl + j < nl)`];
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let MLC2_SHIFT_NE = prove
 (`!(q:num) nl a b (tl:num->num) (qi:num->num).
        (!j. nl + a <= j /\ j < nl + b
             ==> ~(q = (if j < nl then tl j else qi (j - nl)))) <=>
        (!j. a <= j /\ j < b ==> ~(q = qi j))`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `nl + j:num`) THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL; LT_ADD_LCANCEL; ADD_SUB2;
                    ARITH_RULE `~(nl + j < nl)`];
    SUBGOAL_THEN `~(j < nl) /\ a <= j - nl /\ j - nl < b` STRIP_ASSUME_TAC
    THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The terms of both chains are in the set of primes of the combined chain;  *)
(* a prime of a level whose primes are in Smin or are terms of index at      *)
(* least nl of the combined chain is no other prime.                         *)

let MLC2_COMBINED_IN = prove
 (`!nl ni (tl:num->num) (qi:num->num) (Smin:num->bool).
        (!j. j < nl
             ==> tl j IN Smin UNION
                 {(\j. if j < nl then tl j else qi (j - nl)) j | j |
                  j < nl + ni}) /\
        (!j. j < ni
             ==> qi j IN Smin UNION
                 {(\j. if j < nl then tl j else qi (j - nl)) j | j |
                  j < nl + ni})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISJ2_TAC THENL
   [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `j < nl` THEN ARITH_TAC;
    EXISTS_TAC `nl + j:num` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL; ADD_SUB2;
                    ARITH_RULE `~(nl + j < nl)`]]);;

let MLC2_COMBINED_FRESH = prove
 (`!(NI:num->num) nl ni (tl:num->num) (qi:num->num) (Smin:num->bool) q.
        (!q. prime q /\ q divides NI nl
             ==> q IN Smin \/
                 (?j. nl <= j /\ j < nl + ni /\
                      q = (\j. if j < nl then tl j else qi (j - nl)) j)) /\
        prime q /\ ~(q IN Smin) /\ (!i. i < ni ==> ~(q = qi i))
        ==> ~(q divides NI nl)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["pr"; "pq"; "ns"; "nq"] (CONJUNCTS th))) THEN
  DISCH_TAC THEN USE_THEN "pr" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC MP_TAC) THENL
   [USE_THEN "ns" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `~(j < nl)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `nl <= j` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "nq" (MP_TAC o SPEC `j - nl:num`) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`j < nl + ni`; `nl <= j`] THEN ARITH_TAC;
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* Divisors of N q for a prime q that does not divide N: squares and cubes.  *)
(* ------------------------------------------------------------------------- *)

let MLC2_SQUARE_DIVIDES_MUL = prove
 (`!N q t. prime q /\ ~(q divides N) /\ t * t divides N * q
           ==> t * t divides N`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(q:num) divides t` THENL
   [SUBGOAL_THEN `(q:num) divides N` (fun th -> ASM_MESON_TAC[th]) THEN
    MP_TAC(SPECL [`q:num`; `N:num`; `q:num`] DIVIDES_RMUL2_EQ) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `t * t:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q:num` THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COPRIME_LMUL] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ]]]);;

let MLC2_CUBE_DIVIDES_MUL = prove
 (`!N q r. prime q /\ prime r /\ ~(q divides N) /\ r EXP 3 divides N * q
           ==> r EXP 3 divides N`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `r:num = q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(q:num) divides N` (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `q EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_2] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`q EXP 2`; `N:num`; `q:num`] DIVIDES_RMUL2_EQ) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_TAC `q EXP 3 divides N * q` THEN
    REWRITE_TAC[ARITH_RULE `3 = SUC 2`; EXP] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN REWRITE_TAC[];
    MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q:num` THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`r:num`; `q:num`] DISTINCT_PRIME_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[COPRIME_LEXP]]]);;

(* ------------------------------------------------------------------------- *)
(* A chain of levels with primes inserted once: NL nl = n0 and NL jx =       *)
(* NL (SUC jx) * tl jx for jx < nl. Existence.                               *)
(* ------------------------------------------------------------------------- *)

let MLC2_LINE_LEVELS_EXIST = prove
 (`!n0 (tl:num->num) nl.
        ?NL. NL nl = n0 /\ !jx. jx < nl ==> NL jx = NL (SUC jx) * tl jx`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`n0:num`; `\(x:num) (i:num). x * (tl:num->num) (nl - SUC i)`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\jx. (g:num->num) (nl - jx)` THEN BETA_TAC THEN
  ASM_REWRITE_TAC[SUB_REFL] THEN X_GEN_TAC `jx:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nl - jx = SUC(nl - SUC jx) /\ nl - SUC(nl - SUC jx) = jx`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `jx < nl` THEN ARITH_TAC; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the chain: the tl j are distinct primes that do not     *)
(* divide n0. Then NL jx is not 0, n0 divides it, its primes are those of n0 *)
(* and the tl j with jx <= j, these divide it and the tl j with j < jx do    *)
(* not, and its square and cube divisors are those of n0.                    *)
(* ------------------------------------------------------------------------- *)

let MLC2_LINE_LEVELS = prove
 (`!(NL:num->num) (tl:num->num) nl n0.
        NL nl = n0 /\
        (!jx. jx < nl ==> NL jx = NL (SUC jx) * tl jx) /\
        (!j. j < nl ==> prime (tl j) /\ ~(tl j divides n0)) /\
        (!i j. i < j /\ j < nl ==> ~(tl i = tl j)) /\
        ~(n0 = 0)
        ==> !jx. jx <= nl
                 ==> ~(NL jx = 0) /\
                     n0 divides NL jx /\
                     (!q. prime q /\ q divides NL jx
                          ==> q divides n0 \/
                              (?j. jx <= j /\ j < nl /\ q = tl j)) /\
                     (!j. jx <= j /\ j < nl ==> tl j divides NL jx) /\
                     (!j. j < jx ==> ~(tl j divides NL jx)) /\
                     (!t. t * t divides NL jx ==> t * t divides n0) /\
                     (!q. prime q /\ q EXP 3 divides NL jx
                          ==> q EXP 3 divides n0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["top"; "chain"; "tls"; "dist"; "nz"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC(MESON[LE_EXISTS]
   `(!d jx. jx + d = nl ==> P jx) ==> (!jx. jx <= nl ==> P jx)`) THEN
  INDUCT_TAC THEN X_GEN_TAC `jx:num` THEN REWRITE_TAC[ADD_CLAUSES] THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[NOT_LE; DIVIDES_REFL];
    DISCH_TAC] THEN
  SUBGOAL_THEN `jx < nl /\ SUC jx + d = nl` STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC jx`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["i1"; "i2"; "i3"; "i4"; "i5"; "i6"; "i7"] (CONJUNCTS th))) THEN
  USE_THEN "chain" (MP_TAC o SPEC `jx:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "tls" (MP_TAC o SPEC `jx:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `~((tl:num->num) jx divides NL (SUC jx))` ASSUME_TAC THENL
   [USE_THEN "i5" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    MATCH_MP_TAC DIVIDES_RMUL THEN USE_THEN "i2" ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(NL:num->num) (SUC jx)`; `(tl:num->num) jx`; `q:num`]
      MLRLNT_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [USE_THEN "i3" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THENL
       [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `SUC jx <= j` THEN ARITH_TAC];
      DISJ2_TAC THEN EXISTS_TAC `jx:num` THEN ASM_REWRITE_TAC[LE_REFL]];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_CASES_TAC `j:num = jx` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      MATCH_MP_TAC DIVIDES_RMUL THEN USE_THEN "i4" MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`~(j:num = jx)`; `jx <= j`; `j < nl`] THEN
      ARITH_TAC];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "tls" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j < jx`; `jx < nl`] THEN ARITH_TAC;
      STRIP_TAC] THEN
    MP_TAC(SPECL [`(NL:num->num) (SUC jx)`; `(tl:num->num) jx`;
                  `(tl:num->num) j`] MLRLNT_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [USE_THEN "i5" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [UNDISCH_TAC `j < jx` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "dist" (MP_TAC o SPECL [`j:num`; `jx:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN USE_THEN "i6" MATCH_MP_TAC THEN
    MATCH_MP_TAC MLC2_SQUARE_DIVIDES_MUL THEN
    EXISTS_TAC `(tl:num->num) jx` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "i7" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLC2_CUBE_DIVIDES_MUL THEN
    EXISTS_TAC `(tl:num->num) jx` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE IMAGE RING of a ring a that acts on a group G: the quotient b of a by *)
(* the annihilator of G, with the coset map f and the induced action s' of b *)
(* on G. The kernel of f is the annihilator, and s' (f x) y = s x y.         *)
(* ------------------------------------------------------------------------- *)

let MLC2_IMAGE_RING_EXISTS = prove
 (`!(a:T ring) (G:X group) (s:T->X->X).
        module a (G,s)
        ==> ?(b:(T->bool)ring) f s'.
              ring_epimorphism (a,b) f /\
              (!x. x IN ring_carrier a
                   ==> (f x = ring_0 b <=>
                        !y. y IN group_carrier G ==> s x y = group_id G)) /\
              (!x y. x IN ring_carrier a /\ y IN group_carrier G
                     ==> s' (f x) y = s x y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `J = {x:T | x IN ring_carrier a /\
               !y:X. y IN group_carrier G
                     ==> (s:T->X->X) x y = group_id G}` THEN
  SUBGOAL_THEN `ring_ideal (a:T ring) J` ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal] THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th ->
      if not(is_comb(concl th)) || not(is_const(rator(rator(concl th))))
      then failwith "" else
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL;
                   MATCH_MP MODULE_0_SMUL th; MATCH_MP MODULE_NEG_SMUL th;
                   MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                   MATCH_MP MODULE_SMUL_ID th; GROUP_INV_ID; GROUP_MUL_LID;
                   GROUP_ID]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`quotient_ring (a:T ring) J`; `ring_coset (a:T ring) J`;
    `\(c:T->bool) (y:X).
        (s:T->X->X) (@z. z IN ring_carrier a /\ ring_coset a J z = c) y`] THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; QUOTIENT_RING_0;
               RING_COSET_EQ_IDEAL] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:T`; `y:X`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `x' = @z:T. z IN ring_carrier a /\ ring_coset a J z = ring_coset a J x` THEN
  SUBGOAL_THEN
   `(x':T) IN ring_carrier a /\ ring_coset a J x' = ring_coset a J x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:T` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:T ring`; `J:T->bool`; `x':T`; `x:T`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:X` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_SMUL th;
                 GROUP_DIV_EQ_ID]));;

(* ------------------------------------------------------------------------- *)
(* The residue map of a local ring a factors through an epimorphism f of a   *)
(* whose kernel annihilates a group G that is not trivial: an element of     *)
(* the kernel is no unit.                                                    *)
(* ------------------------------------------------------------------------- *)

let MLC2_IMAGE_RESIDUE = prove
 (`!(a:T ring) (b:Z ring) (k:K ring) (f:T->Z) (pa:T->K) (G:X group)
    (s:T->X->X).
        residue_map (a,k) pa /\ ring_epimorphism (a,b) f /\
        module a (G,s) /\ ~(group_carrier G = {group_id G}) /\
        (!x. x IN ring_carrier a
             ==> (f x = ring_0 b <=>
                  !y. y IN group_carrier G ==> s x y = group_id G))
        ==> ?pb. !x. x IN ring_carrier a ==> pb (f x) = pa x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["res"; "epi"; "mod"; "nt"; "ker"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `k:K ring`; `f:T->Z`; `pa:T->K`]
    RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  USE_THEN "res" (STRIP_ASSUME_TAC o REWRITE_RULE[ring_epimorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN X_GEN_TAC `x:T` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`; `x:T`]
    RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':T` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "nt" MP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `y:X` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "ker" (fun th -> MP_TAC(MP (SPEC `x:T` th)
      (ASSUME `(x:T) IN ring_carrier a`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(s:T->X->X) x' y`) THEN
    USE_THEN "mod" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
                   GSYM(MATCH_MP MODULE_MUL_SMUL th);
                   MATCH_MP MODULE_1_SMUL th]);
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of a residual representation at a Frobenius element. Let  *)
(* rT be a representation over a local Noetherian ring a with residue map pa *)
(* onto k, with determinant the cyclotomic character at p, that reduces to   *)
(* r. At a place over a prime t <> p there is a Frobenius element f with     *)
(* det (r f) = t in k (GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS). So if           *)
(* det (r f) <> z0^2 for the Frobenius elements f at that place, then        *)
(* z0^2 <> t.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLC2_RESIDUAL_DET_FROBENIUS = prove
 (`!(qb:A ring) (k:K ring) (a:T ring) (pa:T->K) (rT:(A->A)->T^2^2)
    (r:(A->A)->K^2^2) p t v m.
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        (!n. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP n) /\
        prime p /\ prime t /\ ~(t = p) /\
        valuation_lies_over qb (v,m) t /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) rT /\
        (!g. g IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rT g) = r g) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rT p
        ==> ?f. f IN group_carrier
                      (decomposition_group (subfield_generated qb {},qb) I
                        (m INTER ring_carrier (ring_of_integers qb))) /\
                (!x. x IN ring_carrier (ring_of_integers qb)
                     ==> ring_sub qb (f x) (ring_pow qb x t) IN m) /\
                ring_matrix_det k (r f) = ring_of_num k t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:A->A` (LABEL_TAC "fr")) THEN
  EXISTS_TAC `f0:A->A` THEN
  SUBGOAL_THEN
   `(f0:A->A) IN group_carrier
      (galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [USE_THEN "fr" MP_TAC THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (a,k) (pa:T->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (a,k) (pa:T->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a ((rT:(A->A)->T^2^2) f0)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLRLNT_REP_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det a ((rT:(A->A)->T^2^2) f0) = ring_of_num a t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS THEN
    MAP_EVERY EXISTS_TAC
     [`qb:A ring`; `ring_kernel (a,k) (pa:T->K)`; `p:num`; `v:A->bool`;
      `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING; RESIDUE_MAP_MAXIMAL_IDEAL;
                  maximal_ideal];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`; `t:num`;
                 `f0:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(fun th ->
    SUBST1_TAC(SYM(MATCH_MP th (ASSUME
     `(f0:A->A) IN group_carrier
        (galois_group (subfield_generated qb {},qb) I)`)))) THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`;
                 `(rT:(A->A)->T^2^2) f0`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

let MLC2_LINE_NOT_SQUARE = prove
 (`!(qb:A ring) (k:K ring) (a:T ring) (pa:T->K) (rT:(A->A)->T^2^2)
    (r:(A->A)->K^2^2) p t v m z0.
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        (!n. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP n) /\
        prime p /\ prime t /\ ~(t = p) /\
        valuation_lies_over qb (v,m) t /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) rT /\
        (!g. g IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rT g) = r g) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rT p
        ==> z0 IN ring_carrier k /\
            (!f. f IN group_carrier
                       (decomposition_group (subfield_generated qb {},qb) I
                         (m INTER ring_carrier (ring_of_integers qb))) /\
                 (!x. x IN ring_carrier (ring_of_integers qb)
                      ==> ring_sub qb (f x) (ring_pow qb x t) IN m)
                 ==> ~(ring_matrix_det k (r f) = ring_mul k z0 z0))
            ==> ~(ring_pow k z0 2 = ring_of_num k t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MLC2_RESIDUAL_DET_FROBENIUS) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `f:A->A`)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* Section 2. The terms of the line chain. The blocks of hypotheses of the   *)
(* rung of line type (mlrlnt_parts of FLT/ml_aut_rungln_tside.ml: the        *)
(* 47 antecedents of a level, the link of two levels, the clauses of the     *)
(* representation) are taken at the type of the cosets for the image rings,  *)
(* and their letters become functions of the index jx <= nl.                 *)
(* ========================================================================= *)

let mlc2_tyz = mk_fun_ty mlrsqt_ty_th bool_ty;;

let mlc2_outer,mlc2_blocks =
  let (ou,bl,_,_,_,_,_) = mlrlnt_parts in
  let zin = inst [mlc2_tyz,`:Z`] in
  map zin ou,map (map zin) bl;;

let mlc2_ov = mlrsqt_var mlc2_outer;;

let mlc2_setting = el 0 mlc2_blocks
and mlc2_lev = el 1 mlc2_blocks
and mlc2_link = el 3 mlc2_blocks
and mlc2_tie = el 0 (el 4 mlc2_blocks)
and mlc2_rho = el 5 mlc2_blocks
and mlc2_red = el 0 (el 7 mlc2_blocks)
and mlc2_compat = el 2 (el 7 mlc2_blocks)
and mlc2_frame = el 8 mlc2_blocks
and mlc2_lineh = el 9 mlc2_blocks;;

if not(length mlc2_setting = 4 && length mlc2_lev = 47 &&
       length mlc2_link = 10 && length mlc2_rho = 8 &&
       length mlc2_frame = 7 && length mlc2_lineh = 3)
then failwith "mlc2: the blocks of the rung of line type" else ();;

(* The 47 antecedents of a level: 0, 1 finiteness; 2 to 18 the common        *)
(* antecedent; 19 to 22 the clauses on the level (squares, diamonds, the     *)
(* primes that divide it once, the primes of line type); 23 to 41 the corner *)
(* realization; 42 to 44 the image ring; 45, 46 its point.                   *)

let mlc2_slice (a:int) (b:int) (l:term list) = map (fun i -> el i l) (a--b);;
let mlc2_ant0 = mlc2_slice 2 18 mlc2_lev
and mlc2_levcl = mlc2_slice 19 22 mlc2_lev
and mlc2_corner = mlc2_slice 23 41 mlc2_lev
and mlc2_img = mlc2_slice 42 44 mlc2_lev
and mlc2_pti = mlc2_slice 45 46 mlc2_lev;;

(* The letters of the line chain: the name of the function of the index and  *)
(* the letter of one level that it replaces. LT, the primes of line type of  *)
(* the level of index ix, is the set of the tl j with ix <= j < nl.          *)

let mlc2_letters =
  ["NL","N"; "thL","theta"; "tbL","thetabar"; "eHL","eT"; "BL","bT";
   "cnL","n"; "esL","es"; "msL","ms"; "i0L","i0"; "pikL","pik"; "eeL","e";
   "rHL","rT"; "ThL","Ti"; "sTL","sT"; "eTL","eI"; "pTL","pTi";
   "piTL","piTi"];;

let mlc2_fn (s:string) =
  mk_var(s,mk_fun_ty `:num` (type_of(mlc2_ov (assoc s mlc2_letters))));;

let mlc2_lt_at (ix:term) =
  vsubst [ix,`ix:num`] `{(tl:num->num) j | j | ix <= j /\ j < nl}`;;

let mlc2_lv_pairs (ix:term) =
  map (fun (s,nm) -> mk_comb(mlc2_fn s,ix),mlc2_ov nm) mlc2_letters @
  [mlc2_lt_at ix,mlc2_ov "LT"];;

let mlc2_at (ix:term) = vsubst (mlc2_lv_pairs ix);;

(* The letters of the rung ix: the unprimed letters at SUC ix, the primed    *)
(* ones at ix.                                                               *)

let mlc2_suc (ix:term) = mk_comb(`SUC`,ix);;

let mlc2_rung_pairs (ix:term) =
  mlc2_lv_pairs (mlc2_suc ix) @
  map (fun (s,nm) -> mk_comb(mlc2_fn s,ix),mlc2_ov (nm ^ "'"))
      (filter (fun (s,_) -> not(s = "NL")) mlc2_letters) @
  [mlc2_lt_at ix,mlc2_ov "LT'"; ix,mlc2_ov "jx"];;

let mlc2_rung_at (ix:term) = vsubst (mlc2_rung_pairs ix);;

(* The clauses of a level in the DATA (48: the common antecedent, the corner *)
(* realization, the image ring, its residue map, the representation) and of  *)
(* a link (10).                                                              *)

let mlc2_lvl_clauses =
  mlc2_ant0 @ mlc2_corner @ mlc2_img @ [mlc2_tie] @ mlc2_rho;;
let mlc2_lvl (ix:term) = map (mlc2_at ix) mlc2_lvl_clauses;;
let mlc2_lkl (ix:term) = map (mlc2_rung_at ix) mlc2_link;;

(* The variables of the DATA of the line chain, and the DATA above a level   *)
(* N with its letters (theta, thetabar, eT, rT): the levels; the system (zl  *)
(* j at the line primes of the level, the system of N at the primes of N     *)
(* and outside sp); at the index nl the system, the character, the action    *)
(* and the representation of N; the clauses of every level and every link.   *)

let mlc2_data_vars =
  map mlc2_fn
   ["NL"; "tbL"; "thL"; "eHL"; "BL"; "cnL"; "esL"; "msL"; "i0L"; "pikL";
    "eeL"; "rHL"; "ThL"; "sTL"; "eTL"; "pTL"];;

let mlc2_jx = `jx:num`;;

let mlc2_line_data =
  let v = mlc2_ov and f = mlc2_fn in
  let sub = vsubst
   [f "NL",`NL:num->num`; f "tbL",`tbL:num->num+int->K`;
    v "N",`N:num`; v "thetabar",`thetabar:num+int->K`;
    v "sp",`sp:num->bool`] in
  map sub
   [`(NL:num->num) nl = N`;
    `!jx. jx < nl ==> (NL:num->num) jx = NL (SUC jx) * (tl:num->num) jx`;
    `!jx j. jx <= j /\ j < nl
            ==> (tbL:num->num+int->K) jx (INL ((tl:num->num) j)) =
                (zl:num->K) j`;
    `!jx l1. l1 divides N
             ==> (tbL:num->num+int->K) jx (INL l1) =
                 (thetabar:num+int->K) (INL l1)`;
    `!jx l1. ~(l1 IN (sp:num->bool))
             ==> (tbL:num->num+int->K) jx (INL l1) =
                 (thetabar:num+int->K) (INL l1)`;
    `(tbL:num->num+int->K) nl = thetabar`] @
  [mk_eq(mk_comb(f "thL",`nl:num`),v "theta");
   mk_eq(mk_comb(f "eHL",`nl:num`),v "eT");
   mk_eq(mk_comb(f "rHL",`nl:num`),v "rT");
   mk_forall(mlc2_jx,mk_imp(`jx <= nl`,list_mk_conj(mlc2_lvl mlc2_jx)));
   mk_forall(mlc2_jx,mk_imp(`jx < nl`,list_mk_conj(mlc2_lkl mlc2_jx)))];;

(* The context of the line chain above the level N: the setting; the         *)
(* residual representation r with its traces outside sp; a place over every  *)
(* prime; the line primes tl j (primes of sp other than p that do not divide *)
(* N, distinct) with the scalars zl j (in k, the scalar of a line of r at    *)
(* tl j, zl j ^ 2 <> tl j); p does not divide N; the common antecedent, a    *)
(* corner realization and a representation of the level N; an eigenform f0   *)
(* of a level dividing N with a homomorphism e0 of its coefficients whose    *)
(* residues are the system of N outside sp.                                  *)

let mlc2_ctx =
  let v = mlc2_ov in
  let sub = vsubst
   [v "N",`N:num`; v "thetabar",`thetabar:num+int->K`; v "sp",`sp:num->bool`]
  in
  mlc2_setting @
  [`ring_char (k:K ring) = p`;
   `residual_galois_rep (subfield_generated (qb:A ring) {},qb) I (k:K ring)
      (r:(A->A)->K^2^2)`;
   `galois_rep_absolutely_irreducible (subfield_generated (qb:A ring) {},qb)
      I (k:K ring) (r:(A->A)->K^2^2)`;
   `galois_rep_odd (subfield_generated (qb:A ring) {},qb) I (k:K ring)
      (r:(A->A)->K^2^2)`] @
  map sub
   [`!q v m f.
        prime q /\ ~(q IN (sp:num->bool)) /\
        valuation_lies_over (qb:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
        ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) f) =
            (thetabar:num+int->K) (INL q) /\
            ring_matrix_det k (r f) = ring_of_num k q`] @
  [el 6 mlc2_frame] @
  map sub
   [`!j. j < nl
         ==> prime ((tl:num->num) j) /\ ~(tl j = p) /\
             tl j IN (sp:num->bool) /\ ~(tl j divides N)`;
    `!i j. i < j /\ j < nl ==> ~((tl:num->num) i = tl j)`;
    `!j. j < nl
         ==> (zl:num->K) j IN ring_carrier (k:K ring) /\
             ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb) I
               k (r:(A->A)->K^2^2) ((tl:num->num) j) (zl j) /\
             ~(ring_pow k (zl j) 2 = ring_of_num k (tl j))`;
    `~((p:num) divides N)`] @
  mlc2_ant0 @ mlc2_corner @ mlc2_rho @
  map sub
   [`M0 divides N`;
    `gamma0_normalized_eigenform M0 2 f0`;
    `ring_homomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l1 | l1 |
         prime l1 /\ ~(l1 divides M0) /\ ~(l1 IN (sp:num->bool))},
       (l:L ring)) e0`;
    `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
          ==> (pl:L->K) (e0 (qcoefficient (&1) f0 l1)) =
              (thetabar:num+int->K) (INL l1)`];;

let mlc2_ctx_labels =
  ["s0"; "s1"; "s2"; "s3"; "r0"; "r1"; "r2"; "r3"; "tr"; "pl"; "ch"; "di";
   "ln"; "pn"] @
  map (fun i -> "a" ^ string_of_int i) (1--17) @
  map (fun i -> "c" ^ string_of_int i) (0--18) @
  map (fun i -> "h" ^ string_of_int i) (0--7) @
  ["nf0"; "nf1"; "nf2"; "nf3"];;

if length mlc2_ctx <> length mlc2_ctx_labels
then failwith "mlc2: the context of the line chain" else ();;

(* The statement of the DATA of the line chain above a level: its hypotheses *)
(* are the context.                                                          *)

let mlc2_line_data_tm =
  let body = list_mk_exists(mlc2_data_vars,list_mk_conj mlc2_line_data) in
  let tm = mk_imp(list_mk_conj mlc2_ctx,body) in
  list_mk_forall(frees tm,tm);;

(* ------------------------------------------------------------------------- *)
(* Tools. A theorem |- !ix. c ix ==> b ix of a pool at an index: the         *)
(* conjuncts of b under a theorem for c at that index (other theorems stay   *)
(* as they are); a goal !ix. c ix ==> b1 ix /\ .. /\ bn ix from assumptions  *)
(* of that form and assumptions that do not depend on the index; a goal that *)
(* is a conjunction of assumptions.                                          *)
(* ------------------------------------------------------------------------- *)

let mlc2_inst_at (ix:term) (hys:thm list) (th:thm) =
  try let v,_ = dest_forall(concl th) in
      if not(type_of v = type_of ix) then failwith "" else
      let th1 = SPEC ix th in
      let a = lhand(concl th1) in
      CONJUNCTS(MP th1 (find (fun h -> aconv (concl h) a) hys))
  with Failure _ -> [];;

let mlc2_pool_at (ix:term) (hys:thm list) (pool:thm list) =
  flat(map (mlc2_inst_at ix hys) pool) @ pool;;

let MLC2_ALL_TAC : tactic =
  fun (asl,w) ->
    let ix,b = dest_forall w in
    let c = lhand b in
    let pool = mlc2_pool_at ix [ASSUME c] (map snd asl) in
    ACCEPT_TAC (GEN ix (DISCH c (mlrsqt_from_pool pool (rand b)))) (asl,w);;

(* exth = |- ?vs. P and th = .., P |- C with no variable of vs free in C or  *)
(* in the other hypotheses: |- C.                                            *)

let rec mlc2_chooses (vs:term list) (exth:thm) (th:thm) =
  match vs with
    [] -> PROVE_HYP exth th
  | v::rest ->
      let x,b = dest_exists(concl exth) in
      CHOOSE (v,exth) (mlc2_chooses rest (ASSUME (vsubst [v,x] b)) th);;

(* ========================================================================= *)
(* Section 3. One step: THE MODULAR LEVEL OF N * t. In the letters of the    *)
(* rung of line type (t = tl jx, the scalar zl jx; N the level below, with   *)
(* its corner realization and its representation rT; thetabar' the system of *)
(* N * t): if zl jx is the scalar of a line of r at t and zl jx ^ 2 <> t,    *)
(* the localized module of the level N * t at thetabar' is not zero.         *)
(* Hypotheses: the setting, the common antecedent and the corner of N, the   *)
(* first eight clauses of the link, five clauses of the representation       *)
(* (adic, residual, traces, unramified, cyclotomic determinant), t <> p, the *)
(* places, thetabar' (INL t) = zl jx, the line of r. Derived by rules, as    *)
(* the rung theorem derives its elements.                                    *)
(* ========================================================================= *)

let mlc2_step_parts =
  let (outer,_,_,_,_,_,_) = mlrlnt_parts in
  let outer',hb,_ = mlrlnt_step_build mlrlnt_parts in
  let lev = el 1 hb in
  let ant0 = mlc2_slice 2 18 lev and corner = mlc2_slice 23 41 lev in
  let link8 = mlc2_slice 0 7 (el 3 hb) in
  let rho5 = mlc2_slice 0 4 (el 5 hb) in
  let nsq =
   `~(ring_pow (k:K ring) ((zl:num->K) jx) 2 =
      ring_of_num k ((tl:num->num) jx))` in
  let hyps = mlrlnt_uniq
   (el 0 hb @ ant0 @ corner @ link8 @ rho5 @
    [el 3 (el 8 hb); el 6 (el 8 hb); el 1 (el 9 hb)] @ el 10 hb @ [nsq]) in
  let con =
   `ia_modular_level (l:L ring) (N * (tl:num->num) jx) sp (k:K ring) pl
      (thetabar':num+int->K)` in
  let stm0 = mk_imp(list_mk_conj hyps,con) in
  let vars = filter (fun v -> vfree_in v stm0) outer' in
  (outer,outer',hb,hyps,nsq,con,vars,list_mk_forall(vars,stm0));;

let MLC2_MODLEVEL_STEP =
  let (outer,outer',hb,hyps,nsq,con,vars,stm) = mlc2_step_parts in
  let hyp_tm = list_mk_conj hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let get = mlrsqt_from_pool pool0 in
  let ov = mlrsqt_var outer' in
  let jx = ov "jx" and l = ov "l" and k = ov "k" and pl = ov "pl"
  and qb = ov "qb" and p = ov "p" in
  let tj = mk_comb(ov "tl",jx) and zj = mk_comb(ov "zl",jx) in
  let tq = el (length outer - 2) outer and av = last outer in
  let use = mlrsqt_use outer' in
  let th = mlrsqt_th_n and ht = mlrsqt_ht_n and pt = mlrsqt_pt_n
  and mo = mlrsqt_mo_n in
  let rho i = get (el i (el 5 hb)) in
  (* the setting *)
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (get (el 0 (el 0 hb)))) in
  let coeff = CONJUNCTS(use pool0 ["l",l; "k",k; "pl",pl]
                MLRSQT_COEFF_FACTS) in
  let place = MP (SPEC tj (get (el 6 (el 8 hb)))) (get (el 0 (el 3 hb))) in
  let pool = [place] @ coeff @ qbs @ pool0 in
  let ring = CONJUNCTS(use pool ["O",l] ML_T1_RING) in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (rho 0) in
  (* the Hecke element at tl jx *)
  let unr = mlrsqt_mp pool (SPEC tj (rho 3)) in
  let a1 = mlrsqt_spec outer' ["qb",qb; "O",l; "q",tj] ML_T1_HECKE_AT_Q in
  let a2 = mlrsqt_mp (unr :: pool) a1 in
  let tq0,tqb = dest_exists(concl a2) in
  let tqths = CONJUNCTS(ASSUME(vsubst [tq,tq0] tqb)) in
  (* the root over zl jx *)
  let roots = use pool ["qb",qb; "p",p] MLRLNT_ROOTS_OF_UNITY in
  let root_eq = use (roots :: hom :: ring @ tqths @ pool)
    ["a",th; "pa",pt; "t",tj; "z0",zj; "v",mk_comb(ov "Vq",tj);
     "m",mk_comb(ov "M",tj); "tq",tq] MLRLNT_RESIDUAL_ROOT in
  let bas = get (el 24 (el 1 hb)) in
  let fgt = mk_icomb(mk_icomb(`finitely_generated_module:
              L ring->X group#(L->X->X)->bool`,l),
     mk_pair(mo,mk_abs(`c:L`,mk_comb(ov "eT",mk_comb(ht,`c:L`))))) in
  let fg = MP (prove(mk_imp(concl bas,fgt),
      REWRITE_TAC[ETA_AX] THEN
      SMT_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED])) bas in
  let ntriv = REWRITE_RULE[GSYM trivial_group] (el 8 ring) in
  let rt = use (fg :: ntriv :: root_eq :: get nsq :: ring @ tqths @ pool)
    ["a",th; "pa",pt; "h",ht; "G",mo; "s",ov "eT"; "t",tj; "z0",zj;
     "tq",tq] MLRLNT_HECKE_ROOT in
  let x0,xb = dest_exists(concl rt) in
  let xths = CONJUNCTS(ASSUME(vsubst [av,x0] xb)) in
  let ares = TRANS (el 1 xths) (SYM(get (el 1 (el 9 hb)))) in
  (* the theorem on the modular level of a line rung *)
  let ml = mlrsqt_spec outer ["O",l; "q",tj] MLRLN_MODULAR_LEVEL_LN in
  let res = mlrsqt_mp ([el 0 xths; el 2 xths; ares] @ tqths @ pool0) ml in
  let th5 = CHOOSE (tq,a2) (CHOOSE (av,rt) res) in
  let th6 = GENL vars (DISCH hyp_tm th5) in
  if hyp th6 = [] && aconv (concl th6) stm then th6
  else failwith "MLC2_MODLEVEL_STEP: the statement";;

(* ========================================================================= *)
(* Section 4. The line chain above a level N.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The systems of the levels of the line chain: tbL jx is zl j at the line   *)
(* prime tl j of its level (jx <= j < nl), 1 at the diamonds when jx < nl,   *)
(* and the system thetabar elsewhere; tbL nl is thetabar.                    *)
(* ------------------------------------------------------------------------- *)

let MLC2_SYSTEM_EXISTS = prove
 (`!(k:K ring) (thetabar:num+int->K) nl (tl:num->num) (zl:num->K)
    (sp:num->bool) N.
        (!i j. i < j /\ j < nl ==> ~(tl i = tl j)) /\
        (!j. j < nl ==> tl j IN sp /\ ~(tl j divides N))
        ==> ?tbL:num->num+int->K.
              (!jx j. jx <= j /\ j < nl ==> tbL jx (INL (tl j)) = zl j) /\
              (!jx l1. l1 divides N ==> tbL jx (INL l1) = thetabar (INL l1)) /\
              (!jx l1. ~(l1 IN sp) ==> tbL jx (INL l1) = thetabar (INL l1)) /\
              (!jx d. jx < nl ==> tbL jx (INR d) = ring_1 k) /\
              tbL nl = thetabar`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "di") (LABEL_TAC "ch")) THEN
  EXISTS_TAC
   `\jx (t:num+int).
      if ?j. jx <= j /\ j < nl /\ t = INL ((tl:num->num) j)
      then (zl:num->K) (@j. jx <= j /\ j < nl /\ t = INL (tl j))
      else if jx < nl /\ (?d:int. t = INR d) then ring_1 (k:K ring)
      else (thetabar:num+int->K) t` THEN
  BETA_TAC THEN REWRITE_TAC[injectivity "sum"; distinctness "sum"] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`jx:num`; `j:num`] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `j':num` THEN BETA_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_MESON_TAC[LT_CASES];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`jx:num`; `l1:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(?j. jx <= j /\ j < nl /\ l1 = (tl:num->num) j)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`jx:num`; `l1:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(?j. jx <= j /\ j < nl /\ l1 = (tl:num->num) j)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?d':int. d = d'` (fun th -> REWRITE_TAC[th]) THEN
    MESON_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num+int` THEN
    REWRITE_TAC[LT_REFL;
                MESON[NOT_LE] `(nl:num) <= j /\ j < nl /\ a <=> F`]]);;

(* ------------------------------------------------------------------------- *)
(* Tools of the proof. Facts on all indices are kept as labelled assumptions *)
(* !jx. c jx ==> b jx (c jx is jx <= nl or jx < nl); MLC2_AT takes one at an *)
(* index whose condition is an assumption; MLC2_PROJ_TAC labels one conjunct *)
(* of such a fact; MLC2_UP_TAC proves a fact of the link at jx < nl from the *)
(* fact of the level jx by writing the level NL (SUC jx) * tl jx.            *)
(* ------------------------------------------------------------------------- *)

let MLC2_AT (lab:string) (ix:term) (ttac:thm_tactic) : tactic =
  USE_THEN lab (fun th (asl,w) ->
    let th1 = SPEC ix th in
    let a = lhand(concl th1) in
    let h = snd(find (fun (_,h) -> aconv (concl h) a) asl) in
    ttac (MP th1 h) (asl,w));;

let MLC2_PROJ_TAC (lab:string) (i:int) (newlab:string) : tactic =
  USE_THEN lab (fun th ->
    let ix,b = dest_forall(concl th) in
    let c = lhand b in
    LABEL_TAC newlab
     (GEN ix (DISCH c (el i (CONJUNCTS(MP (SPEC ix th) (ASSUME c)))))));;

let MLC2_UP_TAC (lab:string) : tactic =
  X_GEN_TAC mlc2_jx THEN DISCH_TAC THEN
  USE_THEN lab (MP_TAC o SPEC mlc2_jx) THEN
  ANTS_TAC THENL [UNDISCH_TAC `jx < nl` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "n2" (MP_TAC o SPEC mlc2_jx) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN ACCEPT_TAC;;

(* A fact on the level of index jx <= nl, a clause of the link at jx < nl.   *)

let mlc2_all (c:term) =
  mk_forall(mlc2_jx,mk_imp(`jx <= nl`,mlc2_at mlc2_jx c));;
let mlc2_allr (c:term) =
  mk_forall(mlc2_jx,mk_imp(`jx < nl`,mlc2_rung_at mlc2_jx c));;

(* The proof, part 1. mlc2_ld_tac_0, behind the context under its labels:    *)
(* the levels NL with their arithmetic ("lev"), the systems tbL ("t1" to     *)
(* "t5"). mlc2_ld_tac_1: the context under its labels, then mlc2_ld_tac_0.   *)

let mlc2_ld_tac_0 : tactic =
  X_CHOOSE_THEN `NL:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2"))
   (SPECL [`N:num`; `tl:num->num`; `nl:num`] MLC2_LINE_LEVELS_EXIST) THEN
  MP_TAC(SPECL [`NL:num->num`; `tl:num->num`; `nl:num`; `N:num`]
    MLC2_LINE_LEVELS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "ch" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "lev")] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `thetabar:num+int->K`; `nl:num`; `tl:num->num`;
    `zl:num->K`; `sp:num->bool`; `N:num`] MLC2_SYSTEM_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "di" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "ch" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_THEN(X_CHOOSE_THEN `tbL:num->num+int->K`
     (MLJD_LABELS_TAC ["t1"; "t2"; "t3"; "t4"; "t5"]))];;

let mlc2_ld_tac_1 : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLJD_LABELS_TAC mlc2_ctx_labels) THEN
  mlc2_ld_tac_0;;

(* Part 2: the facts of the levels that do not need the characters: NL jx is *)
(* not 0 ("fnz"), its primes are in sp ("fpr"), the clause on l0 ("fl0"), p  *)
(* does not divide it ("fpn"), M0 divides it ("fm0").                        *)

let mlc2_ld_tac_2 : tactic =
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
  SUBGOAL_THEN `!jx. jx <= nl ==> ~(p divides (NL:num->num) jx)`
   (LABEL_TAC "fpn") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN DISCH_TAC THEN
    MLC2_AT "lev" jx (fun th ->
      MP_TAC(SPEC `p:num` (el 2 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `(p:num) divides N`)) THEN
      USE_THEN "pn" (fun th -> REWRITE_TAC[th]);
      USE_THEN "ch" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `p:num`)) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!jx. jx <= nl ==> M0 divides (NL:num->num) jx`
   (LABEL_TAC "fm0") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `N:num` THEN CONJ_TAC THENL
     [USE_THEN "nf0" ACCEPT_TAC;
      MLC2_AT "lev" jx (fun th -> ACCEPT_TAC(el 1 (CONJUNCTS th)))];
    ALL_TAC];;

(* Part 3: the characters thL jx of the Hecke algebras of the levels NL jx   *)
(* with the values of the system thetabar at the T_l, l outside sp: at the   *)
(* index nl the character theta of the level N, below it the character of    *)
(* the eigenform f0 at the level NL jx (MLPT_POINT_OF_NEWFORM at pl o e0).   *)
(* Labels: "fth" (a character), "fv0" (its values), "jth" (thL nl = theta).  *)

let mlc2_thl_tm =
  let jx = mlc2_jx and v = mlc2_ov and f = mlc2_fn in
  let thv = mk_var("th'",type_of(v "theta")) in
  let nl = mk_comb(f "NL",jx) in
  let c7 = vsubst [nl,v "N"; thv,v "theta"] (el 6 mlc2_ant0)
  and c9 = vsubst [nl,v "N"; thv,v "theta"] (el 8 mlc2_ant0) in
  mk_forall(jx,mk_imp(`jx <= nl`,mk_exists(thv,list_mk_conj
   [c7; c9; mk_imp(`jx:num = nl`,mk_eq(thv,v "theta"))])));;

let mlc2_ld_tac_3 : tactic =
  let jx = mlc2_jx and v = mlc2_ov and f = mlc2_fn in
  SUBGOAL_THEN mlc2_thl_tm MP_TAC THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN ASM_CASES_TAC `jx:num = nl` THENL
     [EXISTS_TAC (v "theta") THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [mk_comb(f "NL",jx); `M0:num`; `sp:num->bool`; `k:K ring`;
      `f0:complex->complex`; `(pl:L->K) o (e0:complex->L)`]
     MLPT_POINT_OF_NEWFORM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "fnz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fm0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fpr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "nf1" ACCEPT_TAC;
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `l:L ring` THEN CONJ_TAC THENL
         [USE_THEN "nf2" ACCEPT_TAC;
          USE_THEN "a5" (fun th -> ACCEPT_TAC
           (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
             (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th))))]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var("x'",type_of(v "theta")))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xv"))) THEN
    EXISTS_TAC (mk_var("x'",type_of(v "theta"))) THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "xv" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "nf3" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MLJD_SKOLEM_TAC [f "thL"] (LABEL_TAC "thl"))] THEN
  MLC2_PROJ_TAC "thl" 0 "fth" THEN MLC2_PROJ_TAC "thl" 1 "fv0" THEN
  USE_THEN "thl" (fun th -> LABEL_TAC "jth"
   (CONJUNCT2(CONJUNCT2(REWRITE_RULE[LE_REFL] (SPEC `nl:num` th)))));;

(* Part 4: the facts of the levels with the systems and the characters: the  *)
(* values of thL jx are those of tbL jx ("ftv"); tbL jx has its values in k  *)
(* on the generators of the level ("fgn"); the clause at l0 ("fne"); the     *)
(* traces of r are the values of thL jx ("ftr").                             *)

let mlc2_trace_at (ix:term) =
  let v = mlc2_ov and f = mlc2_fn in
  let fv = mljd_var (frees(concl mljd_rho_level_th)) in
  vsubst [mk_comb(f "NL",ix),fv "N"; mk_comb(f "thL",ix),fv "theta";
          v "sp",fv "sp"]
    (last(conjuncts(lhand(concl mljd_rho_level_th))));;

(* A labelled fact !args. a ==> l = r at given arguments, with a from the   *)
(* assumptions: l is replaced by r in the goal. MLC2_REW_AT: the same for a  *)
(* fact !ix. c ix ==> !args. a ==> l = r.                                    *)

let MLC2_REW_TAC (lab:string) (args:term list) : tactic =
  USE_THEN lab (fun th (asl,w) ->
    let th1 = SPECL args th in
    SUBST1_TAC
     (MP th1 (mlrsqt_from_pool (map snd asl) (lhand(concl th1)))) (asl,w));;

let MLC2_REW_AT (lab:string) (ix:term) (args:term list) : tactic =
  USE_THEN lab (fun th (asl,w) ->
    let pool = map snd asl in
    let th1 = SPEC ix th in
    let th2 = MP th1 (mlrsqt_from_pool pool (lhand(concl th1))) in
    let th3 = SPECL args th2 in
    SUBST1_TAC
     (MP th3 (mlrsqt_from_pool pool (lhand(concl th3)))) (asl,w));;

let mlc2_ld_tac_4 : tactic =
  let jx = mlc2_jx in
  let gens_tac =
    USE_THEN "a8" MATCH_MP_TAC THEN
    REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum"; distinctness "sum";
                UNWIND_THM1] in
  SUBGOAL_THEN (mlc2_all (el 8 mlc2_ant0)) (LABEL_TAC "ftv") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    MLC2_REW_TAC "t3" [jx; `l1:num`] THEN
    MLC2_AT "fv0" jx MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mlc2_all (el 7 mlc2_ant0)) (LABEL_TAC "fgn") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `i:num+int` THEN
    REWRITE_TAC[MLRCOMB_GENS_CASES] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)))
     (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      MLC2_REW_TAC "t3" [jx; `q:num`] THEN gens_tac THEN
      ASM_REWRITE_TAC[TAUT `~a \/ a`];
      MLC2_AT "lev" jx (fun th ->
        MP_TAC(SPEC `q:num` (el 2 (CONJUNCTS th)))) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THENL
       [MLC2_REW_TAC "t2" [jx; `q:num`] THEN gens_tac THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM SUBST1_TAC THEN MLC2_REW_TAC "t1" [jx; `j:num`] THEN
        USE_THEN "ln" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ASM_CASES_TAC `jx:num = nl` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        USE_THEN "t5" SUBST1_TAC THEN gens_tac THEN
        USE_THEN "n1" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
        SUBGOAL_THEN `jx < nl` ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`~(jx:num = nl)`; `jx <= nl`] THEN
          ARITH_TAC;
          MLC2_REW_TAC "t4" [jx; `d:int`] THEN REWRITE_TAC[RING_1]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mlc2_all (el 12 mlc2_ant0)) (LABEL_TAC "fne") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN MLC2_REW_TAC "t3" [jx; `l0:num`] THEN
    USE_THEN "a13" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_forall(jx,mk_imp(`jx <= nl`,mlc2_trace_at jx)))
   (LABEL_TAC "ftr") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN STRIP_TAC THEN
    MLC2_REW_AT "fv0" jx [`q:num`] THEN
    USE_THEN "tr" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* Part 5: the ten clauses of the link at every jx < nl ("k0" to "k9"), and  *)
(* tl jx <> p ("ftp"), tbL jx (INL (tl jx)) = zl jx ("fz").                  *)

let mlc2_ld_tac_5 : tactic =
  let jx = mlc2_jx in
  let sj = mlc2_suc jx in
  let lk i = mlc2_allr (el i mlc2_link) in
  let ch_tac =
    X_GEN_TAC jx THEN DISCH_TAC THEN USE_THEN "ch" (MP_TAC o SPEC jx) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) in
  let suc_tac =
    SUBGOAL_THEN `SUC jx <= nl` ASSUME_TAC THENL
     [UNDISCH_TAC `jx < nl` THEN ARITH_TAC; ALL_TAC] in
  SUBGOAL_THEN (lk 0) (LABEL_TAC "k0") THENL [ch_tac; ALL_TAC] THEN
  SUBGOAL_THEN (lk 1) (LABEL_TAC "k1") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN suc_tac THEN
    MLC2_AT "lev" sj (fun th -> MATCH_MP_TAC(el 4 (CONJUNCTS th))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (lk 2) (LABEL_TAC "k2") THENL [ch_tac; ALL_TAC] THEN
  SUBGOAL_THEN (lk 3) (LABEL_TAC "k3") THENL
   [MLC2_UP_TAC "fgn"; ALL_TAC] THEN
  SUBGOAL_THEN (lk 4) (LABEL_TAC "k4") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    MLC2_REW_TAC "t3" [jx; `l1:num`] THEN
    MLC2_REW_TAC "t3" [sj; `l1:num`] THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (lk 5) (LABEL_TAC "k5") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    suc_tac THEN
    MLC2_AT "lev" sj (fun th ->
      MP_TAC(SPEC `l1:num` (el 2 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [MLC2_REW_TAC "t2" [jx; `l1:num`] THEN
      MLC2_REW_TAC "t2" [sj; `l1:num`] THEN REFL_TAC;
      FIRST_X_ASSUM SUBST1_TAC THEN
      SUBGOAL_THEN `jx <= j` ASSUME_TAC THENL
       [UNDISCH_TAC `SUC jx <= j` THEN ARITH_TAC; ALL_TAC] THEN
      MLC2_REW_TAC "t1" [jx; `j:num`] THEN
      MLC2_REW_TAC "t1" [sj; `j:num`] THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (lk 6) (LABEL_TAC "k6") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    USE_THEN "t4" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (lk 7) (LABEL_TAC "k7") THENL
   [MLC2_UP_TAC "fl0"; ALL_TAC] THEN
  SUBGOAL_THEN (lk 8) (LABEL_TAC "k8") THENL
   [MLC2_UP_TAC "fth"; ALL_TAC] THEN
  SUBGOAL_THEN (lk 9) (LABEL_TAC "k9") THENL
   [MLC2_UP_TAC "ftv"; ALL_TAC] THEN
  SUBGOAL_THEN `!jx. jx < nl ==> ~((tl:num->num) jx = p)`
   (LABEL_TAC "ftp") THENL [ch_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   `!jx. jx < nl
         ==> (tbL:num->num+int->K) jx (INL ((tl:num->num) jx)) =
             (zl:num->K) jx`
   (LABEL_TAC "fz") THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN USE_THEN "t1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC];;

(* Part 6: EVERY LEVEL IS MODULAR ("ia"), by induction downwards from nl.    *)
(* The step is derived by rules from the assumptions: at the index SUC jx    *)
(* the common antecedent holds (the facts above and the induction            *)
(* hypothesis), so the level has a corner realization (ML_T1_CORNER) and a   *)
(* representation (MLJD_RHO_PRIME_TO_LAM); with the link at jx and the line  *)
(* of r at tl jx, MLC2_MODLEVEL_STEP gives the level NL (SUC jx) * tl jx.    *)

let mlc2_ia_at (ix:term) = mlc2_at ix (el 13 mlc2_ant0);;

let mlc2_corner_names = ["eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"];;

(* The corner theorem and the theorem on the representation at the letters   *)
(* of the level of index ix.                                                 *)

let mlc2_corner_at (ix:term) =
  let v = mlc2_ov and f = mlc2_fn in
  INST [mk_comb(f "NL",ix),v "N"; mk_comb(f "thL",ix),v "theta";
        mk_comb(f "tbL",ix),v "thetabar"] mljd_corner_th;;

let mlc2_rho_at (ix:term) =
  let f = mlc2_fn in
  let fv = mljd_var (frees(concl mljd_rho_level_th)) in
  INST [mk_comb(f "NL",ix),fv "N"; mk_comb(f "thL",ix),fv "theta"]
       mljd_rho_level_th;;

let mlc2_ia_step (asl:(string*thm) list) =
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
  let nS = mk_comb(f "NL",sj) and tj = mk_comb(v "tl",jx) in
  (* the corner of the level of index SUC jx *)
  let cex = mlrsqt_mp poolS (mlc2_corner_at sj) in
  let cvs = map (fun s -> v (s ^ "'")) mlc2_corner_names in
  let cx,cb = strip_exists(concl cex) in
  let cths = CONJUNCTS(ASSUME(vsubst (zip cvs cx) cb)) in
  (* its representation *)
  let rex = mlrsqt_mp poolS (mlc2_rho_at sj) in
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

let mlc2_ld_tac_6 : tactic =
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
      W(fun (asl,w) -> ACCEPT_TAC (mlc2_ia_step asl))];
    ALL_TAC];;

(* Part 7: THE OBJECTS OF EVERY LEVEL ("obj"). At the index nl the corner    *)
(* realization and the representation are those of the level N (the context, *)
(* written in the letters NL nl, thL nl, tbL nl); below nl they exist by     *)
(* ML_T1_CORNER and MLJD_RHO_PRIME_TO_LAM, the level being modular. At every *)
(* index the image ring with its coset map and its action exists             *)
(* (MLC2_IMAGE_RING_EXISTS at the module of the corner), and the residue map *)
(* of the local Hecke algebra factors through the coset map (MLC2_IMAGE_     *)
(* RESIDUE: the module is not zero, ML_T1_RING). Choice makes the thirteen   *)
(* objects functions of the index.                                           *)

let mlc2_obj_names =
  ["eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"; "rT"; "Ti"; "sT"; "eI";
   "pTi"];;

let mlc2_obj_vars = map (fun s -> mlc2_ov (s ^ "'")) mlc2_obj_names;;

let mlc2_obj_fns =
  map mlc2_fn
   ["eHL"; "BL"; "cnL"; "esL"; "msL"; "i0L"; "pikL"; "eeL"; "rHL"; "ThL";
    "sTL"; "eTL"; "pTL"];;

(* A clause of a level at the index ix, with primed letters for the objects. *)

let mlc2_prime_at (ix:term) =
  let v = mlc2_ov and f = mlc2_fn in
  vsubst
   ([mk_comb(f "NL",ix),v "N"; mk_comb(f "thL",ix),v "theta";
     mk_comb(f "tbL",ix),v "thetabar"] @
    map (fun s -> v (s ^ "'"),v s) mlc2_obj_names);;

let mlc2_obj_clauses = mlc2_corner @ mlc2_img @ [mlc2_tie] @ mlc2_rho;;

let mlc2_obj_tm =
  let jx = mlc2_jx and v = mlc2_ov in
  mk_forall(jx,mk_imp(`jx <= nl`,list_mk_exists(mlc2_obj_vars,
    list_mk_conj(map (mlc2_prime_at jx) mlc2_obj_clauses @
     [mk_imp(`jx:num = nl`,
        mk_conj(mk_eq(v "eT'",v "eT"),mk_eq(v "rT'",v "rT")))]))));;

(* |- ?vs. b from th = |- b at the witnesses ws (tm is the term ?vs. b).     *)

let rec mlc2_exists_intro (tm:term) (ws:term list) (th:thm) =
  match ws with
    [] -> th
  | w::rest ->
      let x,b = dest_exists tm in
      EXISTS (tm,w) (mlc2_exists_intro (vsubst [w,x] b) rest th);;

(* The objects of the index jx, from the assumptions (among them jx <= nl    *)
(* and one of jx = nl, ~(jx = nl)): a theorem for the goal w.                *)

let mlc2_obj_step (asl:(string*thm) list) (w:term) =
  let jx = mlc2_jx and v = mlc2_ov and f = mlc2_fn in
  let pool0 = map snd asl in
  let top = exists (fun th -> concl th = `jx:num = nl`) pool0 in
  let pool = mlc2_pool_at jx [ASSUME `jx <= nl`] pool0 in
  let nJ = mk_comb(f "NL",jx) and thJ = mk_comb(f "thL",jx)
  and tbJ = mk_comb(f "tbL",jx) in
  let names9 = fst(chop_list 9 mlc2_obj_names) in
  (* the corner realization and the representation *)
  let ws9,crths,wrap9 =
    if top then
      let eqn = ASSUME `jx:num = nl` in
      let eqs = map (fun (g,lab) ->
          SYM(TRANS (AP_TERM (f g) eqn) (assoc lab asl)))
        ["NL","n1"; "thL","jth"; "tbL","t5"] in
      map v names9,
      map (fun lab -> SUBS eqs (assoc lab asl))
          (map (fun i -> "c" ^ string_of_int i) (0--18) @
           map (fun i -> "h" ^ string_of_int i) (0--7)),
      (fun (th:thm) -> th)
    else
      let cex = mlrsqt_mp pool (mlc2_corner_at jx) in
      let cvs = map (fun s -> v (s ^ "'")) mlc2_corner_names in
      let cx,cb = strip_exists(concl cex) in
      let cths = CONJUNCTS(ASSUME(vsubst (zip cvs cx) cb)) in
      let rex = mlrsqt_mp pool (mlc2_rho_at jx) in
      let r0,rb = dest_exists(concl rex) in
      let rths = CONJUNCTS(ASSUME(vsubst [v "rT'",r0] rb)) in
      map (fun s -> v (s ^ "'")) names9,cths @ rths,
      (fun (th:thm) -> mlc2_chooses cvs cex (CHOOSE (v "rT'",rex) th)) in
  let pl9 = crths @ pool in
  (* the image ring and its residue map *)
  let ring = CONJUNCTS(mlrsqt_use mlc2_outer pl9
    ["O",v "l"; "N",nJ; "theta",thJ; "thetabar",tbJ] ML_T1_RING) in
  let at = vsubst [nJ,v "N"; thJ,v "theta"; tbJ,v "thetabar"] in
  let thT = at mlrsqt_th_n and ptT = at mlrsqt_pt_n
  and moT = at mlrsqt_mo_n and eTw = hd ws9 in
  let iex = mlrsqt_use [] pl9 ["a",thT; "G",moT; "s",eTw]
              MLC2_IMAGE_RING_EXISTS in
  let ivs = [v "Ti'"; v "sT'"; v "eI'"] in
  let ix3,ib = strip_exists(concl iex) in
  let iths = CONJUNCTS(ASSUME(vsubst (zip ivs ix3) ib)) in
  let pex = mlrsqt_use [] (iths @ ring @ pl9)
    ["a",thT; "b",v "Ti'"; "k",v "k"; "f",v "sT'"; "pa",ptT; "G",moT;
     "s",eTw] MLC2_IMAGE_RESIDUE in
  let p0,pb = dest_exists(concl pex) in
  let pth = ASSUME(vsubst [v "pTi'",p0] pb) in
  (* the clauses at the witnesses *)
  let ws = ws9 @ ivs @ [v "pTi'"] in
  let vs,body = strip_exists w in
  let ibody = vsubst (zip ws vs) body in
  let ltm = last(conjuncts ibody) in
  let lth =
    if top then DISCH (lhand ltm) (CONJ (REFL (v "eT")) (REFL (v "rT")))
    else MP (INST [lhand ltm,`a:bool`; rand ltm,`b:bool`]
                  (TAUT `~a ==> a ==> b`))
            (ASSUME `~(jx:num = nl)`) in
  let all = mlrsqt_from_pool (lth :: pth :: iths @ crths) ibody in
  wrap9 (mlc2_chooses ivs iex
    (CHOOSE (v "pTi'",pex) (mlc2_exists_intro w ws all)));;

let mlc2_ld_tac_7 : tactic =
  let jx = mlc2_jx in
  SUBGOAL_THEN mlc2_obj_tm
   (MLJD_SKOLEM_TAC mlc2_obj_fns (LABEL_TAC "obj")) THENL
   [X_GEN_TAC jx THEN DISCH_TAC THEN ASM_CASES_TAC `jx:num = nl` THEN
    W(fun (asl,w) -> ACCEPT_TAC (mlc2_obj_step asl w));
    ALL_TAC];;

(* Part 8: the DATA. The levels and the systems are those of parts 1 and 3,  *)
(* the objects those of part 7; at the index nl the action and the           *)
(* representation are those of the level N ("obj" at nl); the clauses of     *)
(* every level and of every link are the facts of the parts 2 to 7.          *)

let mlc2_ld_tac_8 : tactic =
  let top (pick:thm->thm) : tactic =
    USE_THEN "obj" (fun th -> ACCEPT_TAC
     (pick (MP (last(CONJUNCTS(MP (SPEC `nl:num` th)
                                  (SPEC `nl:num` LE_REFL))))
               (REFL `nl:num`)))) in
  MAP_EVERY EXISTS_TAC mlc2_data_vars THEN REPEAT CONJ_TAC THENL
   [USE_THEN "n1" ACCEPT_TAC;
    USE_THEN "n2" ACCEPT_TAC;
    USE_THEN "t1" ACCEPT_TAC;
    USE_THEN "t2" ACCEPT_TAC;
    USE_THEN "t3" ACCEPT_TAC;
    USE_THEN "t5" ACCEPT_TAC;
    USE_THEN "jth" ACCEPT_TAC;
    top CONJUNCT1;
    top CONJUNCT2;
    MLC2_ALL_TAC;
    MLC2_ALL_TAC];;

(* THE DATA OF THE LINE CHAIN ABOVE A LEVEL.                                 *)

let MLC2_LINE_DATA = prove
 (mlc2_line_data_tm,
  mlc2_ld_tac_1 THEN mlc2_ld_tac_2 THEN mlc2_ld_tac_3 THEN mlc2_ld_tac_4 THEN
  mlc2_ld_tac_5 THEN mlc2_ld_tac_6 THEN mlc2_ld_tac_7 THEN mlc2_ld_tac_8);;

(* ========================================================================= *)
(* Section 5. THE TWO CHAINS UNDER THE FRAME OF THE LIFT. The frame: the     *)
(* hypotheses on the curve, the antecedents of the R = T theorem with two    *)
(* kinds of rungs that hold before the Hecke data exist, the link of r with  *)
(* the p-torsion, Smin, the two chains (the qi j are the bad primes other    *)
(* than p with unramified p-torsion that are 1 modulo p, the tl j those that *)
(* are not 1 modulo p), the coefficient ring.                                *)
(* ========================================================================= *)

(* The combined chain; a term of the chain of inserted primes at the         *)
(* combined chain; its set of primes.                                        *)

let mlc2_qc =
 `\j. if j < nl then (tl:num->num) j else (qi:num->num) (j - nl)`;;
let mlc2_csub = vsubst [`nl + ni`,`ni:num`; mlc2_qc,`qi:num->num`];;
let mlc2_sp2 = mlc2_csub mljr_sp;;

(* The types of the Hecke data in the R = T theorems. *)

let mlc2_tyin =
  [mlrsqt_ty_th,`:T`; mlrsqt_ty_x,`:X`; mk_fun_ty mlrsqt_ty_x bool_ty,`:Y`;
   mlc2_tyz,`:Z`];;

(* The three clauses on the two chains (every numeral in them has its type   *)
(* from its context).                                                        *)

let mlc2_chain_clauses =
 [`!j. j < ni
       ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) ((qi:num->num) j) /\
           ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
             (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
              ring_of_int qb A4,ring_of_int qb A6) p (qi j) /\
           (qi j == 1) (mod p)`;
  `!j. j < nl
       ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) ((tl:num->num) j) /\
           ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
             (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
              ring_of_int qb A4,ring_of_int qb A6) p (tl j) /\
           ~((tl j == 1) (mod p))`;
  `!q. prime q /\ ~(q = p) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q /\
       ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
         (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
          ring_of_int qb A4,ring_of_int qb A6) p q
       ==> (?j. j < ni /\ q = (qi:num->num) j) \/
           (?j. j < nl /\ q = (tl:num->num) j)`];;

(* The frame of a lift: the hypotheses on the curve, the antecedents fidx    *)
(* (numbers from 1) of the statement top of an R = T theorem (a term of      *)
(* FLT/ml_rt_chain2_texts.ml) at the types of the Hecke data,                *)
(* the link, Smin, the two chains, the coefficient ring; and its variables.  *)

let mlc2_frame_names = mljr_frame_names @ ["nl"; "tl"; "zl"];;

let mlc2_frame_of (top:term) (fidx:int list) (curve:term) =
  let tvs,tbody = strip_forall(inst mlc2_tyin top) in
  let ants = conjuncts(lhand tbody) in
  let fvars = map (mlrsqt_var tvs) mlc2_frame_names in
  let frame = list_mk_conj
    ([curve; mljr_rm] @ map (fun i -> el (i - 1) ants) fidx @
     [mljr_link; mljr_smin] @ mlc2_chain_clauses @ [mljr_ring]) in
  fvars @ subtract (frees frame) fvars,frame;;

let mlc2_flat_vars,mlc2_flat_frame =
  mlc2_frame_of ml_rt_top2_flat_text ((1--42) @ (63--66)) mljr_curve_good;;

(* ------------------------------------------------------------------------- *)
(* Rules of the combined chain.                                              *)
(* ------------------------------------------------------------------------- *)

(* A theorem !x. c x ==> b x from a pool: the conjuncts of b under c from    *)
(* the theorems of that form in the pool.                                    *)

let mlc2_all_rule (pool:thm list) (tm:term) =
  let ix,b = dest_forall tm in
  let c = lhand b in
  GEN ix (DISCH c
    (mlrsqt_from_pool (mlc2_pool_at ix [ASSUME c] pool) (rand b)));;

(* Beta reduction of the applications of the given lambda terms only (the    *)
(* terms of the combined chain stay as they are).                            *)

let mlc2_beta_at (lams:term list) =
  CONV_RULE(DEPTH_CONV(fun t ->
    if exists (aconv (rator t)) lams then BETA_CONV t
    else failwith "mlc2_beta_at"));;

(* A clause c of the frame of the chain of inserted primes at the combined   *)
(* chain, from the conjuncts f2 of the frame of the two chains: a conjunct   *)
(* of that frame, or the distinctness of the combined chain, or "every bad   *)
(* prime with unramified p-torsion is a term of the combined chain", or a    *)
(* property of the terms of both chains.                                     *)

let mlc2_tl_clause =
 `!j. j < nl
      ==> prime ((tl:num->num) j) /\ ~(tl j = p) /\
          ~(tl j IN (Smin:num->bool)) /\
          (!i. i < ni ==> ~(tl j = (qi:num->num) i))`;;

let mlc2_combined_clause (f2:thm list) (c:term) =
  try find (fun th -> aconv (concl th) c) f2 with Failure _ ->
  let args = [`nl:num`; `ni:num`; `tl:num->num`; `qi:num->num`] in
  let dth = SPECL args MLC2_COMBINED_DISTINCT in
  if aconv (rand(concl dth)) c then
    let f53 = find (fun th -> aconv (concl th) mlc2_tl_clause) f2 in
    let hy = ASSUME `j < nl /\ i < ni` in
    let c4 = last(CONJUNCTS(MP (SPEC `j:num` f53) (CONJUNCT1 hy))) in
    let cross = GENL [`j:num`; `i:num`]
      (DISCH (concl hy) (MP (SPEC `i:num` c4) (CONJUNCT2 hy))) in
    mlrsqt_mp (cross :: f2) dth
  else
  let x,b = dest_forall c in
  if is_exists(rand b) then
    let a = lhand b in
    let f61 = find (fun th ->
      can (fun th -> let th1 = SPEC x th in
                     if aconv (lhand(concl th1)) a &&
                        is_disj(rand(concl th1))
                     then () else failwith "") th) f2 in
    let eth = SPECL (args @ [x]) MLC2_COMBINED_EXHAUSTIVE in
    GEN x (DISCH a (MP eth (MP (SPEC x f61) (ASSUME a))))
  else
    let qv = variant (frees b) `q:num` in
    let pt = mk_abs(qv,subst [qv,mk_comb(mlc2_qc,x)] (rand b)) in
    let pth = mlc2_beta_at [pt] (ISPECL (pt :: args) MLC2_COMBINED_PROP) in
    let h1,h2 = dest_conj(lhand(concl pth)) in
    MP pth (CONJ (mlc2_all_rule f2 h1) (mlc2_all_rule f2 h2));;

let mlc2_landed_frame (landed:term) (f2:thm list) =
  let tm = mlc2_csub landed in
  mlrsqt_from_pool (map (mlc2_combined_clause f2) (conjuncts tm)) tm;;

(* th = |- c1 ==> .. ==> !vs. o1 ==> .. ==> frame ==> body, a theorem on the *)
(* chain of inserted primes: the same at the combined chain, the closed      *)
(* antecedents c and the open ones o assumed. Result: |- frame ==> body at   *)
(* the combined chain, the list c, the list o.                               *)

let mlc2_enter_at (th:thm) (frame:term) =
  let rec front th acc =
    if is_forall(concl th) then th,acc else
    let a = lhand(concl th) in
    front (MP th (ASSUME a)) (acc @ [a]) in
  let th1,cl = front th [] in
  let vs = fst(strip_forall(concl th1)) in
  let th2 = SPECL (map (fun x -> match fst(dest_var x) with
                          "ni" -> `nl + ni` | "qi" -> mlc2_qc | _ -> x) vs)
                  th1 in
  let fr = mlc2_csub frame in
  let rec back th acc =
    let a = lhand(concl th) in
    if aconv a fr then th,acc else back (MP th (ASSUME a)) (acc @ [a]) in
  let th3,op = back th2 [] in
  th3,cl,op;;

(* ------------------------------------------------------------------------- *)
(* THE DATA OF THE TWO CHAINS. chain_th = the theorem of the chain of        *)
(* inserted primes of the family (its DATA and the clauses of the R = T      *)
(* theorem at the Hecke data, under the frame landed), fvs and frame2 = the  *)
(* variables and the frame of the two chains. Under frame2 the theorem holds *)
(* at the combined chain; its level of index nl has a corner realization, a  *)
(* representation and a point (the DATA at nl), the point is the system of   *)
(* an eigenform (MLT1B_POINT_NEWFORM), r has the traces of the system        *)
(* outside the set of primes (MLJR_RESIDUAL_TRACES), the tl j do not divide  *)
(* that level (MLJR_LEVELS_FRAME, MLC2_COMBINED_FRESH) and zl j ^ 2 <> tl j  *)
(* (MLC2_LINE_NOT_SQUARE): the context of MLC2_LINE_DATA. The set of primes  *)
(* is a variable sp with sp = (the set of the combined chain) during the     *)
(* derivation. Result (behind the antecedents that chain_th has in front of  *)
(* its binders, and after the binders those in front of its frame, if it has *)
(* any): !fvs. frame2 ==>                                                    *)
(* ?letters M0J f0J e0J. (the clauses of chain_th) /\ (the DATA of the line  *)
(* chain) /\ (the context of the line chain at the level of index nl, with   *)
(* the eigenform f0J of the point of that level, of a level M0J, and the     *)
(* homomorphism e0J of its coefficients).                                    *)
(* ------------------------------------------------------------------------- *)

let mlc2_chain2_data (chain_th:thm) (landed:term) (fvs:term list)
                     (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  (* the chain of inserted primes at the combined chain *)
  let lf_th = mlc2_landed_frame landed f2 in
  let thC,cl,op = mlc2_enter_at chain_th landed in
  let exC = MP thC lf_th in
  let cvs,cb = strip_exists(concl exC) in
  let cths = CONJUNCTS(ASSUME cb) in
  let cv = mlrsqt_var cvs and nl = `nl:num` in
  let at s = mk_comb(cv s,nl) in
  let nN = at "NI" and thN = at "thI" and tbN = at "tbI" in
  let lsub =
    ["N",nN; "theta",thN; "thetabar",tbN; "eT",at "eTI"; "bT",at "BI";
     "n",at "nI"; "es",at "esI"; "ms",at "msI"; "i0",at "i0I";
     "pik",at "pikI"; "e",at "eI"; "rT",at "rT"] in
  let lv = vsubst (map (fun (s,t) -> t,v s) lsub) in
  (* the set of primes as a variable; the level of index nl *)
  let spv = v "sp" in
  let gen = SUBS [SYM(ASSUME(mk_eq(spv,mlc2_sp2)))] in
  let le = SPECL [nl; `ni:num`] LE_ADD in
  let lvn = map gen (flat(map (mlc2_inst_at nl [le]) cths)) in
  let sph = CONJUNCTS(gen (mlrsqt_use [] f2
    ["Smin",`Smin:num->bool`; "qi",mlc2_qc; "ni",`nl + ni`; "p",v "p"]
    MLJR_SP_HEAD)) in
  let pool1 = sph @ lvn @ f2 in
  let lev3 = ["O",v "l"; "N",nN; "theta",thN; "thetabar",tbN] in
  let ring = CONJUNCTS(mlrsqt_use mlc2_outer pool1 lev3 ML_T1_RING) in
  let get (tm:term) = mlrsqt_from_pool lvn (lv tm) in
  let rho i = get (el i mlc2_rho) in
  let thT = lv mlrsqt_th_n and ptT = lv mlrsqt_pt_n in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (rho 0) in
  let roots = mlrsqt_use [] f2 ["qb",v "qb"; "p",v "p"]
                MLRLNT_ROOTS_OF_UNITY in
  (* the traces of r outside sp *)
  let a2 = get (el 1 mlc2_ant0) and a9 = get (el 8 mlc2_ant0) in
  let ttl = mlrsqt_use mlc2_outer (ring @ lvn)
              ["O",v "l"; "N",nN; "theta",thN] MLJR_RESIDUE_TTL in
  let q = `q:num` in
  let ha = lhand(concl(SPEC q a9)) in
  let e1 = MP (SPEC q ttl) (ASSUME ha) and e2 = MP (SPEC q a9) (ASSUME ha) in
  let reseq = GEN q (DISCH ha (TRANS e1 e2)) in
  let t1 = mk_abs(q,rand(lhs(concl e1))) and t2 = mk_abs(q,rhs(concl e2)) in
  let tr = mlrsqt_mp (reseq :: rho 0 :: rho 1 :: rho 2 :: ring @ f2)
    (mlc2_beta_at [t1; t2] (mlrsqt_spec []
      ["qb",v "qb"; "a",thT; "j",rand(rator(concl(rho 0))); "k",v "k";
       "rs",ptT; "r1",at "rT"; "rbar",v "r"; "sx",spv; "t1",t1; "t2",t2]
      MLJR_RESIDUAL_TRACES)) in
  (* the level of index nl: p and the tl j do not divide it *)
  let ml = mlrsqt_mp (mlc2_all_rule f2 `!q. q IN (Smin:num->bool) ==> prime q`
                      :: f2)
    (mlc2_beta_at [mljr_unr] (mlrsqt_spec []
      ["N0",`N0:num`; "p",v "p"; "Smin",`Smin:num->bool`; "unr",mljr_unr]
      MLJR_MIN_LEVEL)) in
  let lfr = mlrsqt_use [] (CONJUNCTS ml @ CONJUNCTS lf_th @ cths @ f2)
    ["NI",cv "NI"; "qi",mlc2_qc; "ni",`nl + ni`; "n0",`N0:num`;
     "Smin",`Smin:num->bool`; "p",v "p"] MLJR_LEVELS_FRAME in
  let lfn = CONJUNCTS(MP (SPEC nl lfr) le) in
  let pn = EQ_MP (AP_TERM `(~)` (SYM(el 3 lfn)))
                 (mlrsqt_from_pool f2 `~((p:num) divides N0)`) in
  (* the line primes: in sp, not dividing the level; the scalars *)
  let ctx_at i = lv (el i mlc2_ctx) in
  let j = fst(dest_forall(ctx_at 10)) in
  let hj = ASSUME (mk_binary "<" (j,nl)) in
  let tj = mk_comb(v "tl",j) and zj = mk_comb(v "zl",j) in
  let poolj = flat(map (mlc2_inst_at j [hj]) f2) in
  let ptj = mlrsqt_from_pool poolj (mk_comb(`prime`,tj)) in
  let place = flat(map (mlc2_inst_at tj [ptj]) f2) in
  let inj = gen (MP (SPEC j (CONJUNCT1 (SPECL
    [nl; `ni:num`; v "tl"; `qi:num->num`; `Smin:num->bool`]
    MLC2_COMBINED_IN))) hj) in
  let fresh = mlrsqt_use [] (lfn @ poolj)
    ["NI",cv "NI"; "nl",nl; "ni",`ni:num`; "tl",v "tl"; "qi",`qi:num->num`;
     "Smin",`Smin:num->bool`; "q",tj] MLC2_COMBINED_FRESH in
  let nsq = mlrsqt_mp poolj (mlrsqt_use []
    (place @ [roots; hom; rho 1; rho 4] @ ring @ poolj @ f2)
    ["qb",v "qb"; "k",v "k"; "a",thT; "pa",ptT; "rT",at "rT"; "r",v "r";
     "p",v "p"; "t",tj; "v",mk_comb(v "Vq",tj); "m",mk_comb(v "M",tj);
     "z0",zj] MLC2_LINE_NOT_SQUARE) in
  let mk_all i =
    GEN j (DISCH (concl hj) (mlrsqt_from_pool (inj :: fresh :: nsq :: poolj)
      (rand(snd(dest_forall(ctx_at i)))))) in
  (* the eigenform of the point of the level of index nl *)
  let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
              (mlrsqt_from_pool f2 `PID (l:L ring)`) in
  let nfex = mlrsqt_use mlc2_outer (dom :: lvn @ f2)
    ["N",nN; "O",v "l"; "theta",thN; "rk",v "l"; "y",at "piTI"]
    MLT1B_POINT_NEWFORM in
  let nvs = [`M0J:num`; `f0J:complex->complex`; `e0J:complex->L`] in
  let nx,nb = strip_exists(concl nfex) in
  let nths = CONJUNCTS(ASSUME(vsubst (zip nvs nx) nb)) in
  let nf2 = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 4 nths) in
  let l1 = `l1:num` in
  let h3 = lhand(concl(SPEC l1 a9)) in
  let g1 = MP (SPEC l1 (el 5 nths)) (ASSUME h3) in
  let teq = MP (SPECL [nN; spv; l1] MLT1_TTL) (ASSUME h3) in
  let car = SUBS [teq] (MP (SPECL [nN; spv; l1] MLT1_TTL_CARRIER) a2) in
  let g2 = tryfind (fun th -> MP (SPEC (rand(concl teq)) th) car) lvn in
  let g3 = MP (SPEC l1 a9) (ASSUME h3) in
  let nf3 = GEN l1 (DISCH h3 (TRANS (TRANS (AP_TERM (v "pl") g1) g2) g3)) in
  (* the DATA of the line chain *)
  let ld1 = mlrsqt_spec []
    (lsub @ ["M0",el 0 nvs; "f0",el 1 nvs; "e0",el 2 nvs])
    MLC2_LINE_DATA in
  let ctx = mlrsqt_from_pool
    ([mk_all 10; mk_all 12; tr; pn; nf2; nf3] @ nths @ sph @ lvn @ f2)
    (lhand(concl ld1)) in
  let at_sp = PROVE_HYP (REFL mlc2_sp2) o INST [mlc2_sp2,spv] in
  let ld4 = at_sp (MP ld1 ctx) and ctx4 = at_sp ctx
  and nfex4 = at_sp nfex in
  (* the letters of both chains and the eigenform of the level of index nl *)
  let lvs,lb = strip_exists(concl ld4) in
  let thb = CONJ (ASSUME cb) (CONJ (ASSUME lb) ctx4) in
  let res = mlc2_chooses cvs exC (mlc2_chooses nvs nfex4
    (mlc2_chooses lvs ld4 (itlist SIMPLE_EXISTS (cvs @ lvs @ nvs) thb))) in
  let th = itlist DISCH cl
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc2_chain2_data: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_data_saved_interface;;
type_invention_error := ml_rt_chain2_data_saved_tie;;
