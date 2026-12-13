(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE STRONG TIE AT THE TOP OF A  *)
(* CHAIN OF LEVELS WITH TWO KINDS OF RUNGS.                                  *)
(*                                                                           *)
(* The chain of FLT/ml_rt_chain2_data.ml: above the minimal level N0         *)
(* the primes qi j (1 modulo p) are inserted with their squares, then the    *)
(* primes tl j once; the top level is NL 0 with its image ring ThL 0 (the    *)
(* quotient of the local Hecke algebra by the annihilator of the localized   *)
(* module, coset map sTL 0) and the representation rHL 0.                    *)
(*                                                                           *)
(* MAIN STATEMENTS.                                                          *)
(*  MLC5_PUSH_REP (general): the push-forward of an adic representation over *)
(*    a local ring a along a point y of a in a discrete valuation ring l is  *)
(*    adic, reduces to the same residual representation, has determinant 1   *)
(*    on the inertia groups at the primes other than p, and has the images   *)
(*    under y of the traces and the determinants at the Frobenius elements.  *)
(*  MLC5_TIE_PUSH: at one level with primes of line type, in the letters of  *)
(*    the rung: every point x of the image ring over l whose composition     *)
(*    with the representation has trace 2 on the inertia groups at the       *)
(*    primes of INs is the system of a newform of a level dividing N DIV m,  *)
(*    m the product of INs (ML_XI_TIE_LEVEL of FLT/ml_aut_xi_tie.ml at       *)
(*    the push-forward of the representation of the level).                  *)
(*  The rule mlc5_tie_derive gives: under the frame of a lift, as for a      *)
(*    curve good at p, the                                                   *)
(*    theorem on the rungs of line type with one conjunct more, the strong   *)
(*    tie at the top level: if the top module has a finite basis over        *)
(*    ThL 0, every such point x is the system of an eigenform of a           *)
(*    squarefree level prime to p whose primes are in Smin or are qi j or    *)
(*    tl j.                                                                  *)
(*                                                                           *)
(* How the proofs go. The tie lemma asks of its point of the image ring a    *)
(* newform of a level prime to the qi j. The newform of the point of the     *)
(* MINIMAL level (MLT1B_POINT_NEWFORM at the index nl + ni of the combined   *)
(* chain) has a level dividing N0; its residues are the system of every      *)
(* level outside the set of primes, so the derivation of the points of the   *)
(* image rings (FLT/ml_rt_chain2_point.ml) runs with it and gives a          *)
(* point of ThL 0 with its eigenvalues. For a point x, x o sTL 0 reduces to  *)
(* the residue map (MLC3_POINT_RESIDUE), so the push-forward of rHL 0 has    *)
(* the four clauses that the tie lemma asks. The level of the newform of x   *)
(* divides NL 0 DIV m = N0 * (the qi j) * (the tl j), which is squarefree.   *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_tie_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* mlc3_tie_tm, mlc3_witnesses, mlc3_via, mlc3_beta; in its                  *)
(* closure the terms and rules of the line chain (FLT/                       *)
(* ml_rt_chain2_data.ml, ml_rt_chain2_rungs.ml), mlc3_level, mlc3_point,     *)
(* MLC3_POINT_STEP (FLT/ml_rt_chain2_point.ml), MLJR_LEVELS_FRAME            *)
(* (FLT/ml_rt_chain_rungs.ml), MLJD_LEVEL_DIVIDES, MLJD_DOWN_INDUCT          *)
(* (FLT/ml_rt_chain_data.ml), MLT1B_POINT_NEWFORM, MLT1B_POINT_CLAUSES       *)
(* (FLT/ml_aut_t1b.ml), MLRLNT_IMAGE_ANNIHILATOR, MLRLNT_MATRIX_MAP_MAP      *)
(* (FLT/ml_aut_rungln_tside.ml).                                             *)
needs "FLT/ml_rt_chain2_flat.ml";;
type_invention_error := false;;
(* MLC3_POINT_RESIDUE.                                                       *)
needs "FLT/mg_point_residue.ml";;
type_invention_error := false;;
(* ML_XI_TIE_LEVEL; in its closure MLXT_NPRODUCT_LEVEL (FLT/                 *)
(* ml_aut_xi_tw.ml).                                                         *)
needs "FLT/ml_aut_xi_tie.ml";;

let ml_rt_chain2_tie_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* The set of the terms qi j, j < ni, is finite; a property of all terms is  *)
(* a property of all elements of the set.                                    *)

let MLC5_FINITE_INS = prove
 (`!(qi:num->num) ni. FINITE {qi j | j | j < ni}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{(qi:num->num) j | j | j < ni} = IMAGE qi {j | j < ni}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]]);;

let MLC5_INS_FORALL = prove
 (`!(qi:num->num) ni (P:num->bool).
        (!j. j < ni ==> P (qi j))
        ==> !q. q IN {qi j | j | j < ni} ==> P q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The set of primes of two chains taken as one chain (the tl j, j < nl,     *)
(* then the qi j, j < ni).                                                   *)

let MLC5_COMBINED_SET = prove
 (`!nl ni (tl:num->num) (qi:num->num) (Smin:num->bool) q.
        q IN Smin UNION
             {(\j. if j < nl then tl j else qi (j - nl)) j | j |
              j < nl + ni} <=>
        q IN Smin \/ (?j. j < ni /\ q = qi j) \/ (?j. j < nl /\ q = tl j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_CASES_TAC `j < nl` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN EXISTS_TAC `j - nl:num` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`~(j < nl)`; `j < nl + ni`] THEN ARITH_TAC];
    DISCH_THEN(DISJ_CASES_THEN
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `nl + j:num` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL; ADD_SUB2;
                      ARITH_RULE `~(nl + j < nl)`];
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `j < nl` THEN ARITH_TAC]]);;

(* The inserted primes at a level N above the top level NI nl of the chain   *)
(* of inserted primes (the terms of index at least nl of the combined        *)
(* chain): they are primes, their squares divide N, and they are 1 modulo p. *)

let MLC5_INS_LEVEL = prove
 (`!(NI:num->num) (qi:num->num) (tl:num->num) nl ni N p.
        (!j. nl <= j /\ j < nl + ni
             ==> (\j. if j < nl then tl j else qi (j - nl)) j EXP 2 divides
                 NI nl) /\
        NI nl divides N /\
        (!j. j < ni ==> prime (qi j)) /\
        (!j. j < ni ==> (qi j == 1) (mod p))
        ==> !q. q IN {qi j | j | j < ni}
                ==> prime q /\ q EXP 2 divides N /\ (q == 1) (mod p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["sq"; "dv"; "pr"; "c1"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC MLC5_INS_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(LABEL_TAC "jn") THEN REPEAT CONJ_TAC THENL
   [USE_THEN "pr" MATCH_MP_TAC THEN USE_THEN "jn" ACCEPT_TAC;
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `(NI:num->num) nl` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "dv" ACCEPT_TAC] THEN
    USE_THEN "sq" (MP_TAC o SPEC `nl + j:num`) THEN
    REWRITE_TAC[LE_ADD; LT_ADD_LCANCEL; ADD_SUB2;
                ARITH_RULE `~(nl + j < nl)`] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "jn" ACCEPT_TAC;
    USE_THEN "c1" MATCH_MP_TAC THEN USE_THEN "jn" ACCEPT_TAC]);;

(* A prime whose square divides N is an inserted prime, when the squares     *)
(* that divide N divide the top level NI nl of the chain of inserted primes. *)

let MLC5_SQUARES_INS = prove
 (`!(NI:num->num) (qi:num->num) (tl:num->num) nl ni N p.
        (!t. t * t divides N ==> t * t divides NI nl) /\
        (!t. prime t /\ t EXP 2 divides NI nl
             ==> ~(t EXP 3 divides NI nl) /\ ~(t = p) /\
                 (?j. nl <= j /\ j < nl + ni /\
                      t = (\j. if j < nl then tl j else qi (j - nl)) j))
        ==> !q. prime q /\ q EXP 2 divides N ==> q IN {qi j | j | j < ni}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sq") (LABEL_TAC "fr")) THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "dq")) THEN
  USE_THEN "fr" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN USE_THEN "sq" MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM EXP_2] THEN USE_THEN "dq" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "j1")
    (CONJUNCTS_THEN2 (LABEL_TAC "j2") MP_TAC))) THEN
  SUBGOAL_THEN `~(j < nl)` (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "j1" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "qe") THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `j - nl:num` THEN CONJ_TAC THENL
   [USE_THEN "j1" MP_TAC THEN USE_THEN "j2" MP_TAC THEN ARITH_TAC;
    USE_THEN "qe" ACCEPT_TAC]);;

(* A divisor of a level n0 whose primes are in Smin is prime to the product  *)
(* of primes qi j outside Smin.                                              *)

let MLC5_MIN_COPRIME = prove
 (`!(qi:num->num) ni (Smin:num->bool) n0 M.
        M divides n0 /\
        (!q. prime q /\ q divides n0 ==> q IN Smin) /\
        (!j. j < ni ==> prime (qi j) /\ ~(qi j IN Smin))
        ==> coprime (M,nproduct {qi j | j | j < ni} (\q. q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dv")
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "qs"))) THEN
  MATCH_MP_TAC COPRIME_NPRODUCT THEN
  REWRITE_TAC[MLC5_FINITE_INS] THEN
  MATCH_MP_TAC MLC5_INS_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> USE_THEN "qs" (fun qs ->
    CONJUNCTS_THEN2 (LABEL_TAC "pj") (LABEL_TAC "nj") (MATCH_MP qs th))) THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  USE_THEN "pj" (fun th -> REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]) THEN
  DISCH_THEN(LABEL_TAC "dj") THEN USE_THEN "nj" MP_TAC THEN
  REWRITE_TAC[] THEN USE_THEN "sm" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "pj" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
  CONJ_TAC THENL [USE_THEN "dj" ACCEPT_TAC; USE_THEN "dv" ACCEPT_TAC]);;

(* Let s be a finite set of primes whose squares, and not their cubes,       *)
(* divide N, and let every prime whose square divides N be in s. Then every  *)
(* divisor of N DIV m, m the product of s, is squarefree and divides N.      *)

let MLC5_SQUAREFREE_DIV = prove
 (`!N s M.
        ~(N = 0) /\ FINITE s /\
        (!q. q IN s
             ==> prime q /\ q EXP 2 divides N /\ ~(q EXP 3 divides N)) /\
        (!q. prime q /\ q EXP 2 divides N ==> q IN s) /\
        M divides N DIV nproduct s (\q. q)
        ==> squarefree M /\ M divides N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["nz"; "fin"; "ins"; "sqs"; "dv"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`N:num`; `s:num->bool`] MLXT_NPRODUCT_LEVEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nz" ACCEPT_TAC; USE_THEN "fin" ACCEPT_TAC;
      USE_THEN "ins" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["l0"; "l1"; "l2"; "l3"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `M divides N` (LABEL_TAC "mn") THENL
   [USE_THEN "l2" MATCH_MP_TAC THEN USE_THEN "dv" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "mn" ACCEPT_TAC] THEN
  REWRITE_TAC[SQUAREFREE_PRIME] THEN X_GEN_TAC `q:num` THEN
  DISCH_THEN(LABEL_TAC "pq") THEN DISCH_THEN(LABEL_TAC "qm") THEN
  SUBGOAL_THEN `q EXP 2 divides N DIV nproduct s (\q. q)`
  (LABEL_TAC "qd") THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
    CONJ_TAC THENL [USE_THEN "qm" ACCEPT_TAC; USE_THEN "dv" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num) IN s` (LABEL_TAC "qs") THENL
   [USE_THEN "sqs" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "l2" MATCH_MP_TAC THEN USE_THEN "qd" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "l3" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [USE_THEN "qs" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  USE_THEN "qd" (fun th -> REWRITE_TAC[th]));;

(* The four clauses of MLC5_PUSH_REP (below), under its hypotheses with      *)
(* their labels: the push-forward is adic (GALOIS_REP_ADIC_BASE_CHANGE); it  *)
(* reduces to rbar (MLRLNT_MATRIX_MAP_TIE).                                  *)

let mlc5_push_tac_1 : tactic =
  MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`a:T ring`; `ring_kernel (a:T ring,k:K ring) pa`] THEN
  REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "ad" ACCEPT_TAC; USE_THEN "yh" ACCEPT_TAC;
    USE_THEN "ia" ACCEPT_TAC; USE_THEN "il" ACCEPT_TAC;
    USE_THEN "ker" ACCEPT_TAC];;

let mlc5_push_tac_2 : tactic =
  X_GEN_TAC `sg:A->A` THEN DISCH_THEN(LABEL_TAC "gin") THEN
  MP_TAC(ISPECL
   [`a:T ring`; `y:T->L`; `pa:T->K`; `pl:L->K`; `(rT:(A->A)->T^2^2) sg`]
   MLRLNT_MATRIX_MAP_TIE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "yr" ACCEPT_TAC;
      USE_THEN "mat" MATCH_MP_TAC THEN USE_THEN "gin" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN USE_THEN "res" MATCH_MP_TAC THEN
    USE_THEN "gin" ACCEPT_TAC];;

(* Determinant 1 on the inertia groups at q <> p: the push-forward has a     *)
(* cyclotomic determinant over l (GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE),    *)
(* and l is local and noetherian (GALOIS_REP_DET_CYCLOTOMIC_INERTIA).        *)

let mlc5_push_tac_3 : tactic =
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `s:A->A`] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["pq"; "qp"; "lo"; "si"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:L ring`; `ring_kernel (l:L ring,k:K ring) pl`;
    `\sg:A->A. ring_matrix_map (y:T->L) ((rT:(A->A)->T^2^2) sg)`;
    `p:num`; `q:num`; `v:A->bool`; `m:A->bool`; `s:A->A`]
   GALOIS_REP_DET_CYCLOTOMIC_INERTIA) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "ch" ACCEPT_TAC; USE_THEN "gal" ACCEPT_TAC;
    USE_THEN "lr" ACCEPT_TAC; USE_THEN "nr" ACCEPT_TAC;
    USE_THEN "pi" ACCEPT_TAC;
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:T ring`; `ring_kernel (a:T ring,k:K ring) pa`] THEN
    REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "yh" ACCEPT_TAC; USE_THEN "ker" ACCEPT_TAC;
      USE_THEN "hom" ACCEPT_TAC; USE_THEN "dc" ACCEPT_TAC];
    USE_THEN "pp" ACCEPT_TAC; USE_THEN "pq" ACCEPT_TAC;
    USE_THEN "qp" ACCEPT_TAC; USE_THEN "lo" ACCEPT_TAC;
    USE_THEN "si" ACCEPT_TAC];;

(* The traces and the determinants at the Frobenius elements: a Frobenius    *)
(* element is in the Galois group, its matrix is a matrix over a, and trace  *)
(* and determinant commute with the homomorphism y.                          *)

let mlc5_push_tac_4 : tactic =
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  DISCH_THEN(fun th -> LABEL_TAC "fh" th THEN EVERY (map2 LABEL_TAC
    ["pq"; "qs"; "lo"; "fq"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier (galois_group (subfield_generated (qb:A ring) {},qb) I)`
  (LABEL_TAC "fin") THENL
   [MP_TAC(ISPECL
     [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `q:num`; `f:A->A`]
     IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "ch" ACCEPT_TAC; USE_THEN "gal" ACCEPT_TAC;
        USE_THEN "pq" ACCEPT_TAC; USE_THEN "lo" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      USE_THEN "fq" (MP_TAC o CONJUNCT1 o EQ_MP th)) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  USE_THEN "mat" (fun th ->
    USE_THEN "fin" (LABEL_TAC "mf" o MATCH_MP th)) THEN
  USE_THEN "fr" (fun th -> USE_THEN "fh" (fun fh ->
    CONJUNCTS_THEN2 (LABEL_TAC "t1") (LABEL_TAC "d1") (MATCH_MP th fh))) THEN
  MP_TAC(ISPECL
   [`a:T ring`; `l:L ring`; `y:T->L`; `(rT:(A->A)->T^2^2) f`]
   RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL
   [`a:T ring`; `l:L ring`; `y:T->L`; `(rT:(A->A)->T^2^2) f`]
   RING_MATRIX_DET_MAP) THEN
  USE_THEN "yh" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "mf" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "t1" SUBST1_TAC THEN USE_THEN "d1" SUBST1_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "yh" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);;

(* ------------------------------------------------------------------------- *)
(* THE PUSH-FORWARD OF AN ADIC REPRESENTATION ALONG A POINT. a is a local    *)
(* ring with residue map pa onto k, l a discrete valuation ring with residue *)
(* map pl onto k, y a homomorphism of a to l that covers the residue maps.   *)
(* Let rT be adic over a, reduce to rbar, have the traces tt q and the       *)
(* determinants q at the Frobenius elements outside sx, and a cyclotomic     *)
(* determinant. Then g |-> y (rT g) is adic over l, reduces to rbar, has     *)
(* determinant 1 on the inertia groups at the primes q <> p, and the traces  *)
(* y (tt q) and the determinants q at the Frobenius elements outside sx.     *)
(* ------------------------------------------------------------------------- *)

let MLC5_PUSH_REP = prove
 (`!(qb:A ring) (a:T ring) (pa:T->K) (l:L ring) (k:K ring) (pl:L->K)
    (y:T->L) (rT:(A->A)->T^2^2) (rbar:(A->A)->K^2^2) p (sx:num->bool)
    (tt:num->T).
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        DVR l /\ residue_map (l,k) pl /\ residue_map (a,k) pa /\ prime p /\
        ring_homomorphism (a,l) y /\
        (!t. t IN ring_carrier a ==> pl (y t) = pa t) /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rT /\
        (!sg. sg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_map pa (rT sg) = rbar sg) /\
        (!q v m f.
             prime q /\ ~(q IN sx) /\ valuation_lies_over qb (v,m) q /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
             ==> ring_matrix_trace a (rT f) = tt q /\
                 ring_matrix_det a (rT f) = ring_of_num a q) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rT p
        ==> galois_rep_adic (subfield_generated qb {},qb) I l
              (ring_kernel (l,k) pl) (\sg. ring_matrix_map y (rT sg)) /\
            (!sg. sg IN group_carrier
                         (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map pl (ring_matrix_map y (rT sg)) =
                      rbar sg) /\
            (!q v m s.
                 prime q /\ ~(q = p) /\ valuation_lies_over qb (v,m) q /\
                 s IN group_carrier
                       (inertia_group (subfield_generated qb {},qb) I
                          (subring_generated qb v) m)
                 ==> ring_matrix_det l (ring_matrix_map y (rT s)) =
                     ring_1 l) /\
            (!q v m f.
                 prime q /\ ~(q IN sx) /\ valuation_lies_over qb (v,m) q /\
                 is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                 ==> ring_matrix_trace l (ring_matrix_map y (rT f)) =
                     y (tt q) /\
                     ring_matrix_det l (ring_matrix_map y (rT f)) =
                     ring_of_num l q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["ch"; "gal"; "dvr"; "rl"; "ra"; "pp"; "yh"; "yr"; "ad"; "res"; "fr";
     "dc"] (CONJUNCTS th))) THEN
  USE_THEN "ad" (LABEL_TAC "hom" o MATCH_MP MLRSQT_ADIC_HOMOMORPHISM) THEN
  USE_THEN "ra" (LABEL_TAC "ia" o MATCH_MP MLRSQT_KERNEL_IDEAL) THEN
  USE_THEN "rl" (LABEL_TAC "il" o MATCH_MP MLRSQT_KERNEL_IDEAL) THEN
  SUBGOAL_THEN
   `IMAGE (y:T->L) (ring_kernel (a,(k:K ring)) pa) SUBSET
    ring_kernel (l,k) pl`
  (LABEL_TAC "ker") THENL
   [MATCH_MP_TAC MLRSQT_POINT_KERNEL THEN
    CONJ_TAC THENL [USE_THEN "yh" ACCEPT_TAC; USE_THEN "yr" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`] MLRSQT_COEFF_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "dvr" ACCEPT_TAC; USE_THEN "rl" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["lr"; "nr"; "pi"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group (subfield_generated (qb:A ring) {},qb) I)
         ==> ring_matrix (a:T ring) ((rT:(A->A)->T^2^2) sg)`
  (LABEL_TAC "mat") THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLRLNT_REP_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    CONJ_TAC THENL [USE_THEN "hom" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [mlc5_push_tac_1; mlc5_push_tac_2; mlc5_push_tac_3; mlc5_push_tac_4]);;

(* Two clauses of MLC5_TIE_ARITH (below), under its hypotheses with their    *)
(* labels and the facts "out" (a prime outside sp is outside Smin and is no  *)
(* qi j and no tl j, and conversely) and "nd" (a prime outside sp does not   *)
(* divide M0): the two rings of coefficients are equal; the traces.          *)

let mlc5_arith_tac_5 : tactic =
  SUBGOAL_THEN
   `{qcoefficient (&1) (f0:complex->complex) q | q |
     prime q /\ ~(q IN (Smin:num->bool)) /\
     (!j. j < ni ==> ~(q = (qi:num->num) j)) /\
     (!j. j < nl ==> ~(q = (tl:num->num) j))} =
    {qcoefficient (&1) f0 q | q |
     prime q /\ ~(q divides M0) /\ ~(q IN (sp:num->bool))}`
  SUBST1_TAC THENL [ALL_TAC; USE_THEN "mono" ACCEPT_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
  USE_THEN "out" (fun th -> REWRITE_TAC[GSYM th]) THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "nd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let mlc5_arith_tac_6 : tactic =
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "out" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* The other steps: the cubes at the primes of INs; the facts "out" and      *)
(* "nd"; p does not divide M0; the primes of M0.                             *)

let mlc5_arith_tac_1 : tactic =
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "ins" (fun th -> FIRST_ASSUM(fun qin ->
    STRIP_ASSUME_TAC(MATCH_MP th qin))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "cu" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let mlc5_arith_tac_2 : tactic =
  SUBGOAL_THEN
   `!q. ~(q IN (sp:num->bool)) <=>
        ~(q IN (Smin:num->bool)) /\
        (!j. j < ni ==> ~(q = (qi:num->num) j)) /\
        (!j. j < nl ==> ~(q = (tl:num->num) j))`
  (LABEL_TAC "out") THENL
   [USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q IN (sp:num->bool)) ==> ~(q divides M0)`
  (LABEL_TAC "nd") THENL
   [X_GEN_TAC `q:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "qo")) THEN
    DISCH_THEN(LABEL_TAC "qm") THEN USE_THEN "qo" MP_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "pr" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    CONJ_TAC THENL [USE_THEN "qm" ACCEPT_TAC; USE_THEN "mn" ACCEPT_TAC];
    ALL_TAC];;

let mlc5_arith_tac_3 : tactic =
  DISCH_THEN(LABEL_TAC "pm") THEN USE_THEN "pn" MP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
  EXISTS_TAC `M0:num` THEN
  CONJ_TAC THENL [USE_THEN "pm" ACCEPT_TAC; USE_THEN "mn" ACCEPT_TAC];;

let mlc5_arith_tac_4 : tactic =
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "qm")) THEN
  USE_THEN "sp" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "pr" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
  CONJ_TAC THENL [USE_THEN "qm" ACCEPT_TAC; USE_THEN "mn" ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* FROM THE LEVEL OF THE NEWFORM TO THE CLAUSES OF THE TIE. sp is the set of *)
(* Smin, the qi j and the tl j; INs a finite set of primes whose squares     *)
(* divide N, holding every prime whose square divides N; no cube of a prime  *)
(* divides N; p does not divide N; the primes of N are in sp. If M0 divides  *)
(* N DIV m (m the product of INs) and f0 is an eigenform of level M0 with a  *)
(* monomorphism e0 of its coefficients at the primes outside sp and tr f =   *)
(* e0 (a_q) at the Frobenius elements at these primes, then M0 is squarefree *)
(* and prime to p, its primes are in Smin or are qi j or tl j, and e0 and    *)
(* the traces are as the tie of the R = T theorems states them.              *)
(* ------------------------------------------------------------------------- *)

let MLC5_TIE_ARITH = prove
 (`!(qb:A ring) (l:L ring) p (Smin:num->bool) ni (qi:num->num) nl
    (tl:num->num) (sp:num->bool) N (INs:num->bool) M0
    (f0:complex->complex) (e0:complex->L) (tr:(A->A)->L).
        (!q. q IN sp <=>
             q IN Smin \/ (?j. j < ni /\ q = qi j) \/
             (?j. j < nl /\ q = tl j)) /\
        ~(N = 0) /\ FINITE INs /\
        (!q. q IN INs
             ==> prime q /\ q EXP 2 divides N /\ (q == 1) (mod p)) /\
        (!t. prime t /\ t EXP 2 divides N ==> ~(t EXP 3 divides N)) /\
        (!q. prime q /\ q EXP 2 divides N ==> q IN INs) /\
        ~(p divides N) /\
        (!q. prime q /\ q divides N ==> q IN sp) /\
        M0 divides N DIV nproduct INs (\q. q) /\
        gamma0_normalized_eigenform M0 2 f0 /\
        ring_monomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) f0 q | q |
            prime q /\ ~(q divides M0) /\ ~(q IN sp)},l) e0 /\
        (!q v m f.
             prime q /\ ~(q IN sp) /\ valuation_lies_over qb (v,m) q /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
             ==> tr f = e0 (qcoefficient (&1) f0 q))
        ==> squarefree M0 /\ ~(p divides M0) /\
            (!q. prime q /\ q divides M0
                 ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                     (?j. j < nl /\ q = tl j)) /\
            gamma0_normalized_eigenform M0 2 f0 /\
            ring_monomorphism
             (subring_generated complex_ring
               {qcoefficient (&1) f0 q | q |
                prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
                (!j. j < nl ==> ~(q = tl j))},l) e0 /\
            (!q v m f.
                 prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
                 (!j. j < nl ==> ~(q = tl j)) /\
                 valuation_lies_over qb (v,m) q /\
                 is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                 ==> tr f = e0 (qcoefficient (&1) f0 q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["sp"; "nz"; "fin"; "ins"; "cu"; "sqs"; "pn"; "pr"; "dv"; "ef"; "mono";
     "tr"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`N:num`; `INs:num->bool`; `M0:num`] MLC5_SQUAREFREE_DIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nz" ACCEPT_TAC; USE_THEN "fin" ACCEPT_TAC;
      mlc5_arith_tac_1; USE_THEN "sqs" ACCEPT_TAC; USE_THEN "dv" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sf") (LABEL_TAC "mn")) THEN
  mlc5_arith_tac_2 THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sf" ACCEPT_TAC; mlc5_arith_tac_3; mlc5_arith_tac_4;
    USE_THEN "ef" ACCEPT_TAC; mlc5_arith_tac_5; mlc5_arith_tac_6]);;

(* ========================================================================= *)
(* Section 2. THE STRONG TIE AT ONE LEVEL, in the letters of the rung of     *)
(* line type (N the level, LT its primes of line type, the image ring Ti     *)
(* with the coset map sT, a point piTi, the representation rT over the local *)
(* Hecke algebra) and a set INs of primes: ML_XI_TIE_LEVEL at the            *)
(* push-forward of rT along a point x of the image ring. Hypotheses: those   *)
(* of the tie lemma without the congruence clause of piTi, which follows     *)
(* from its reduction (MLT1B_POINT_CLAUSES, MLRLNT_IMAGE_ANNIHILATOR), the   *)
(* reduction of piTi, and four clauses of rT (adic, residual, the traces and *)
(* determinants at the Frobenius elements, the cyclotomic determinant). For  *)
(* x: a homomorphism over l with trace 2 of x o sT o rT on the inertia       *)
(* groups at the primes of INs. Conclusion: the newform of x of a level      *)
(* dividing N DIV m with the six clauses of the tie lemma, and the traces of *)
(* x o sT o rT at the Frobenius elements outside sp. Derived by rules.       *)
(* ========================================================================= *)

let mlc5_ins = `INs:num->bool`;;

(* The tie lemma at the letters of the rung (O := l, rbar := r):             *)
(* the 56 hypotheses; the                                                    *)
(* hypotheses of MLC5_TIE_PUSH.                                              *)

let mlc5_push_parts =
  let v = mlc2_ov in
  let tie0 = mlrsqt_spec mlc2_outer ["O",v "l"; "rbar",v "r"]
               ML_XI_TIE_LEVEL in
  let hy = conjuncts(lhand(concl tie0)) in
  if length hy <> 56 || length(hyp tie0) <> 0
  then failwith "mlc5: the shape of ML_XI_TIE_LEVEL" else
  let rho i = el i mlc2_rho in
  let hyps = map (fun i -> el i hy) ((0--50) @ (52--55)) @
             [mlc2_red; rho 0; rho 1; rho 2; rho 4] in
  (tie0,hy,hyps);;

(* The first half of the derivation: from the conjuncts pool0 of the         *)
(* hypotheses, the tie lemma with its 56 hypotheses discharged, the clauses  *)
(* of ML_T1_RING, the setting, and the coset map as a homomorphism.          *)

let mlc5_push_level (tie0:thm) (hy:term list) (pool0:thm list) =
  let v = mlc2_ov in
  let get = mlrsqt_from_pool pool0 in
  let l = v "l" in
  let use = mlrsqt_use mlc2_outer and useb = mlrsqt_use_beta mlc2_outer in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (get (el 0 hy))) in
  let ring = CONJUNCTS(use pool0 ["O",l] ML_T1_RING) in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (get (el 45 hy)) in
  let comp = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth (get (el 49 hy)))) in
  let pc = CONJUNCTS(useb (comp :: pool0) ["O",l; "piT",rand(concl comp)]
             MLT1B_POINT_CLAUSES) in
  let ann = use (el 1 pc :: pool0)
    ["a",mlrsqt_th_n; "b",v "Ti"; "l",l; "f",v "sT"; "pt",v "piTi"]
    MLRLNT_IMAGE_ANNIHILATOR in
  (mlrsqt_mp (ann :: pool0) tie0,ring,qbs,sth);;

(* THE STRONG TIE AT ONE LEVEL.                                              *)

let MLC5_TIE_PUSH =
  let (tie0,hy,hyps) = mlc5_push_parts in
  let v = mlc2_ov in
  let hyp_tm = list_mk_conj hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let get = mlrsqt_from_pool pool0 in
  let nN = v "N" and sp = v "sp" and st = v "sT" and rt = v "rT" in
  let th = mlrsqt_th_n and ht = mlrsqt_ht_n and pt = mlrsqt_pt_n in
  let useb = mlrsqt_use_beta mlc2_outer in
  let tie1,ring,qbs,sth = mlc5_push_level tie0 hy pool0 in
  (* a point x of the image ring: x o sT reduces to the residue map *)
  let xv = fst(dest_forall(concl tie1)) in
  let ants = conjuncts(lhand(snd(strip_forall(concl tie1)))) in
  let xh = ASSUME(el 0 ants) and xs = ASSUME(el 1 ants) in
  let compx = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth xh)) in
  let yx = rand(concl compx) in
  let redx = useb (compx :: xs :: ring @ pool0)
    ["a",th; "pa",pt; "h",ht; "y",yx] MLC3_POINT_RESIDUE in
  (* the push-forward of the representation along x o sT *)
  let sgv = `sg:A->A` and qv = `q:num` in
  let rwt = mk_abs(sgv,
    list_mk_icomb "ring_matrix_map" [yx; mk_comb(rt,sgv)]) in
  let tt = mk_abs(qv,mk_comb(mlrsqt_pj_n,
    list_mk_comb(`mlt1_ttl`,[nN; sp; qv]))) in
  let push = CONJUNCTS(useb (compx :: redx :: ring @ qbs @ pool0)
    ["a",th; "pa",pt; "y",yx; "rT",rt; "rbar",v "r"; "sx",sp; "tt",tt]
    MLC5_PUSH_REP) in
  let tie2 = BETA_RULE(SPECL [xv; rwt] tie1) in
  let ants2 = conjuncts(lhand(concl tie2)) in
  (* trace 2 (assumed in the form x o sT o rT) and determinant 1 on inertia *)
  let avs5,b5 = strip_forall(el 4 ants2) in
  let e5 = lhand(rand b5) in
  let mm5 = ISPECL [xv; st; mk_comb(rt,last avs5)] MLRLNT_MATRIX_MAP_MAP in
  let xi_tm = list_mk_forall(avs5,mk_imp(lhand b5,
    mk_eq(mk_comb(rator(lhs e5),lhs(concl mm5)),rhs e5))) in
  let h5 = ASSUME(lhand b5) in
  let i45 = CONJUNCTS(MP (SPEC (hd avs5) (get (el 44 hy))) (CONJUNCT1 h5)) in
  let l1q = CONJUNCTS(MP (SPEC (hd avs5) (get (el 20 hy)))
                         (CONJ (el 0 i45) (el 1 i45))) in
  let d5 = MP (SPECL avs5 (el 2 push))
              (CONJ (el 0 i45) (CONJ (el 1 l1q) (CONJUNCT2 h5))) in
  let t5 = SUBS [mm5] (MP (SPECL avs5 (ASSUME xi_tm)) h5) in
  let c5 = GENL avs5 (DISCH (lhand b5) (CONJ t5 d5)) in
  (* the Frobenius elements: T_q for the value of the family at q *)
  let avs6,b6 = strip_forall(el 5 ants2) in
  let h6 = ASSUME(lhand b6) in
  let pq6 = CONJ (el 0 (CONJUNCTS h6)) (el 1 (CONJUNCTS h6)) in
  let fr6 = MP (SPECL avs6 (el 3 push)) h6 in
  let teq = MP (SPECL [nN; sp; hd avs6] MLT1_TTL) pq6 in
  let fr7 = SUBS [teq] (CONJUNCT1 fr6) in
  let c6 = GENL avs6 (DISCH (lhand b6) (CONJ fr7 (CONJUNCT2 fr6))) in
  let exth = mlrsqt_mp [xh; xs; el 0 push; el 1 push; c5; c6] tie2 in
  (* the newform of x; the traces of x o sT o rT *)
  let evs3,eb3 = strip_exists(concl exth) in
  let cs = CONJUNCTS(ASSUME eb3) in
  let v6 = MP (SPEC (hd avs6) (el 5 cs)) pq6 in
  let mm6 = ISPECL [xv; st; mk_comb(rt,last avs6)] MLRLNT_MATRIX_MAP_MAP in
  let tr7 = GENL avs6 (DISCH (lhand b6)
    (TRANS (AP_TERM (rator(lhs(concl fr7))) mm6) (TRANS fr7 (SYM v6)))) in
  let th8 = mlc2_chooses evs3 exth
    (itlist SIMPLE_EXISTS evs3 (end_itlist CONJ (cs @ [tr7]))) in
  (* the statement *)
  let hx_tm = list_mk_conj [el 0 ants; el 1 ants; xi_tm] in
  let th9 = GEN xv (DISCH hx_tm
    (itlist PROVE_HYP (CONJUNCTS(ASSUME hx_tm)) th8)) in
  let stm0 = mk_imp(hyp_tm,concl th9) in
  let vars = filter (fun x -> vfree_in x stm0) (mlc2_outer @ [mlc5_ins]) in
  let th10 = GENL vars (DISCH hyp_tm th9) in
  if hyp th10 = [] && frees(concl th10) = [] then th10
  else failwith "MLC5_TIE_PUSH: hypotheses or free variables";;

(* ========================================================================= *)
(* Section 3. THE STRONG TIE AT THE TOP OF THE TWO CHAINS under the frame of *)
(* the lift. The point of the tie lemma is a second point of the top image   *)
(* ring: the derivation of the points of the image rings runs once more,     *)
(* with the newform of the point of the minimal level in the place of the    *)
(* eigenform of the context.                                                 *)
(* ========================================================================= *)

(* THE POINTS OF THE IMAGE RINGS from theorems dths for the conjuncts 0 to   *)
(* 103 of the DATA of the two chains at the letters evs (the derivation of   *)
(* FLT/ml_rt_chain2_point.ml before the choice of the points): for           *)
(* every index jx <= nl the image ring ThL jx has a point with the four      *)
(* clauses, its values those of the eigenform (M0J, f0J, e0J) of the         *)
(* context. First the step from SUC jx to jx, from the facts of the two      *)
(* levels and the arithmetic lev_all.                                        *)

let mlc5_points_step (dths:thm list) (level:term->thm->
      thm list * thm list * thm * thm list) =
  let v = mlc2_ov in
  let ctx = mlc2_ctx_of dths in
  let jx = mlc2_jx in
  let sj = mlc2_suc jx in
  let piTi = v "piTi" and piU = mlc3_piu in
  let hlt = ASSUME `jx < nl` in
  let hle = MP (SPECL [jx; `nl:num`] LT_IMP_LE) hlt in
  let sle = EQ_MP (SYM(SPECL [jx; `nl:num`] LE_SUC_LT)) hlt in
  let (lvlS,_,_,_) = level sj sle in
  let (lvlJ,_,_,pthsJ) as lvJ = level jx hle in
  let lev4S = CONJUNCTS(MP (SPEC sj (el 102 dths)) sle) in
  let lkJ = CONJUNCTS(MP (SPEC jx (el 39 dths)) hlt) in
  let eqJ = MP (SPEC jx (el 30 dths)) hlt in
  let ihyp = ASSUME(mlc3_point_tm sj) in
  let iths = CONJUNCTS(ASSUME(list_mk_conj(mlc3_clauses sj))) in
  let rk = mlrsqt_use mlc2_outer (iths @ lev4S @ lvlS @ dths)
    (mlc3_names (mlc2_lv_pairs sj)) ML_T1_CORNER_RANK_LN in
  let chJ = CONJUNCTS(MP (SPEC jx (ctx "ch")) hlt)
  and lnJ = CONJUNCTS(MP (SPEC jx (ctx "ln")) hlt) in
  let poolS = chJ @ lnJ @ lkJ @ lvlS @ dths in
  let lvlU = map (SUBS [eqJ]) lvlJ and pU = map (SUBS [eqJ]) pthsJ in
  let l1 = `l1:num` in
  let h3 = ASSUME(lhand(concl(SPEC l1 (el 3 pU)))) in
  let pv = GEN l1 (DISCH (concl h3)
    (TRANS (MP (SPEC l1 (el 3 pU)) h3)
           (SYM(MP (SPEC l1 (el 3 iths)) h3)))) in
  let t1 = MP (SPECL [jx; jx] (el 31 dths)) (CONJ (SPEC jx LE_REFL) hlt) in
  let st = mlrsqt_spec (mlc2_outer @ [piU])
             (mlc3_names (mlc2_rung_pairs jx)) MLC3_POINT_STEP in
  let res = mlrsqt_mp ([CONJUNCT1 rk; pv; t1] @ pU @ iths @ lvlU @ poolS)
              st in
  let pj = mlc3_point jx lvJ (SUBS [SYM eqJ] res) in
  let hc = ASSUME(mk_conj(concl hlt,mlc3_point_tm sj)) in
  GEN jx (DISCH (concl hc)
    (PROVE_HYP (CONJUNCT1 hc)
      (PROVE_HYP (CONJUNCT2 hc) (CHOOSE (piTi,ihyp) pj))));;

(* The base at the index nl (the coset map is an isomorphism) and the        *)
(* induction downwards.                                                      *)

let mlc5_points_all (dths:thm list) (evs:term list) =
  let v = mlc2_ov and f = mlc2_fn in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let nl = `nl:num` and jx = mlc2_jx in
  let nN = mk_comb(ev "NI",nl) in
  let tls = mlc2_all_rule [ctx "ch"] (vsubst [nN,`n0:num`]
    `!j. j < nl ==> prime ((tl:num->num) j) /\ ~(tl j divides n0)`) in
  let lev_all = mlrsqt_use [] (tls :: dths)
    ["NL",ev "NL"; "tl",v "tl"; "nl",nl; "n0",nN] MLC2_LINE_LEVELS in
  let level = mlc3_level dths evs lev_all in
  let base =
    let (lvl,_,_,pths) as lv = level nl (SPEC nl LE_REFL) in
    let iso = SUBS (map (fun i -> SYM(el i dths)) [29; 35]) (el 103 dths) in
    let kill = mlrsqt_use [] (iso :: pths @ lvl)
      ["a",mlc3_lvn nl mlrsqt_th_n; "b",mk_comb(f "ThL",nl); "l",v "l";
       "f",mk_comb(f "sTL",nl); "pt",mlc3_piu;
       "G",mlc3_lvn nl mlrsqt_mo_n; "s",mk_comb(f "eHL",nl)]
      MLC3_ISO_KILLS in
    mlc3_point nl lv kill in
  let step = mlc5_points_step dths level in
  let pabs = mk_abs(jx,mlc3_point_tm jx) in
  let ind = mlc2_beta_at [pabs] (ISPECL [pabs; nl] MLJD_DOWN_INDUCT) in
  MP ind (CONJ base step);;

(* The newform of the point of the MINIMAL level (the index nl + ni of the   *)
(* combined chain), under the names M1J, f1J, e1J.                           *)

let mlc5_nvs = [`M1J:num`; `f1J:complex->complex`; `e1J:complex->L`];;

(* The systems of the levels of the combined chain agree outside the set of  *)
(* primes: for a prime l1 outside the set (h3 = its assumption) the value at *)
(* l1 of the system of index nl is that of the index nl + ni (the link       *)
(* clause 5 of every rung of the combined chain, by induction downwards).    *)

let mlc5_systems_agree (dths:thm list) (evs:term list) (l1:term) (h3:thm) =
  let nl = `nl:num` and nm = `nl + ni` and kk = mlrsqt_kk in
  let tbI = mlrsqt_var evs "tbI" in
  let tb x = mk_comb(mk_comb(tbI,x),mk_comb(`INL:num->num+int`,l1)) in
  let cl x = mk_forall(l1,mk_imp(concl h3,mk_eq(tb x,tb nm))) in
  let pabs = mk_abs(kk,cl kk) in
  let base = GEN l1 (DISCH (concl h3) (REFL (tb nm))) in
  let hk = ASSUME(mk_binary "<" (kk,nm)) in
  let lk5 = el 5 (CONJUNCTS(MP (SPEC kk (el 3 dths)) hk)) in
  let ih = ASSUME(cl (mk_comb(`SUC`,kk))) in
  let stp = GEN l1 (DISCH (concl h3)
    (TRANS (MP (SPEC l1 lk5) h3) (MP (SPEC l1 ih) h3))) in
  let hc = ASSUME(mk_conj(concl hk,concl ih)) in
  let step = GEN kk (DISCH (concl hc)
    (PROVE_HYP (CONJUNCT1 hc) (PROVE_HYP (CONJUNCT2 hc) stp))) in
  let ind = mlc2_beta_at [pabs] (ISPECL [pabs; nm] MLJD_DOWN_INDUCT) in
  MP (SPEC l1 (MP (SPEC nl (MP ind (CONJ base step)))
                  (SPECL [nl; `ni:num`] LE_ADD))) h3;;

(* dths = the conjuncts of the DATA at the letters evs, f2 = the conjuncts   *)
(* of the frame. Result: the existence of the newform (MLT1B_POINT_NEWFORM   *)
(* at the point piTI (nl + ni)), its six clauses under their assumption, and *)
(* the four facts that the context of the line chain asks of an eigenform:   *)
(* its level divides NI nl (MLJD_LEVEL_DIVIDES), it is an eigenform, e1J is  *)
(* a homomorphism, and the residues of its eigenvalues are the system of the *)
(* level NI nl outside the set of primes (the reduction of the point, and    *)
(* the systems of the levels of the combined chain agree outside the set).   *)

let mlc5_min_newform (dths:thm list) (evs:term list) (f2:thm list) =
  let v = mlc2_ov in
  let ev = mlrsqt_var evs in
  let nl = `nl:num` and nm = `nl + ni` and sp2 = mlc2_sp2 in
  let at s = mk_comb(ev s,nm) in
  let nNm = at "NI" in
  let lvm = CONJUNCTS(MP (SPEC nm (el 2 dths)) (SPEC nm LE_REFL)) in
  let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
              (mlrsqt_from_pool f2 `PID (l:L ring)`) in
  let nfex = mlrsqt_use mlc2_outer (dom :: lvm @ f2)
    ["N",nNm; "sp",sp2; "O",v "l"; "theta",at "thI"; "rk",v "l";
     "y",at "piTI"] MLT1B_POINT_NEWFORM in
  let nx,nb = strip_exists(concl nfex) in
  let nths = CONJUNCTS(ASSUME(vsubst (zip mlc5_nvs nx) nb)) in
  (* the level; the homomorphism *)
  let lea = SPECL [nl; `ni:num`] LE_ADD in
  let dv = CONJUNCT1(mlrsqt_use [] [el 1 dths]
    ["NI",ev "NI"; "qi",mlc2_qc; "ni",nm] MLJD_LEVEL_DIVIDES) in
  let nf0 = MATCH_MP DIVIDES_TRANS
    (CONJ (el 0 nths) (MP (SPEC nl dv) lea)) in
  let nf2 = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 4 nths) in
  (* the residues at the level of index nl + ni *)
  let l1 = `l1:num` in
  let h3 = ASSUME(mk_conj(`prime l1`,mk_neg
    (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,l1),sp2)))) in
  let g1 = MP (SPEC l1 (el 5 nths)) h3 in
  let teq = MP (SPECL [nNm; sp2; l1] MLT1_TTL) h3 in
  let car = SUBS [teq]
    (MP (SPECL [nNm; sp2; l1] MLT1_TTL_CARRIER) (el 1 lvm)) in
  let g2 = MP (SPEC (rand(concl teq)) (el 46 lvm)) car in
  let g3 = MP (SPEC l1 (el 8 lvm)) h3 in
  let g4 = mlc5_systems_agree dths evs l1 h3 in
  let nf3 = GEN l1 (DISCH (concl h3)
    (TRANS (TRANS (TRANS (AP_TERM (v "pl") g1) g2) g3) (SYM g4))) in
  (nfex,nths,[nf0; el 3 nths; nf2; nf3]);;

(* THE SECOND POINT of the top image ring ThL 0. The points of the image     *)
(* rings are derived from the conjuncts 0 to 103 of the DATA, each assumed   *)
(* by itself; the letters M0J, f0J, e0J of the eigenform are then            *)
(* instantiated to the newform of the minimal level: the four conjuncts on   *)
(* the eigenform (the last four of the context) become the facts nfs, the    *)
(* others are the conjuncts dths themselves. Result: the image ring ThL 0    *)
(* has a point with the four clauses whose values at the T_l are the         *)
(* eigenvalues e1J (a_l (f1J)).                                              *)

let mlc5_second_point (dths:thm list) (evs:term list) (nfs:thm list) =
  let ev = mlrsqt_var evs in
  let cjs = map concl dths in
  let pts0 = mlc5_points_all (map (fun i -> ASSUME(el i cjs)) (0--103))
                             evs in
  let theta = zip mlc5_nvs [ev "M0J"; ev "f0J"; ev "e0J"] in
  let fill i =
    let t = el i cjs in
    let t' = vsubst theta t in
    if aconv t' t then el i dths else mlrsqt_from_pool nfs t' in
  let pts1 = itlist PROVE_HYP (map fill (0--103)) (INST theta pts0) in
  MP (SPEC `0` pts1) (SPEC `nl:num` LE_0);;

(* The facts on the levels: the four facts ml on the minimal level N0        *)
(* (MLJR_MIN_LEVEL), the six clauses lfn of the level NI nl of the combined  *)
(* chain (MLJR_LEVELS_FRAME at the index nl), the seven clauses lev0 of the  *)
(* arithmetic of the level NL 0 (MLC2_LINE_LEVELS), and "p does not divide   *)
(* NL 0" (MLC2_LINE_NOT_P).                                                  *)

let mlc5_top_levels (landed:term) (f2:thm list) (dths:thm list)
                    (evs:term list) =
  let v = mlc2_ov in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let nl = `nl:num` and smin = `Smin:num->bool` in
  let nN = mk_comb(ev "NI",nl) in
  let ml = mlrsqt_mp
    (mlc2_all_rule f2 `!q. q IN (Smin:num->bool) ==> prime q` :: f2)
    (mlc2_beta_at [mljr_unr] (mlrsqt_spec []
      ["N0",`N0:num`; "p",v "p"; "Smin",smin; "unr",mljr_unr]
      MLJR_MIN_LEVEL)) in
  let lfr = mlrsqt_use []
    (CONJUNCTS ml @ CONJUNCTS(mlc2_landed_frame landed f2) @ dths @ f2)
    ["NI",ev "NI"; "qi",mlc2_qc; "ni",`nl + ni`; "n0",`N0:num`;
     "Smin",smin; "p",v "p"] MLJR_LEVELS_FRAME in
  let lfn = CONJUNCTS(MP (SPEC nl lfr) (SPECL [nl; `ni:num`] LE_ADD)) in
  let tls = mlc2_all_rule [ctx "ch"] (vsubst [nN,`n0:num`]
    `!j. j < nl ==> prime ((tl:num->num) j) /\ ~(tl j divides n0)`)
  and tnp = mlc2_all_rule [ctx "ch"] `!j. j < nl ==> ~((tl:num->num) j = p)`
  in
  let lsub = ["NL",ev "NL"; "tl",v "tl"; "nl",nl; "n0",nN; "p",v "p";
              "jx",`0`] in
  let lev_all = mlrsqt_use [] (tls :: dths) lsub MLC2_LINE_LEVELS in
  let lev0 = CONJUNCTS(MP (SPEC `0` lev_all) (SPEC nl LE_0)) in
  let pn0 = mlrsqt_use [] (tnp :: ctx "pn" :: lev0 @ f2) lsub
              MLC2_LINE_NOT_P in
  (CONJUNCTS ml,lfn,lev0,pn0);;

(* The hypotheses of MLC5_TIE_PUSH at the letters of the level 0 that are no *)
(* conjuncts of the DATA: hy0 = its 60 hypotheses there; (ml, lfn, lev0) the *)
(* facts on the levels; nths, nfs the newform of the minimal level; p2 the   *)
(* four clauses of the second point. Result: the set INs = {qi j | j < ni}   *)
(* is finite (43), its clause (44), the newform of the second point (52: its *)
(* level divides N0, which no qi j divides), the traces of r (55), and "a    *)
(* prime whose square divides NL 0 is in INs".                               *)

let mlc5_tie_hyps (hy0:term list) (ml,lfn,lev0) (nths,nfs) (p2:thm list)
                  (f2:thm list) (dths:thm list) (evs:term list) =
  let v = mlc2_ov in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let nl = `nl:num` and ni = `ni:num` and zero = `0` in
  let qi = `qi:num->num` and smin = `Smin:num->bool` in
  let fin = SPECL [qi; ni] MLC5_FINITE_INS in
  let pqi = mlc2_all_rule f2 `!j. j < ni ==> prime ((qi:num->num) j)`
  and cqi = mlc2_all_rule f2
    `!j. j < ni ==> ((qi:num->num) j == 1) (mod p)`
  and oqi = mlc2_all_rule f2
    `!j. j < ni ==> prime ((qi:num->num) j) /\ ~(qi j IN (Smin:num->bool))`
  in
  let isub = ["NI",ev "NI"; "qi",qi; "tl",v "tl"; "nl",nl; "ni",ni;
              "N",mk_comb(ev "NL",zero); "p",v "p"] in
  let i45 = mlrsqt_use [] (pqi :: cqi :: lev0 @ lfn) isub MLC5_INS_LEVEL
  and sqi = mlrsqt_use [] (lev0 @ lfn) isub MLC5_SQUARES_INS in
  (* 53: the newform of the second point *)
  let cop = mlrsqt_use [] (SUBS [el 0 dths] (el 0 nths) :: oqi :: ml)
    ["qi",qi; "ni",ni; "Smin",smin; "n0",`N0:num`; "M",hd mlc5_nvs]
    MLC5_MIN_COPRIME in
  let d0 = MATCH_MP DIVIDES_TRANS (CONJ (hd nfs) (el 1 lev0)) in
  let lv,lb = dest_forall(concl(el 3 p2)) in
  let vals = GEN lv (DISCH (lhand lb)
    (SYM(MP (SPEC lv (el 3 p2)) (ASSUME(lhand lb))))) in
  let newp = mlc2_exists_intro (el 51 hy0) mlc5_nvs (end_itlist CONJ
    [d0; cop; el 1 nths; el 2 nths; el 3 nths; el 4 nths; vals]) in
  (* 56: the traces of r *)
  let avs,b = strip_forall(el 54 hy0) in
  let cj = CONJUNCTS(ASSUME(lhand b)) in
  let trq = mlrsqt_mp cj (SPECL avs (ctx "tr")) in
  let pq = CONJ (el 0 cj) (el 2 cj) in
  let e1 = MP (SPEC (hd avs) (mlrsqt_from_pool
    (CONJUNCTS(MP (SPEC zero (el 38 dths)) (SPEC nl LE_0)))
    (vsubst [mlc2_sp2,v "sp"] (mlc2_at zero (el 8 mlc2_ant0))))) pq
  and e2 = MP (SPECL [zero; hd avs] (el 33 dths)) (el 2 cj) in
  let tr56 = GENL avs (DISCH (lhand b)
    (CONJ (TRANS (CONJUNCT1 trq) (SYM(TRANS e1 e2))) (CONJUNCT2 trq))) in
  (fin,i45,newp,tr56,sqi);;

(* THE TIE AT THE LEVEL 0. landed = the frame of the chain of inserted       *)
(* primes, f2 and dths the conjuncts of the frame and of the DATA at the     *)
(* letters evs. The second point is chosen under the name piTi; MLC5_TIE_    *)
(* PUSH is taken at the letters of the level 0 and INs = {qi j | j < ni};    *)
(* its hypotheses are conjuncts of the DATA at the index 0, the clauses of   *)
(* the second point, the four of mlc5_tie_hyps, and the hypothesis of the    *)
(* tie (the top module has a finite basis over ThL 0), which is assumed.     *)
(* Result: the tie at the level 0 (for every point x a newform with seven    *)
(* clauses), the assumed hypothesis, the second point, the newform of the    *)
(* minimal level, and seven facts for the arithmetic of the level.           *)

let mlc5_tie_level0 (landed:term) (f2:thm list) (dths:thm list)
                    (evs:term list) =
  let v = mlc2_ov in
  let zero = `0` and nl = `nl:num` in
  let nfex,nths,nfs = mlc5_min_newform dths evs f2 in
  let pt2 = mlc5_second_point dths evs nfs in
  let pv,pb = dest_exists(concl pt2) in
  let piTi = v "piTi" in
  let p2 = CONJUNCTS(ASSUME(vsubst [piTi,pv] pb)) in
  let (ml,lfn,lev0,pn0) = mlc5_top_levels landed f2 dths evs in
  let inst0 = mlrsqt_spec mlc2_outer
    (mlc3_names (mlc2_lv_pairs zero) @
     ["INs",`{(qi:num->num) j | j | j < ni}`])
    MLC5_TIE_PUSH in
  let hy0 = conjuncts(lhand(concl inst0)) in
  let (fin,i45,newp,tr56,sqi) =
    mlc5_tie_hyps hy0 (ml,lfn,lev0) (nths,nfs) p2 f2 dths evs in
  let at0 i = CONJUNCTS(MP (SPEC zero (el i dths)) (SPEC nl LE_0)) in
  let lvl0 = at0 38 and lev4 = at0 102 in
  let tie_at0 = mlrsqt_mp
    ([fin; i45; newp; tr56; ASSUME(el 48 hy0)] @ p2 @ lev4 @ lvl0 @ dths @
     f2) inst0 in
  (* no cube of a prime divides NL 0; the primes of NL 0 *)
  let tv,tb = dest_forall(concl(hd lev4)) in
  let cu = GEN tv (DISCH (lhand tb)
    (CONJUNCT1(MP (SPEC tv (hd lev4)) (ASSUME(lhand tb))))) in
  let a2 = mlrsqt_from_pool lvl0
    (vsubst [mlc2_sp2,v "sp"] (mlc2_at zero (el 1 mlc2_ant0))) in
  (tie_at0,el 48 hy0,(piTi,pt2),nfex,
   [el 0 lev0; fin; i45; cu; sqi; pn0; a2]);;

(* THE DERIVATION. rg_th = the theorem on the rungs of line type of the      *)
(* family, landed = the frame of its chain of inserted primes, fvs and       *)
(* frame2 = the variables and the frame of the two chains. Result: that      *)
(* theorem with one conjunct more, the strong tie at the top level in the    *)
(* text of the boundary statement of the lift (the beta normal form of       *)
(* mlc3_tie_tm at the witnesses).                                            *)

let mlc5_tie_derive (rg_th:thm) (landed:term) (fvs:term list)
                    (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter rg_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ni = `ni:num` and qi = `qi:num->num` in
  let (tie_at0,blk,(piTi,pt2),nfex,facts) =
    mlc5_tie_level0 landed f2 dths evs in
  (* the hypothesis on the inertia groups: from the qi j to the set INs *)
  let x0,xb0 = dest_forall(concl tie_at0) in
  let hxs = conjuncts(lhand xb0) in
  let avsI,bI = strip_forall(el 2 hxs) in
  let qI = hd avsI and rest = tl avsI and j = `j:num` in
  let rI = rand(lhand bI) and cI = rand bI in
  let rJ = vsubst [mk_comb(qi,j),qI] rI and hjt = mk_binary "<" (j,ni) in
  let xj = list_mk_forall(j :: rest,mk_imp(mk_conj(hjt,rJ),cI)) in
  let pl0 = mk_abs(qI,list_mk_forall(rest,mk_imp(rI,cI))) in
  let th1 = GEN j (DISCH hjt (GENL rest (DISCH rJ
    (MP (SPECL (j :: rest) (ASSUME xj))
        (CONJ (ASSUME hjt) (ASSUME rJ)))))) in
  let th2 = MP (mlc2_beta_at [pl0] (ISPECL [qi; ni; pl0] MLC5_INS_FORALL))
               th1 in
  let hI = ASSUME(lhand bI) in
  let xi_th = GENL avsI (DISCH (lhand bI)
    (MP (SPECL rest (MP (SPEC qI th2) (CONJUNCT1 hI))) (CONJUNCT2 hI))) in
  let exth = MP (SPEC x0 tie_at0)
    (end_itlist CONJ [ASSUME(el 0 hxs); ASSUME(el 1 hxs); xi_th]) in
  (* the newform of x: the clauses of the tie *)
  let evs3,eb3 = strip_exists(concl exth) in
  let cs = CONJUNCTS(ASSUME eb3) in
  let avs7,b7 = strip_forall(concl(el 6 cs)) in
  let trl = mk_abs(last avs7,lhs(rand b7)) in
  let cset = SPECL [`nl:num`; ni; v "tl"; qi; `Smin:num->bool`]
               MLC5_COMBINED_SET in
  let ar = CONJUNCTS(mlrsqt_mp (cset :: facts @ cs)
    (mlc2_beta_at [trl] (mlrsqt_spec []
      ["qb",v "qb"; "l",v "l"; "p",v "p"; "Smin",`Smin:num->bool`;
       "ni",ni; "qi",qi; "nl",`nl:num`; "tl",v "tl"; "sp",mlc2_sp2;
       "N",mk_comb(mlrsqt_var evs "NL",`0`);
       "INs",`{(qi:num->num) j | j | j < ni}`; "M0",el 0 evs3;
       "f0",el 1 evs3; "e0",el 2 evs3; "tr",trl] MLC5_TIE_ARITH))) in
  (* conjunct 106: the strong tie in the text of the boundary statement *)
  let tgt = rand(concl(mlc3_beta(vsubst (mlc3_witnesses evs) mlc3_tie_tm))) in
  let xt,xtb = dest_forall(rand tgt) in
  let tvs,tbody = strip_exists(vsubst [x0,xt] (rand xtb)) in
  let th_ex = mlc2_exists_intro (list_mk_exists(tvs,tbody)) evs3
    (mlrsqt_from_pool ar (vsubst (zip evs3 tvs) tbody)) in
  let hxj = list_mk_conj [el 0 hxs; el 1 hxs; xj] in
  let th_x = GEN x0 (DISCH hxj (itlist PROVE_HYP (CONJUNCTS(ASSUME hxj))
    (mlc2_chooses evs3 exth th_ex))) in
  let th_n = mlc2_chooses mlc5_nvs nfex
    (CHOOSE (piTi,pt2) (DISCH blk th_x)) in
  let c108 = mlc3_via mlc3_beta mlc3_beta th_n tgt in
  (* the letters and the inputs again *)
  let res = mlc2_chooses evs exD
    (itlist SIMPLE_EXISTS evs (CONJ (ASSUME eb) c108)) in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc5_tie_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_tie_saved_interface;;
type_invention_error := ml_rt_chain2_tie_saved_tie;;

