(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE ARITHMETIC OF THE STRONG    *)
(* TIE of a chain of levels with two kinds of rungs, for levels that p may   *)
(* divide.                                                                   *)
(*                                                                           *)
(* The chains of FLT/ml_rt_chain2_data.ml: above a minimal level the         *)
(* primes qi j (1 modulo p) are inserted with their squares, then the primes *)
(* tl j once. The strong tie at the top of such a chain gives, for a point   *)
(* of the top ring, a newform of a level M0 that divides N DIV m: N the top  *)
(* level, m the product of the primes whose squares divide N.                *)
(*                                                                           *)
(* STATEMENT.                                                                *)
(*  MLC4B_TIE_ARITH: let sp be the set of Smin, the qi j and the tl j, INs a *)
(*    finite set of primes whose squares divide N that holds every prime     *)
(*    whose square divides N, let no cube of a prime divide N and the primes *)
(*    of N lie in sp. If M0 divides N DIV m (m the product of INs) and f0 is *)
(*    an eigenform of level M0 with a monomorphism e0 of its coefficients at *)
(*    the primes outside sp and tr f = e0 (a_q) at the Frobenius elements at *)
(*    these primes, then M0 is squarefree, its primes are in Smin or are     *)
(*    qi j or tl j, and e0 and the traces are as the strong tie of the R = T *)
(*    theorems with two kinds of rungs states them.                          *)
(*                                                                           *)
(* IT GENERALIZES MLC5_TIE_ARITH of FLT/ml_rt_chain2_tie.ml, which is        *)
(* the same statement for the levels prime to p: with the hypothesis "p does *)
(* not divide N" and the conclusion "p does not divide M0". Here p may       *)
(* divide N (the chains for a curve that is multiplicative at p).            *)
(*                                                                           *)
(* How the proof goes. A divisor of N DIV m is squarefree and divides N      *)
(* (MLC5_SQUAREFREE_DIV of that file); so the primes of M0 are in sp, a      *)
(* prime outside sp does not divide M0, and the coefficients at the primes   *)
(* outside M0 and sp are those at the primes outside Smin, the qi j and the  *)
(* tl j.                                                                     *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

(* The file that this file needs: MLC5_SQUAREFREE_DIV.                       *)
let ml_rt_chain2_tiearith_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_tie.ml";;

let ml_rt_chain2_tiearith_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* Steps of MLC4B_TIE_ARITH (below), under its hypotheses with their labels. *)
(* The cubes at the primes of INs.                                           *)

let mlc4b_arith_tac_1 : tactic =
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "ins" (fun th -> FIRST_ASSUM(fun qin ->
    STRIP_ASSUME_TAC(MATCH_MP th qin))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "cu" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* The facts "out" (a prime outside sp is outside Smin and is no qi j and no *)
(* tl j, and conversely) and "nd" (a prime outside sp does not divide M0).   *)

let mlc4b_arith_tac_2 : tactic =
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

(* The primes of M0.                                                         *)

let mlc4b_arith_tac_3 : tactic =
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "qm")) THEN
  USE_THEN "sp" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "pr" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
  CONJ_TAC THENL [USE_THEN "qm" ACCEPT_TAC; USE_THEN "mn" ACCEPT_TAC];;

(* The two rings of coefficients are equal; the traces.                      *)

let mlc4b_arith_tac_4 : tactic =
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

let mlc4b_arith_tac_5 : tactic =
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "out" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* FROM THE LEVEL OF THE NEWFORM TO THE CLAUSES OF THE TIE. sp is the set of *)
(* Smin, the qi j and the tl j; INs a finite set of primes whose squares     *)
(* divide N, holding every prime whose square divides N; no cube of a prime  *)
(* divides N; the primes of N are in sp. If M0 divides N DIV m (m the        *)
(* product of INs) and f0 is an eigenform of level M0 with a monomorphism e0 *)
(* of its coefficients at the primes outside sp and tr f = e0 (a_q) at the   *)
(* Frobenius elements at these primes, then M0 is squarefree, its primes are *)
(* in Smin or are qi j or tl j, and e0 and the traces are as the tie of the  *)
(* R = T theorems states them. This generalizes MLC5_TIE_ARITH of FLT/       *)
(* ml_rt_chain2_tie.ml to the levels that p may divide: that theorem is this *)
(* one with the hypothesis "p does not divide N" and the conclusion "p does  *)
(* not divide M0" (M0 divides N). The divisors of N DIV m are squarefree by  *)
(* MLC5_SQUAREFREE_DIV of that file.                                         *)
(* ------------------------------------------------------------------------- *)

let MLC4B_TIE_ARITH = prove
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
        ==> squarefree M0 /\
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
    ["sp"; "nz"; "fin"; "ins"; "cu"; "sqs"; "pr"; "dv"; "ef"; "mono";
     "tr"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`N:num`; `INs:num->bool`; `M0:num`] MLC5_SQUAREFREE_DIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nz" ACCEPT_TAC; USE_THEN "fin" ACCEPT_TAC;
      mlc4b_arith_tac_1; USE_THEN "sqs" ACCEPT_TAC; USE_THEN "dv" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sf") (LABEL_TAC "mn")) THEN
  mlc4b_arith_tac_2 THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sf" ACCEPT_TAC; mlc4b_arith_tac_3; USE_THEN "ef" ACCEPT_TAC;
    mlc4b_arith_tac_4; mlc4b_arith_tac_5]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_tiearith_saved_interface;;
type_invention_error := ml_rt_chain2_tiearith_saved_tie;;
